package tt

import (
	"fmt"
	"strings"
)

// Decl is a top-level declaration.
type Decl interface{ isDecl() }

type (
	// DataDecl declares an inductive family. Parameters stand left of the
	// colon (explicit or implicit); indices are not supported in this
	// fragment and must be empty.
	DataDecl struct {
		Name   string
		Params []Binder
		Result Term // the universe
		Ctors  []CtorDecl
		Pos    Pos
	}
	// CtorDecl declares one constructor. Bind lists the constructor's own
	// binders.
	CtorDecl struct {
		Name string
		Bind []Binder
		Pos  Pos
	}
	// FunDecl declares a function by signature and clauses.
	FunDecl struct {
		Name    string
		Sig     Term
		Clauses []Clause
		Unfold  []string // names on an 'unfolding' line
		Pos     Pos
	}
	// AbbrevDecl is a definition that always unfolds.
	AbbrevDecl struct{ Fun *FunDecl }
	// AxiomDecl is a name with a type and no definition.
	AxiomDecl struct {
		Name string
		Ty   Term
		Pos  Pos
	}
	// UseDecl is ignored by this fragment (the prelude is built in).
	UseDecl struct{ Line string }
)

func (*DataDecl) isDecl()   {}
func (*FunDecl) isDecl()    {}
func (*AbbrevDecl) isDecl() {}
func (*AxiomDecl) isDecl()  {}
func (*UseDecl) isDecl()    {}

// ParseError reports a syntax error with a source position.
type ParseError struct {
	Pos Pos
	Msg string
}

func (e *ParseError) Error() string {
	return fmt.Sprintf("%d:%d: Parse: %s", e.Pos.Line, e.Pos.Col, e.Msg)
}

type srcLine struct{ toks []Token }

func splitLines(toks []Token) []srcLine {
	var lines []srcLine
	var cur []Token
	last := -1
	for _, t := range toks {
		if t.Kind == TEOF {
			break
		}
		if t.Line != last && len(cur) > 0 {
			lines = append(lines, srcLine{cur})
			cur = nil
		}
		cur = append(cur, t)
		last = t.Line
	}
	if len(cur) > 0 {
		lines = append(lines, srcLine{cur})
	}
	return lines
}

// ParseFile parses a file into declarations.
func ParseFile(src string) ([]Decl, error) {
	toks, err := NewLexer(src).Lex()
	if err != nil {
		return nil, err
	}
	lines := splitLines(toks)
	var decls []Decl
	i := 0
	for i < len(lines) {
		l := lines[i]
		first := l.toks[0]
		if first.Kind != TName {
			return nil, &ParseError{Pos: Pos{first.Line, first.Col}, Msg: fmt.Sprintf("expected a declaration, found %q", first.Text)}
		}
		if first.Text == "use" || first.Text == "mod" {
			decls = append(decls, &UseDecl{Line: joinTokens(l.toks)})
			i++
			continue
		}
		baseCol := first.Col
		group := []srcLine{l}
		j := i + 1
		for j < len(lines) {
			f := lines[j].toks[0]
			if f.Col > baseCol {
				group = append(group, lines[j])
				j++
				continue
			}
			if f.Col < baseCol {
				break
			}
			// At the declaration's column: a line with a top-level ':' that
			// comes before any top-level '=' starts a new declaration (a
			// signature); anything else is another clause.
			if looksLikeDeclStart(lines[j].toks) {
				break
			}
			group = append(group, lines[j])
			j++
		}
		d, err := parseDecl(group)
		if err != nil {
			return nil, err
		}
		decls = append(decls, d)
		i = j
	}
	return decls, nil
}

func joinTokens(ts []Token) string {
	var parts []string
	for _, t := range ts {
		parts = append(parts, t.Text)
	}
	return strings.Join(parts, " ")
}

// looksLikeDeclStart reports whether a line at a declaration's column begins
// a new declaration: a signature (a top-level ':' before any top-level '=').
func looksLikeDeclStart(ts []Token) bool {
	colon := findTop(ts, func(t Token) bool { return t.Kind == TColon })
	if colon < 0 {
		return false
	}
	eq := findTop(ts, func(t Token) bool { return t.Kind == TEq })
	return eq < 0 || colon < eq
}

func parseDecl(lines []srcLine) (Decl, error) {
	head := lines[0].toks
	pos := Pos{head[0].Line, head[0].Col}
	k := 0
	var isAbbrev, isAxiom bool
	for k < len(head) && head[k].Kind == TName {
		switch head[k].Text {
		case "abbrev":
			isAbbrev = true
			k++
			continue
		case "postulate", "axiom":
			isAxiom = true
			k++
			continue
		case "pub", "pattern", "unfoldable", "instance":
			k++
			continue
		case "data":
			if k+1 < len(head) {
				return parseData(head[k+1:], lines[1:], pos)
			}
		}
		break
	}
	if k >= len(head) || head[k].Kind != TName {
		return nil, &ParseError{Pos: pos, Msg: "expected a name"}
	}
	return parseFun(head[k:], lines[1:], pos, isAbbrev, isAxiom, head[0].Col)
}

func parseData(head []Token, ctorLines []srcLine, pos Pos) (Decl, error) {
	k := 0
	if k >= len(head) || head[k].Kind != TName {
		return nil, &ParseError{Pos: pos, Msg: "expected the data type's name"}
	}
	name := head[k].Text
	k++
	params, n, err := parseParamBinders(head[k:])
	if err != nil {
		return nil, err
	}
	k += n
	if k < len(head) && head[k].Kind == TName && head[k].Text == "where" {
		// 'data T (params) where': the result is Type 0 by default.
		return finishData(name, params, &Univ{Level: LNumOf(0)}, ctorLines, pos)
	}
	if k >= len(head) || head[k].Kind != TColon {
		return nil, &ParseError{Pos: pos, Msg: "expected ':' after the data type's parameters"}
	}
	k++
	// Drop a trailing 'where'.
	if w := findTop(head[k:], func(t Token) bool { return t.Kind == TName && t.Text == "where" }); w >= 0 {
		head = head[:k+w]
	}
	ep := &exprParser{toks: head[k:]}
	ty, err := ep.parseExpr(0)
	if err != nil {
		return nil, err
	}
	if ep.i != len(ep.toks) {
		return nil, &ParseError{Pos: Pos{ep.toks[ep.i].Line, ep.toks[ep.i].Col}, Msg: "unexpected text in the data type's type"}
	}
	// Index binders are unsupported: every Pi binder here would be an index.
	if _, isPi := ty.(*Pi); isPi {
		return nil, &ParseError{Pos: pos, Msg: "indexed data types are outside this fragment; write only parameters left of ':'"}
	}
	return finishData(name, params, ty, ctorLines, pos)
}

func finishData(name string, params []Binder, ty Term, ctorLines []srcLine, pos Pos) (Decl, error) {
	d := &DataDecl{Name: name, Params: params, Result: ty, Pos: pos}
	for _, l := range ctorLines {
		ts := l.toks
		if len(ts) < 3 || ts[0].Kind != TName || ts[1].Kind != TColon {
			return nil, &ParseError{Pos: Pos{ts[0].Line, ts[0].Col}, Msg: "expected a constructor 'name : type'"}
		}
		cep := &exprParser{toks: ts[2:]}
		ct, err := cep.parseExpr(0)
		if err != nil {
			return nil, err
		}
		bind, _ := telescopeOf(ct)
		d.Ctors = append(d.Ctors, CtorDecl{Name: ts[0].Text, Bind: bind, Pos: Pos{ts[0].Line, ts[0].Col}})
	}
	if len(d.Ctors) == 0 {
		return nil, &ParseError{Pos: pos, Msg: "a data type needs at least one constructor"}
	}
	return d, nil
}

// telescopeOf peels the Pi binders of a function type.
func telescopeOf(t Term) ([]Binder, Term) {
	var bs []Binder
	for {
		pi, ok := t.(*Pi)
		if !ok {
			return bs, t
		}
		bs = append(bs, Binder{Name: pi.Name, Implicit: pi.Implicit, Ty: pi.Dom})
		t = pi.Cod
	}
}

func parseParamBinders(ts []Token) ([]Binder, int, error) {
	var bs []Binder
	i := 0
	for i < len(ts) {
		var implicit bool
		switch ts[i].Kind {
		case TLParen:
			implicit = false
		case TLBrace, TInstanceOpen:
			implicit = true
		default:
			return bs, i, nil
		}
		end := matchingClose(ts, i)
		if end < 0 {
			return nil, i, &ParseError{Pos: Pos{ts[i].Line, ts[i].Col}, Msg: "unclosed binder"}
		}
		names, tyToks, err := splitBinder(ts[i+1 : end])
		if err != nil {
			return nil, i, err
		}
		ep := &exprParser{toks: tyToks}
		ty, err := ep.parseExpr(0)
		if err != nil {
			return nil, i, err
		}
		for _, nm := range names {
			bs = append(bs, Binder{Name: nm, Implicit: implicit, Ty: ty})
		}
		i = end + 1
	}
	return bs, i, nil
}

func splitBinder(ts []Token) ([]string, []Token, error) {
	col := findTop(ts, func(t Token) bool { return t.Kind == TColon })
	if col < 0 {
		return nil, nil, &ParseError{Pos: Pos{ts[0].Line, ts[0].Col}, Msg: "a binder needs ': T'"}
	}
	var names []string
	for _, n := range ts[:col] {
		if n.Kind != TName {
			return nil, nil, &ParseError{Pos: Pos{n.Line, n.Col}, Msg: "expected a binder name"}
		}
		names = append(names, n.Text)
	}
	if len(names) == 0 {
		return nil, nil, &ParseError{Pos: Pos{ts[col].Line, ts[col].Col}, Msg: "a binder needs a name"}
	}
	return names, ts[col+1:], nil
}

func matchingClose(ts []Token, start int) int {
	var close TokenKind
	switch ts[start].Kind {
	case TLParen:
		close = TRParen
	case TLBrace:
		close = TRBrace
	case TInstanceOpen:
		close = TInstanceClose
	case TLBracket:
		close = TRBracket
	default:
		return -1
	}
	depth := 0
	for m := start; m < len(ts); m++ {
		if ts[m].Kind == ts[start].Kind {
			depth++
		} else if ts[m].Kind == close {
			depth--
			if depth == 0 {
				return m
			}
		}
	}
	return -1
}

func parseFun(head []Token, clauseLines []srcLine, pos Pos, isAbbrev, isAxiom bool, baseCol int) (Decl, error) {
	k := 0
	if head[k].Kind != TName {
		return nil, &ParseError{Pos: pos, Msg: "expected a definition name"}
	}
	name := head[k].Text
	k++
	// Optional level parameters {ℓ κ}: parsed and ignored.
	if k < len(head) && head[k].Kind == TLBrace {
		end := matchingClose(head, k)
		if end > 0 {
			onlyNames := true
			for _, t := range head[k+1 : end] {
				if t.Kind != TName && t.Kind != TComma {
					onlyNames = false
				}
			}
			if onlyNames {
				k = end + 1
			}
		}
	}
	if k >= len(head) || head[k].Kind != TColon {
		return nil, &ParseError{Pos: pos, Msg: fmt.Sprintf("expected ':' after %s", name)}
	}
	k++
	ep := &exprParser{toks: head[k:]}
	sig, err := ep.parseExpr(0)
	if err != nil {
		return nil, err
	}
	if ep.i != len(ep.toks) {
		return nil, &ParseError{Pos: Pos{ep.toks[ep.i].Line, ep.toks[ep.i].Col}, Msg: "unexpected text in the signature"}
	}
	if isAxiom {
		return &AxiomDecl{Name: name, Ty: sig, Pos: pos}, nil
	}
	fd := &FunDecl{Name: name, Sig: sig, Pos: pos}
	for m := 0; m < len(clauseLines); m++ {
		ts := clauseLines[m].toks
		if ts[0].Col != baseCol {
			return nil, &ParseError{Pos: Pos{ts[0].Line, ts[0].Col}, Msg: "unexpected indented line; 'where' helpers are outside this fragment"}
		}
		if ts[0].Kind == TName && ts[0].Text == "unfolding" {
			for _, t := range ts[1:] {
				if t.Kind == TName {
					fd.Unfold = append(fd.Unfold, t.Text)
				}
			}
			continue
		}
		eq := findTop(ts, func(t Token) bool { return t.Kind == TEq })
		if eq < 0 {
			return nil, &ParseError{Pos: Pos{ts[0].Line, ts[0].Col}, Msg: "expected '=' in a clause"}
		}
		pats, err := parseClausePatterns(ts[1:eq])
		if err != nil {
			return nil, err
		}
		bodyToks := append([]Token{}, ts[eq+1:]...)
		for m+1 < len(clauseLines) && clauseLines[m+1].toks[0].Col > baseCol {
			m++
			bodyToks = append(bodyToks, clauseLines[m].toks...)
		}
		bep := &exprParser{toks: bodyToks}
		body, err := bep.parseExpr(0)
		if err != nil {
			return nil, err
		}
		if bep.i != len(bep.toks) {
			return nil, &ParseError{Pos: Pos{bep.toks[bep.i].Line, bep.toks[bep.i].Col}, Msg: fmt.Sprintf("unexpected %q in a clause body", bep.toks[bep.i].Text)}
		}
		fd.Clauses = append(fd.Clauses, Clause{Patterns: pats, Body: body, Pos: Pos{ts[0].Line, ts[0].Col}})
	}
	if isAbbrev {
		if len(fd.Clauses) != 1 || len(fd.Clauses[0].Patterns) != 0 {
			return nil, &ParseError{Pos: pos, Msg: "an abbrev takes a single clause with no patterns"}
		}
		return &AbbrevDecl{Fun: fd}, nil
	}
	if len(fd.Clauses) == 0 {
		return nil, &ParseError{Pos: pos, Msg: fmt.Sprintf("%s has a signature but no clauses", name)}
	}
	return fd, nil
}

func findTop(ts []Token, pred func(Token) bool) int {
	depth := 0
	for i, t := range ts {
		switch t.Kind {
		case TLParen, TLBrace, TLBracket, TInstanceOpen:
			depth++
		case TRParen, TRBrace, TRBracket, TInstanceClose:
			depth--
		default:
			if depth == 0 && pred(t) {
				return i
			}
		}
	}
	return -1
}

func parseClausePatterns(ts []Token) ([]Pattern, error) {
	pp := &patParser{toks: ts}
	var ps []Pattern
	for pp.i < len(pp.toks) {
		p, err := pp.parsePattern()
		if err != nil {
			return nil, err
		}
		ps = append(ps, p)
	}
	return ps, nil
}

// --- Patterns ---

type patParser struct {
	toks []Token
	i    int
	// greedy allows bare names as constructor arguments, which is how a
	// pattern inside parentheses is read: (suc n) is suc applied to n.
	greedy bool
}

func (p *patParser) peek() *Token {
	if p.i >= len(p.toks) {
		return nil
	}
	return &p.toks[p.i]
}

func (p *patParser) parsePattern() (Pattern, error) {
	return p.parsePatternDepth(false)
}

func (p *patParser) parsePatternDepth(inParens bool) (Pattern, error) {
	t := p.peek()
	if t == nil {
		return nil, &ParseError{Pos: Pos{1, 1}, Msg: "expected a pattern"}
	}
	switch t.Kind {
	case TUnderscore:
		p.i++
		return &PWild{}, nil
	case TLParen:
		p.i++
		save := p.greedy
		p.greedy = true
		inner, err := p.parsePatternDepth(true)
		p.greedy = save
		if err != nil {
			return nil, err
		}
		if p.peek() == nil || p.peek().Kind != TRParen {
			return nil, &ParseError{Pos: Pos{t.Line, t.Col}, Msg: "expected ')' in a pattern"}
		}
		p.i++
		return inner, nil
	case TName:
		name := t.Text
		p.i++
		var args []Pattern
		// A pattern group inside parentheses reads juxtaposed names as
		// constructor fields; at the top level of a clause each bare name
		// is one argument pattern.
		for p.greedy && p.peek() != nil {
			nt := p.peek()
			if nt.Kind == TLParen {
				p.i++
				arg, err := p.parsePatternDepth(true)
				if err != nil {
					return nil, err
				}
				if p.peek() == nil || p.peek().Kind != TRParen {
					return nil, &ParseError{Pos: Pos{nt.Line, nt.Col}, Msg: "expected ')' in a pattern"}
				}
				p.i++
				args = append(args, arg)
				continue
			}
			if nt.Kind == TName && !isReserved(nt.Text) {
				p.i++
				args = append(args, &PName{Name: nt.Text})
				continue
			}
			break
		}
		return &PName{Name: name, Args: args}, nil
	}
	return nil, &ParseError{Pos: Pos{t.Line, t.Col}, Msg: fmt.Sprintf("unexpected %q in a pattern", t.Text)}
}

func isReserved(s string) bool {
	switch s {
	case "data", "record", "deriving", "module", "where", "use", "mod", "pub", "package", "open", "as", "unfoldable", "abbrev", "axiom", "unfold", "unfolding", "ruleset", "mutual", "infix", "infixl", "infixr", "elim", "let", "in", "do", "λ", "Type", "𝕀", "𝔽", "coe", "fcoe", "tcoe", "hcom", "com":
		return true
	}
	return false
}

// --- Expressions ---

type exprParser struct {
	toks []Token
	i    int
}

func (e *exprParser) peek() *Token {
	if e.i >= len(e.toks) {
		return nil
	}
	return &e.toks[e.i]
}

func (e *exprParser) next() *Token {
	t := e.peek()
	if t != nil {
		e.i++
	}
	return t
}

func (e *exprParser) errf(format string, args ...any) error {
	pos := Pos{1, 1}
	if t := e.peek(); t != nil {
		pos = Pos{t.Line, t.Col}
	} else if len(e.toks) > 0 {
		last := e.toks[len(e.toks)-1]
		pos = Pos{last.Line, last.Col}
	}
	return &ParseError{Pos: pos, Msg: fmt.Sprintf(format, args...)}
}

// parseExpr parses an expression with a minimum precedence.
// → 10, × 20, ≡ 30; application binds tighter.
func (e *exprParser) parseExpr(minPrec int) (Term, error) {
	left, err := e.parseApp()
	if err != nil {
		return nil, err
	}
	for {
		t := e.peek()
		if t == nil || t.Kind != TName {
			return left, nil
		}
		var prec int
		switch t.Text {
		case "→":
			prec = 10
		case "×":
			prec = 20
		case "≡":
			prec = 30
		default:
			return left, nil
		}
		if prec < minPrec {
			return left, nil
		}
		e.next()
		nextMin := prec + 1
		if t.Text == "→" || t.Text == "×" {
			nextMin = prec
		}
		right, err := e.parseExpr(nextMin)
		if err != nil {
			return nil, err
		}
		switch t.Text {
		case "→":
			left = &Pi{Name: "", Dom: left, Cod: right}
		case "×":
			left = &Sigma{Name: "", Dom: left, Cod: right}
		case "≡":
			left = &PathT{Left: left, Right: right}
		}
	}
}

func startsAtom(t *Token) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case TName:
		switch t.Text {
		case "→", "×", "≡", "↦", "=", "|", "where", "in":
			return false
		}
		return true
	case TNum, TLParen, TLBracket, TUnderscore, THole, TProbeOpen:
		return true
	}
	return false
}

func (e *exprParser) parseApp() (Term, error) {
	fn, err := e.parseAtom()
	if err != nil {
		return nil, err
	}
	for {
		t := e.peek()
		if t == nil {
			return fn, nil
		}
		if t.Kind == TDot && e.i+1 < len(e.toks) && e.toks[e.i+1].Kind == TNum {
			e.next()
			num := e.next()
			fn = &Proj{T: fn, Field: num.N}
			continue
		}
		if t.Kind == TLBrace && !e.braceIsBinder() {
			arg, err := e.parseImplicitArg()
			if err != nil {
				return nil, err
			}
			fn = &App{Fn: fn, Arg: arg.term, Implicit: true, ArgName: arg.name}
			continue
		}
		if startsAtom(t) {
			arg, err := e.parseAtom()
			if err != nil {
				return nil, err
			}
			fn = &App{Fn: fn, Arg: arg}
			continue
		}
		return fn, nil
	}
}

type implicitArg struct {
	name string
	term Term
}

func (e *exprParser) parseImplicitArg() (implicitArg, error) {
	e.next() // {
	start := e.i
	depth := 0
	for e.i < len(e.toks) {
		tt := e.toks[e.i]
		if depth == 0 && tt.Kind == TRBrace {
			break
		}
		switch tt.Kind {
		case TLParen, TLBracket, TLBrace, TInstanceOpen:
			depth++
		case TRParen, TRBracket, TRBrace, TInstanceClose:
			depth--
		}
		e.i++
	}
	if e.i >= len(e.toks) {
		return implicitArg{}, e.errf("unclosed implicit argument")
	}
	inner := e.toks[start:e.i]
	e.next()
	if eq := findTop(inner, func(t Token) bool { return t.Kind == TEq }); eq > 0 {
		if len(inner[:eq]) != 1 || inner[0].Kind != TName {
			return implicitArg{}, e.errf("expected a name in an implicit argument")
		}
		ap := &exprParser{toks: inner[eq+1:]}
		term, err := ap.parseExpr(0)
		if err != nil {
			return implicitArg{}, err
		}
		return implicitArg{name: inner[0].Text, term: term}, nil
	}
	ap := &exprParser{toks: inner}
	term, err := ap.parseExpr(0)
	if err != nil {
		return implicitArg{}, err
	}
	return implicitArg{term: term}, nil
}

func (e *exprParser) braceIsBinder() bool {
	end := matchingClose(e.toks, e.i)
	return end > 0 && end+1 < len(e.toks) && e.toks[end+1].Kind == TName && e.toks[end+1].Text == "→"
}

func (e *exprParser) parseAtom() (Term, error) {
	t := e.peek()
	if t == nil {
		return nil, e.errf("expected a term")
	}
	switch t.Kind {
	case TNum:
		e.next()
		return &Lit{N: t.N}, nil
	case TUnderscore:
		e.next()
		return &Placeholder{}, nil
	case THole:
		e.next()
		return &Hole{Name: t.Text}, nil
	case TProbeOpen:
		start := e.i + 1
		depth := 0
		end := -1
		for m := start; m < len(e.toks); m++ {
			tt := e.toks[m]
			switch tt.Kind {
			case TLParen, TLBracket, TLBrace:
				depth++
			case TRParen, TRBracket, TRBrace:
				depth--
			}
			if tt.Kind == TProbeEnd && depth == 0 {
				end = m
				break
			}
		}
		if end < 0 {
			return nil, e.errf("unclosed probe")
		}
		inner := e.toks[start:end]
		e.i = end + 1
		ip := &exprParser{toks: inner}
		return ip.parseExpr(0)
	case TLParen:
		if pi, ok, err := e.tryBinderPi(); err != nil {
			return nil, err
		} else if ok {
			return pi, nil
		}
		e.next()
		var elems []Term
		for {
			if e.peek() != nil && e.peek().Kind == TRParen {
				e.next()
				break
			}
			el, err := e.parseExpr(0)
			if err != nil {
				return nil, err
			}
			elems = append(elems, el)
			n := e.peek()
			if n != nil && n.Kind == TComma {
				e.next()
				continue
			}
			if n != nil && n.Kind == TRParen {
				e.next()
				break
			}
			return nil, e.errf("expected ',' or ')'")
		}
		if len(elems) == 1 {
			return elems[0], nil
		}
		if len(elems) == 2 {
			return &Pair{Fst: elems[0], Snd: elems[1]}, nil
		}
		return nil, e.errf("only binary tuples are supported")
	case TLBrace, TInstanceOpen:
		if pi, ok, err := e.tryBinderPi(); err != nil {
			return nil, err
		} else if ok {
			return pi, nil
		}
		return nil, e.errf("unexpected binder")
	case TLBracket:
		e.next()
		var elems []Term
		for {
			if e.peek() != nil && e.peek().Kind == TRBracket {
				e.next()
				break
			}
			el, err := e.parseExpr(0)
			if err != nil {
				return nil, err
			}
			elems = append(elems, el)
			if e.peek() != nil && e.peek().Kind == TComma {
				e.next()
				continue
			}
			if e.peek() != nil && e.peek().Kind == TRBracket {
				e.next()
				break
			}
			return nil, e.errf("expected ',' or ']' in a list")
		}
		return &ListLit{Elems: elems}, nil
	case TName:
		switch t.Text {
		case "λ":
			e.next()
			var names []string
			for {
				tt := e.peek()
				if tt == nil {
					return nil, e.errf("unclosed λ")
				}
				if tt.Kind == TDot {
					e.next()
					break
				}
				if tt.Kind != TName {
					return nil, e.errf("expected a binder name in λ")
				}
				names = append(names, tt.Text)
				e.next()
			}
			body, err := e.parseExpr(0)
			if err != nil {
				return nil, err
			}
			for i := len(names) - 1; i >= 0; i-- {
				body = &Lam{Name: names[i], Body: body}
			}
			return body, nil
		case "let":
			return e.parseLet()
		case "Type":
			e.next()
			lvl, err := e.parseLevel()
			if err != nil {
				return nil, err
			}
			return &Univ{Level: lvl}, nil
		case "𝕀":
			e.next()
			return &Interval{}, nil
		}
		e.next()
		return &Ident{Name: t.Text}, nil
	}
	return nil, e.errf("expected a term, found %q", t.Text)
}

func (e *exprParser) parseLet() (Term, error) {
	e.next()
	if e.peek() == nil || e.peek().Kind != TName {
		return nil, e.errf("expected a name after 'let'")
	}
	name := e.next().Text
	var ann Term
	if e.peek() != nil && e.peek().Kind == TColon {
		e.next()
		start := e.i
		depth := 0
		for e.i < len(e.toks) {
			tt := e.toks[e.i]
			if depth == 0 && tt.Kind == TEq {
				break
			}
			switch tt.Kind {
			case TLParen, TLBracket, TLBrace:
				depth++
			case TRParen, TRBracket, TRBrace:
				depth--
			}
			e.i++
		}
		ap := &exprParser{toks: e.toks[start:e.i]}
		var err error
		ann, err = ap.parseExpr(0)
		if err != nil {
			return nil, err
		}
	}
	if e.peek() == nil || e.peek().Kind != TEq {
		return nil, e.errf("expected '=' in a let")
	}
	e.next()
	start := e.i
	depth := 0
	for e.i < len(e.toks) {
		tt := e.toks[e.i]
		if depth == 0 && tt.Kind == TName && tt.Text == "in" {
			break
		}
		switch tt.Kind {
		case TLParen, TLBracket, TLBrace:
			depth++
		case TRParen, TRBracket, TRBrace:
			depth--
		}
		e.i++
	}
	if e.i >= len(e.toks) {
		return nil, e.errf("expected 'in' in a let")
	}
	vp := &exprParser{toks: e.toks[start:e.i]}
	val, err := vp.parseExpr(0)
	if err != nil {
		return nil, err
	}
	e.next()
	body, err := e.parseExpr(0)
	if err != nil {
		return nil, err
	}
	return &Let{Name: name, Ann: ann, Val: val, Body: body}, nil
}

// tryBinderPi parses one or more binder groups followed by →:
// '(x y : A) → B', '{A : Type 0} {B : Type 0} → C', '⦃x : A⦄ → B'.
func (e *exprParser) tryBinderPi() (Term, bool, error) {
	save := e.i
	var groups [][]Binder
	for {
		t := e.peek()
		if t == nil {
			e.i = save
			return nil, false, nil
		}
		switch t.Kind {
		case TLParen, TLBrace, TInstanceOpen:
		default:
			if len(groups) == 0 {
				e.i = save
				return nil, false, nil
			}
			goto arrows
		}
		end := matchingClose(e.toks, e.i)
		if end < 0 {
			e.i = save
			return nil, false, nil
		}
		names, tyToks, err := splitBinder(e.toks[e.i+1 : end])
		if err != nil {
			if len(groups) == 0 {
				e.i = save
				return nil, false, nil
			}
			return nil, false, err
		}
		tp := &exprParser{toks: tyToks}
		ty, err := tp.parseExpr(0)
		if err != nil {
			return nil, false, err
		}
		implicit := t.Kind != TLParen
		var bs []Binder
		for _, nm := range names {
			bs = append(bs, Binder{Name: nm, Implicit: implicit, Ty: ty})
		}
		groups = append(groups, bs)
		e.i = end + 1
	}
arrows:
	if e.peek() == nil || e.peek().Kind != TName || e.peek().Text != "→" {
		e.i = save
		return nil, false, nil
	}
	e.next()
	body, err := e.parseExpr(0)
	if err != nil {
		return nil, false, err
	}
	for gi := len(groups) - 1; gi >= 0; gi-- {
		for i := len(groups[gi]) - 1; i >= 0; i-- {
			b := groups[gi][i]
			body = &Pi{Name: b.Name, Implicit: b.Implicit, Dom: b.Ty, Cod: body}
		}
	}
	return body, true, nil
}

func (e *exprParser) parseLevel() (*LvlExpr, error) {
	t := e.peek()
	if t == nil {
		return nil, e.errf("expected a level after Type")
	}
	if t.Kind == TNum {
		e.next()
		return LNumOf(t.N), nil
	}
	if t.Kind == TLParen {
		e.next()
		l, err := e.parseLevelExpr(0)
		if err != nil {
			return nil, err
		}
		if e.peek() == nil || e.peek().Kind != TRParen {
			return nil, e.errf("expected ')' in a level")
		}
		e.next()
		return l, nil
	}
	if t.Kind == TName {
		e.next()
		return LVarOf(t.Text), nil
	}
	return nil, e.errf("expected a level after Type")
}

func (e *exprParser) parseLevelExpr(minPrec int) (*LvlExpr, error) {
	left, err := e.parseLevelAtom()
	if err != nil {
		return nil, err
	}
	for {
		t := e.peek()
		if t == nil || t.Kind != TName {
			return left, nil
		}
		var prec int
		switch t.Text {
		case "⊔":
			prec = 10
		case "+":
			prec = 20
		default:
			return left, nil
		}
		if prec < minPrec {
			return left, nil
		}
		e.next()
		right, err := e.parseLevelExpr(prec + 1)
		if err != nil {
			return nil, err
		}
		if t.Text == "⊔" {
			left = LMaxOf(left, right)
		} else {
			left = LAddOf(left, right)
		}
	}
}

func (e *exprParser) parseLevelAtom() (*LvlExpr, error) {
	t := e.peek()
	if t == nil {
		return nil, e.errf("expected a level")
	}
	switch t.Kind {
	case TNum:
		e.next()
		return LNumOf(t.N), nil
	case TName:
		e.next()
		return LVarOf(t.Text), nil
	case TLParen:
		e.next()
		l, err := e.parseLevelExpr(0)
		if err != nil {
			return nil, err
		}
		if e.peek() == nil || e.peek().Kind != TRParen {
			return nil, e.errf("expected ')' in a level")
		}
		e.next()
		return l, nil
	}
	return nil, e.errf("expected a level")
}
