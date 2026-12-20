package tt

import (
	"fmt"
	"strconv"
	"strings"
)

// freshVar returns a fresh variable value at the next free level.
func (g *Globals) freshVar(name string) Value {
	l := g.FreshLevel
	g.FreshLevel++
	if name == "" {
		name = "x"
	}
	return &VNeutral{Head: &HVar{Level: l, Name: name}}
}

// Quote turns a value into a term relative to a context of size lvl.
func (g *Globals) Quote(v Value, lvl int) Term {
	v = g.force(v)
	switch v := v.(type) {
	case *VType:
		return &Univ{Level: LNumOf(v.Level)}
	case *VInterval:
		return &Interval{}
	case *VDim:
		return &DimLit{N: v.End}
	case *VLit:
		return &Lit{N: v.N}
	case *VLam:
		fresh := g.freshVar(v.Name)
		return &Lam{Name: v.Name, Body: g.Quote(v.Body(fresh), lvl+1)}
	case *VPi:
		dom := g.Quote(v.Dom, lvl)
		fresh := g.freshVar(v.Name)
		cod := g.Quote(v.Cod(fresh), lvl+1)
		return &Pi{Name: v.Name, Implicit: v.Implicit, Dom: dom, Cod: cod}
	case *VSig:
		dom := g.Quote(v.Dom, lvl)
		fresh := g.freshVar(v.Name)
		cod := g.Quote(v.Cod(fresh), lvl+1)
		return &Sigma{Name: v.Name, Dom: dom, Cod: cod}
	case *VPair:
		return &Pair{Fst: g.Quote(v.Fst, lvl), Snd: g.Quote(v.Snd, lvl)}
	case *VPath:
		return &PathT{Ty: g.Quote(v.Ty, lvl), Left: g.Quote(v.Left, lvl), Right: g.Quote(v.Right, lvl)}
	case *VData:
		var t Term = &Const{Name: v.Name}
		for _, a := range v.Args {
			t = &App{Fn: t, Arg: g.Quote(a, lvl)}
		}
		return t
	case *VNeutral:
		if n, ok := g.natOf(v); ok {
			return &Lit{N: n}
		}
		var t Term
		switch h := v.Head.(type) {
		case *HVar:
			idx := lvl - 1 - h.Level
			if idx < 0 {
				// A variable outside the quoted context: print by name.
				return &Ident{Name: h.Name}
			}
			t = &Var{Idx: idx}
		case *HGlobal:
			if h.Open {
				t = &Opened{Name: h.G.Name}
			} else {
				t = &Const{Name: h.G.Name}
			}
		case *HMeta:
			t = &Meta{Id: h.Id}
		case *HCtor:
			t = &Const{Name: h.C.Name}
		case *HProj:
			t = &Proj{T: g.Quote(h.T, lvl), Field: h.Field}
		case *HElim:
			var cs []ElimCase
			for _, c := range h.Cases {
				cs = append(cs, ElimCase{Pattern: c.Pattern, Body: c.Body})
			}
			t = &Elim{Scrutinee: g.Quote(h.Scrut, lvl), Cases: cs}
		default:
			t = &Const{Name: "?"}
		}
		for _, a := range v.Spine {
			t = &App{Fn: t, Arg: g.Quote(a.V, lvl), Implicit: a.Implicit, ArgName: a.Name}
		}
		return t
	}
	return &Const{Name: "?"}
}

// natAny reads either a literal or a canonical ℕ constructor chain.
func (g *Globals) natAny(v Value) (int, bool) {
	if lit, ok := v.(*VLit); ok {
		return lit.N, true
	}
	return g.natOf(v)
}

// natOf reads a canonical ℕ value (a chain of zero/suc constructors) as a
// natural number.
func (g *Globals) natOf(v Value) (int, bool) {
	v = g.force(v)
	n := 0
	for {
		nv, ok := v.(*VNeutral)
		if !ok {
			return 0, false
		}
		h, ok := nv.Head.(*HCtor)
		if !ok || h.C.Data == nil || h.C.Data.Name != "ℕ" {
			return 0, false
		}
		switch h.C.Name {
		case "zero":
			return n, len(nv.Spine) == 0
		case "suc":
			if len(nv.Spine) != 1 {
				return 0, false
			}
			n++
			v = nv.Spine[0].V
		default:
			return 0, false
		}
	}
}

// Unify compares two values, solving metavariables.
func (g *Globals) Unify(a, b Value) (bool, error) {
	a = g.force(a)
	b = g.force(b)
	// Natural numbers: a literal and a constructor chain (or two chains) are
	// equal when their values are.
	if na, ok := g.natAny(a); ok {
		if nb, ok := g.natAny(b); ok {
			return na == nb, nil
		}
	}
	if na, ok := a.(*VNeutral); ok && len(na.Spine) == 0 {
		if h, ok := na.Head.(*HMeta); ok {
			return g.solveMeta(h.Id, b)
		}
	}
	if nb, ok := b.(*VNeutral); ok && len(nb.Spine) == 0 {
		if h, ok := nb.Head.(*HMeta); ok {
			return g.solveMeta(h.Id, a)
		}
	}
	switch a := a.(type) {
	case *VType:
		bt, ok := b.(*VType)
		return ok && a.Level == bt.Level, nil
	case *VInterval:
		_, ok := b.(*VInterval)
		return ok, nil
	case *VDim:
		bd, ok := b.(*VDim)
		return ok && a.End == bd.End, nil
	case *VLit:
		bl, ok := b.(*VLit)
		return ok && a.N == bl.N, nil
	case *VPair:
		bp, ok := b.(*VPair)
		if !ok {
			return false, nil
		}
		if ok, err := g.Unify(a.Fst, bp.Fst); err != nil || !ok {
			return ok, err
		}
		return g.Unify(a.Snd, bp.Snd)
	case *VPath:
		bp, ok := b.(*VPath)
		if !ok {
			return false, nil
		}
		if ok, err := g.Unify(a.Ty, bp.Ty); err != nil || !ok {
			return ok, err
		}
		if ok, err := g.Unify(a.Left, bp.Left); err != nil || !ok {
			return ok, err
		}
		return g.Unify(a.Right, bp.Right)
	case *VPi:
		bp, ok := b.(*VPi)
		if !ok || a.Implicit != bp.Implicit {
			return false, nil
		}
		if ok, err := g.Unify(a.Dom, bp.Dom); err != nil || !ok {
			return ok, err
		}
		f := g.freshVar(a.Name)
		return g.Unify(a.Cod(f), bp.Cod(f))
	case *VSig:
		bs, ok := b.(*VSig)
		if !ok {
			return false, nil
		}
		if ok, err := g.Unify(a.Dom, bs.Dom); err != nil || !ok {
			return ok, err
		}
		f := g.freshVar(a.Name)
		return g.Unify(a.Cod(f), bs.Cod(f))
	case *VLam:
		if bl, ok := b.(*VLam); ok {
			f := g.freshVar(a.Name)
			return g.Unify(a.Body(f), bl.Body(f))
		}
		f := g.freshVar(a.Name)
		return g.Unify(a.Body(f), g.apply(b, VArg{V: f}))
	case *VData:
		bd, ok := b.(*VData)
		if !ok || a.Name != bd.Name || len(a.Args) != len(bd.Args) {
			return false, nil
		}
		for i := range a.Args {
			if ok, err := g.Unify(a.Args[i], bd.Args[i]); err != nil || !ok {
				return ok, err
			}
		}
		return true, nil
	case *VNeutral:
		bn, ok := b.(*VNeutral)
		if !ok {
			return false, nil
		}
		if ok, err := g.unifyHeads(a, bn); err != nil || !ok {
			return ok, err
		}
		if len(a.Spine) != len(bn.Spine) {
			return false, nil
		}
		for i := range a.Spine {
			if a.Spine[i].Implicit != bn.Spine[i].Implicit {
				return false, nil
			}
			if ok, err := g.Unify(a.Spine[i].V, bn.Spine[i].V); err != nil || !ok {
				return ok, err
			}
		}
		return true, nil
	}
	return false, nil
}

func (g *Globals) unifyHeads(a, b *VNeutral) (bool, error) {
	switch ah := a.Head.(type) {
	case *HVar:
		bh, ok := b.Head.(*HVar)
		return ok && ah.Level == bh.Level, nil
	case *HGlobal:
		bh, ok := b.Head.(*HGlobal)
		return ok && ah.G == bh.G, nil
	case *HMeta:
		bh, ok := b.Head.(*HMeta)
		if ok && ah.Id == bh.Id {
			return true, nil
		}
		return g.solveMeta(ah.Id, b)
	case *HCtor:
		bh, ok := b.Head.(*HCtor)
		return ok && ah.C == bh.C, nil
	case *HProj:
		bh, ok := b.Head.(*HProj)
		if !ok || ah.Field != bh.Field {
			return false, nil
		}
		return g.Unify(ah.T, bh.T)
	case *HElim:
		bh, ok := b.Head.(*HElim)
		if !ok {
			return false, nil
		}
		return g.Unify(ah.Scrut, bh.Scrut)
	}
	return false, nil
}

// solveMeta fills a metavariable if its solution is in scope.
func (g *Globals) solveMeta(id int, v Value) (bool, error) {
	m := g.Meta(id)
	if m == nil {
		return false, nil
	}
	if m.Solved != nil {
		return g.Unify(m.Solved, v)
	}
	if g.occursMeta(v, id, 0) {
		return false, nil
	}
	if !g.solutionInScope(v, len(m.Env), 0) {
		return false, nil
	}
	m.Solved = v
	return true, nil
}

func (g *Globals) occursMeta(v Value, id, depth int) bool {
	if depth > 200 {
		return true
	}
	v = g.force(v)
	switch v := v.(type) {
	case *VNeutral:
		if h, ok := v.Head.(*HMeta); ok && h.Id == id {
			return true
		}
		for _, a := range v.Spine {
			if g.occursMeta(a.V, id, depth+1) {
				return true
			}
		}
		if h, ok := v.Head.(*HProj); ok {
			return g.occursMeta(h.T, id, depth+1)
		}
	case *VLam:
		f := g.freshVar("occ")
		return g.occursMeta(v.Body(f), id, depth+1)
	case *VPi:
		if g.occursMeta(v.Dom, id, depth+1) {
			return true
		}
		f := g.freshVar("occ")
		return g.occursMeta(v.Cod(f), id, depth+1)
	case *VSig:
		if g.occursMeta(v.Dom, id, depth+1) {
			return true
		}
		f := g.freshVar("occ")
		return g.occursMeta(v.Cod(f), id, depth+1)
	case *VPair:
		return g.occursMeta(v.Fst, id, depth+1) || g.occursMeta(v.Snd, id, depth+1)
	case *VPath:
		return g.occursMeta(v.Ty, id, depth+1) || g.occursMeta(v.Left, id, depth+1) || g.occursMeta(v.Right, id, depth+1)
	case *VData:
		for _, a := range v.Args {
			if g.occursMeta(a, id, depth+1) {
				return true
			}
		}
	}
	return false
}

// solutionInScope reports whether every variable in v has level below the
// context size n (i.e. was in scope where the meta was created).
func (g *Globals) solutionInScope(v Value, n, depth int) bool {
	if depth > 200 {
		return false
	}
	switch v := v.(type) {
	case *VNeutral:
		if h, ok := v.Head.(*HVar); ok && h.Level >= n {
			return false
		}
		if h, ok := v.Head.(*HProj); ok && !g.solutionInScope(h.T, n, depth+1) {
			return false
		}
		for _, a := range v.Spine {
			if !g.solutionInScope(a.V, n, depth+1) {
				return false
			}
		}
	case *VLam:
		f := g.freshVar("scope")
		return g.solutionInScope(v.Body(f), n, depth+1)
	case *VPi:
		if !g.solutionInScope(v.Dom, n, depth+1) {
			return false
		}
		f := g.freshVar("scope")
		return g.solutionInScope(v.Cod(f), n, depth+1)
	case *VSig:
		if !g.solutionInScope(v.Dom, n, depth+1) {
			return false
		}
		f := g.freshVar("scope")
		return g.solutionInScope(v.Cod(f), n, depth+1)
	case *VPair:
		return g.solutionInScope(v.Fst, n, depth+1) && g.solutionInScope(v.Snd, n, depth+1)
	case *VPath:
		return g.solutionInScope(v.Ty, n, depth+1) && g.solutionInScope(v.Left, n, depth+1) && g.solutionInScope(v.Right, n, depth+1)
	case *VData:
		for _, a := range v.Args {
			if !g.solutionInScope(a, n, depth+1) {
				return false
			}
		}
	}
	return true
}

// Convert reports whether two values are definitionally equal.
func (g *Globals) Convert(a, b Value) (bool, error) {
	return g.Unify(a, b)
}

// ShowValue prints a closed value.
func ShowValue(v Value) string {
	g := &Globals{}
	return g.ShowValueIn(v, 0, nil)
}

// ShowValueIn prints a value quoted in a context of size lvl.
func (g *Globals) ShowValueIn(v Value, lvl int, names []string) string {
	return PrintTerm(g.Quote(v, lvl), names)
}

func contextNames(ctx Context) []string {
	names := make([]string, len(ctx))
	for i, c := range ctx {
		names[i] = c.Name
	}
	return names
}

// PrintTerm renders a term, naming de Bruijn indices with a context.
func PrintTerm(t Term, names []string) string {
	p := &printer{names: names, ctxSize: len(names)}
	return p.term(t, 0)
}

type printer struct {
	names   []string
	ctxSize int
}

func (p *printer) varName(idx int) string {
	// idx 0 is the innermost binder; if the name list covers it, use the
	// name, else show the level-like fallback.
	j := p.ctxSize - 1 - idx
	if j >= 0 && j < len(p.names) {
		return p.names[j]
	}
	return fmt.Sprintf("#%d", idx)
}

const (
	precArrow = 10
	precSigma = 20
	precPath  = 30
	precApp   = 100
	precAtom  = 110
)

func (p *printer) term(t Term, prec int) string {
	s, pr := p.render(t)
	if pr < prec {
		return "(" + s + ")"
	}
	return s
}

func (p *printer) render(t Term) (string, int) {
	switch t := t.(type) {
	case *Var:
		return p.varName(t.Idx), precAtom
	case *Const:
		return t.Name, precAtom
	case *Opened:
		return t.Name, precAtom
	case *Ident:
		return t.Name, precAtom
	case *Univ:
		return "Type " + PrintLevel(t.Level), precAtom
	case *Interval:
		return "𝕀", precAtom
	case *DimLit:
		return strconv.Itoa(t.N), precAtom
	case *Lit:
		return strconv.Itoa(t.N), precAtom
	case *Meta:
		return fmt.Sprintf("?%d", t.Id), precAtom
	case *Hole:
		if t.Name == "" {
			return "?", precAtom
		}
		return "?" + t.Name, precAtom
	case *Placeholder:
		return "_", precAtom
	case *Pi:
		dom := p.term(t.Dom, precArrow+1)
		cod := p.term(t.Cod, precArrow)
		if t.Name == "" || t.Name == "_" {
			if t.Implicit {
				return "{" + dom + "} → " + cod, precArrow
			}
			return dom + " → " + cod, precArrow
		}
		op, cl := "(", ")"
		if t.Implicit {
			op, cl = "{", "}"
		}
		return op + t.Name + " : " + dom + cl + " → " + cod, precArrow
	case *Sigma:
		name := t.Name
		if name == "" || name == "_" {
			name = "_"
		}
		return "(" + name + " : " + p.term(t.Dom, precSigma+1) + ") × " + p.term(t.Cod, precSigma), precSigma
	case *Lam:
		return "λ " + t.Name + ". " + p.term(t.Body, 0), precArrow
	case *App:
		fn := p.term(t.Fn, precApp)
		arg := p.term(t.Arg, precApp+1)
		if t.Implicit {
			if t.ArgName != "" {
				return fn + " {" + t.ArgName + " = " + arg + "}", precApp
			}
			return fn + " {" + arg + "}", precApp
		}
		return fn + " " + arg, precApp
	case *Pair:
		return "(" + p.term(t.Fst, 0) + ", " + p.term(t.Snd, 0) + ")", precAtom
	case *Proj:
		return p.term(t.T, precApp) + "." + strconv.Itoa(t.Field), precApp
	case *PathT:
		if t.Ty == nil {
			return p.term(t.Left, precPath+1) + " ≡ " + p.term(t.Right, precPath+1), precPath
		}
		return p.term(t.Left, precPath+1) + " ≡ " + p.term(t.Right, precPath+1), precPath
	case *Let:
		s := "let " + t.Name
		if t.Ann != nil {
			s += " : " + p.term(t.Ann, 0)
		}
		return s + " = " + p.term(t.Val, 0) + " in " + p.term(t.Body, 0), 0
	case *ListLit:
		var parts []string
		for _, el := range t.Elems {
			parts = append(parts, p.term(el, 0))
		}
		return "[" + strings.Join(parts, ", ") + "]", precAtom
	case *Tuple:
		var parts []string
		for _, el := range t.Elems {
			parts = append(parts, p.term(el, 0))
		}
		return "(" + strings.Join(parts, ", ") + ")", precAtom
	case *Elim:
		var parts []string
		for _, c := range t.Cases {
			parts = append(parts, printPattern(c.Pattern)+" ↦ "+p.term(c.Body, 0))
		}
		s := "elim "
		if t.Scrutinee != nil {
			s += p.term(t.Scrutinee, precApp) + " "
		}
		return s + "[ " + strings.Join(parts, " | ") + " ]", precAtom
	}
	return "?", 0
}

func printPattern(pat Pattern) string {
	switch pat := pat.(type) {
	case *PVar:
		return pat.Name
	case *PWild:
		return "_"
	case *PName:
		s := pat.Name
		for _, a := range pat.Args {
			s += " (" + printPattern(a) + ")"
		}
		return s
	case *PCon:
		s := pat.Name
		for _, a := range pat.Args {
			s += " (" + printPattern(a) + ")"
		}
		return s
	}
	return "_"
}

// zonk replaces solved metavariables in a term by their solutions, quoted
// relative to a context of lvl binders. Unsolved metavariables stay.
func (g *Globals) zonk(t Term, lvl int) Term {
	switch t := t.(type) {
	case *Meta:
		m := g.Meta(t.Id)
		if m != nil && m.Solved != nil {
			return g.zonk(g.Quote(m.Solved, lvl), lvl)
		}
		return t
	case *App:
		return &App{Fn: g.zonk(t.Fn, lvl), Arg: g.zonk(t.Arg, lvl), Implicit: t.Implicit, ArgName: t.ArgName}
	case *Lam:
		return &Lam{Name: t.Name, Body: g.zonk(t.Body, lvl+1)}
	case *Pi:
		return &Pi{Name: t.Name, Implicit: t.Implicit, Dom: g.zonk(t.Dom, lvl), Cod: g.zonk(t.Cod, lvl+1)}
	case *Sigma:
		return &Sigma{Name: t.Name, Dom: g.zonk(t.Dom, lvl), Cod: g.zonk(t.Cod, lvl+1)}
	case *Pair:
		return &Pair{Fst: g.zonk(t.Fst, lvl), Snd: g.zonk(t.Snd, lvl)}
	case *Proj:
		return &Proj{T: g.zonk(t.T, lvl), Field: t.Field}
	case *PathT:
		return &PathT{Ty: g.zonk(t.Ty, lvl), Left: g.zonk(t.Left, lvl), Right: g.zonk(t.Right, lvl)}
	case *Let:
		var ann Term
		if t.Ann != nil {
			ann = g.zonk(t.Ann, lvl)
		}
		return &Let{Name: t.Name, Ann: ann, Val: g.zonk(t.Val, lvl), Body: g.zonk(t.Body, lvl+1)}
	case *Elim:
		var scr Term
		if t.Scrutinee != nil {
			scr = g.zonk(t.Scrutinee, lvl)
		}
		var cs []ElimCase
		for _, c := range t.Cases {
			cs = append(cs, ElimCase{Pattern: c.Pattern, Body: g.zonk(c.Body, lvl)})
		}
		return &Elim{Scrutinee: scr, Cases: cs}
	case *ListLit:
		var els []Term
		for _, el := range t.Elems {
			els = append(els, g.zonk(el, lvl))
		}
		return &ListLit{Elems: els}
	case *Tuple:
		var els []Term
		for _, el := range t.Elems {
			els = append(els, g.zonk(el, lvl))
		}
		return &Tuple{Elems: els}
	}
	return t
}
