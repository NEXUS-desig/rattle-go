package tt

import (
	"fmt"
)

// ProcessDecl elaborates and registers one declaration.
func (g *Globals) ProcessDecl(d Decl) error {
	g.Open = map[string]bool{}
	defer func() { g.Open = map[string]bool{} }()
	firstMeta := g.NextMeta
	var err error
	switch d := d.(type) {
	case *UseDecl:
		return nil
	case *AxiomDecl:
		err = g.addAxiom(d)
	case *DataDecl:
		err = g.addData(d)
	case *AbbrevDecl:
		err = g.addFunction(d.Fun, true)
	case *FunDecl:
		err = g.addFunction(d, false)
	default:
		return fmt.Errorf("internal: unknown declaration %T", d)
	}
	if err != nil {
		return err
	}
	return g.checkUnsolved(firstMeta)
}

// checkUnsolved reports the first metavariable created since firstMeta that
// no constraint determined.
func (g *Globals) checkUnsolved(firstMeta int) error {
	for id := firstMeta; id < g.NextMeta; id++ {
		m := g.Metas[id]
		if m != nil && m.Solved == nil {
			return &TypeError{Kind: "unsolved", Message: fmt.Sprintf("?%d was not determined; write the term or argument it stands for", id)}
		}
	}
	return nil
}

// termHasHole reports whether a term contains a user hole.
func termHasHole(t Term) bool {
	switch t := t.(type) {
	case *Hole:
		return true
	case *App:
		return termHasHole(t.Fn) || termHasHole(t.Arg)
	case *Lam:
		return termHasHole(t.Body)
	case *Pi:
		return termHasHole(t.Dom) || termHasHole(t.Cod)
	case *Sigma:
		return termHasHole(t.Dom) || termHasHole(t.Cod)
	case *Pair:
		return termHasHole(t.Fst) || termHasHole(t.Snd)
	case *Proj:
		return termHasHole(t.T)
	case *PathT:
		return termHasHole(t.Ty) || termHasHole(t.Left) || termHasHole(t.Right)
	case *Let:
		return termHasHole(t.Val) || termHasHole(t.Body) || (t.Ann != nil && termHasHole(t.Ann))
	case *Elim:
		if t.Scrutinee != nil && termHasHole(t.Scrutinee) {
			return true
		}
		for _, c := range t.Cases {
			if termHasHole(c.Body) {
				return true
			}
		}
	}
	return false
}

func (g *Globals) addAxiom(d *AxiomDecl) error {
	elab := newElaborator(g)
	elab.decl = d.Name
	elab.at(d.Pos)
	_, _, err := elab.checkType(d.Ty)
	if err != nil {
		return err
	}
	return g.Define(&Global{Name: d.Name, Kind: GAxiom, Axiom: true, Result: d.Ty, Pos: d.Pos})
}

func (g *Globals) addData(d *DataDecl) error {
	elab := newElaborator(g)
	elab.decl = d.Name
	elab.at(d.Pos)
	var bind []Binder
	for _, p := range d.Params {
		dom, _, err := elab.checkType(p.Ty)
		if err != nil {
			return err
		}
		domV, err := g.eval(dom, elab.env)
		if err != nil {
			return err
		}
		bind = append(bind, Binder{Name: p.Name, Implicit: p.Implicit, Ty: dom})
		elab.push(p.Name, domV, p.Implicit)
	}
	_, univ, err := elab.checkType(d.Result)
	if err != nil {
		return err
	}
	data := &Data{Name: d.Name, Params: bind, Result: d.Result, Univ: univ}
	gl := &Global{Name: d.Name, Kind: GData, Data: data, Result: d.Result, Pos: d.Pos}
	if err := g.Define(gl); err != nil {
		return err
	}
	for idx, c := range d.Ctors {
		cel := newElaborator(g)
		cel.decl = d.Name + "." + c.Name
		cel.at(c.Pos)
		for _, p := range bind {
			pv, err := g.eval(p.Ty, cel.env)
			if err != nil {
				return err
			}
			cel.push(p.Name, pv, p.Implicit)
		}
		var cb []Binder
		for _, cbinder := range c.Bind {
			dom, _, err := cel.checkType(cbinder.Ty)
			if err != nil {
				return err
			}
			domV, err := g.eval(dom, cel.env)
			if err != nil {
				return err
			}
			cb = append(cb, Binder{Name: cbinder.Name, Implicit: cbinder.Implicit, Ty: dom})
			cel.push(cbinder.Name, domV, cbinder.Implicit)
		}
		var fullBind []Binder
		for _, p := range bind {
			fullBind = append(fullBind, Binder{Name: p.Name, Implicit: true, Ty: p.Ty})
		}
		fullBind = append(fullBind, cb...)
		cg := &Global{Name: c.Name, Kind: GCtor, Bind: fullBind, Pos: c.Pos}
		ct := &Ctor{Name: c.Name, Data: data, Index: idx, Bind: fullBind}
		cg.Ctor = ct
		if err := g.Define(cg); err != nil {
			return err
		}
		data.Ctors = append(data.Ctors, ct)
	}
	return nil
}

// addFunction elaborates a signature and its clauses.
func (g *Globals) addFunction(fd *FunDecl, abbrev bool) error {
	elab := newElaborator(g)
	elab.decl = fd.Name
	elab.at(fd.Pos)
	bind, result, err := elabSignature(elab, fd.Sig)
	if err != nil {
		return err
	}
	gl := &Global{Name: fd.Name, Kind: GFun, Bind: bind, Result: result, Pos: fd.Pos}
	if abbrev {
		gl.Kind = GAbbrev
	}
	for _, name := range fd.Unfold {
		g.Open[name] = true
	}
	g.byName[fd.Name] = gl
	g.order = append(g.order, gl)
	ok := false
	defer func() {
		if !ok {
			delete(g.byName, fd.Name)
			g.order = g.order[:len(g.order)-1]
		}
	}()
	for _, cl := range fd.Clauses {
		ec, err := g.checkClause(gl, cl)
		if err != nil {
			return err
		}
		if termHasHole(ec.Body) {
			gl.HasHoles = true
		}
		gl.Clauses = append(gl.Clauses, ec)
	}
	ok = true
	return nil
}

func elabSignature(elab *Elaborator, sig Term) ([]Binder, Term, error) {
	var bind []Binder
	t := sig
	for {
		pi, ok := t.(*Pi)
		if !ok {
			break
		}
		dom, _, err := elab.checkType(pi.Dom)
		if err != nil {
			return nil, nil, err
		}
		domV, err := elab.g.eval(dom, elab.env)
		if err != nil {
			return nil, nil, err
		}
		bind = append(bind, Binder{Name: pi.Name, Implicit: pi.Implicit, Ty: dom})
		elab.push(pi.Name, domV, pi.Implicit)
		t = pi.Cod
	}
	result, _, err := elab.checkType(t)
	if err != nil {
		return nil, nil, err
	}
	return bind, result, nil
}

// checkClause elaborates one clause against the global's telescope. The
// clause's pattern variables replace the signature's explicit binders, as
// in AnTT: later binder types are evaluated against the pattern variables.
func (g *Globals) checkClause(gl *Global, cl Clause) (Clause, error) {
	elab := newElaborator(g)
	elab.decl = gl.Name
	elab.at(cl.Pos)
	pi := 0
	for _, b := range gl.Bind {
		ty, err := g.eval(b.Ty, elab.env)
		if err != nil {
			return Clause{}, err
		}
		if b.Implicit {
			elab.push(b.Name, ty, true)
			continue
		}
		if pi >= len(cl.Patterns) {
			return Clause{}, &TypeError{Pos: cl.Pos, Kind: "MissingCases", Message: "a clause has fewer patterns than the signature's arguments", Decl: gl.Name}
		}
		// An explicit binder is replaced by its pattern's variables; the
		// evaluator's matchClause builds the environment the same way.
		pat, _, err := g.elabPattern(elab, cl.Patterns[pi], ty, false)
		if err != nil {
			return Clause{}, err
		}
		cl.Patterns[pi] = pat
		pi++
	}
	if pi != len(cl.Patterns) {
		return Clause{}, &TypeError{Pos: cl.Pos, Kind: "OverlappingClauses", Message: "a clause has more patterns than the signature's arguments", Decl: gl.Name}
	}
	want, err := g.eval(gl.Result, elab.env)
	if err != nil {
		return Clause{}, err
	}
	body, err := elab.check(cl.Body, want)
	if err != nil {
		return Clause{}, err
	}
	// Replace solved metavariables (implicit arguments) by their solutions
	// so the stored body is a self-contained term.
	body = g.zonk(body, len(elab.ctx))
	if err := checkStructural(body, gl.Name, elab.ctx); err != nil {
		te := err.(*TypeError)
		te.Decl = gl.Name
		te.Pos = cl.Pos
		return Clause{}, te
	}
	return Clause{Patterns: cl.Patterns, Body: body, Pos: cl.Pos}, nil
}

// elabPattern resolves a source pattern against an expected type and pushes
// the variables it binds. Values are returned in binding order.
func (g *Globals) elabPattern(elab *Elaborator, p Pattern, ty Value, small bool) (Pattern, []Value, error) {
	switch p := p.(type) {
	case *PWild:
		return &PWild{}, nil, nil
	case *PName:
		if data, ok := g.force(ty).(*VData); ok {
			if ctor, ok := g.ctorOf(data.Name, p.Name); ok {
				return g.elabCtorPattern(elab, ctor, data, p.Args)
			}
		}
		if len(p.Args) > 0 {
			return nil, nil, &TypeError{Pos: elab.pos, Kind: "Scope", Message: fmt.Sprintf("the pattern %s is not a constructor of %s", p.Name, showTypeName(ty)), Decl: elab.decl}
		}
		if p.Name == "_" {
			return &PWild{}, nil, nil
		}
		elab.push(p.Name, ty, false)
		elab.ctx[len(elab.ctx)-1].small = small
		return &PVar{Name: p.Name}, []Value{elab.env[len(elab.env)-1]}, nil
	}
	return nil, nil, fmt.Errorf("internal: unknown pattern %T", p)
}

func showTypeName(v Value) string {
	if d, ok := v.(*VData); ok {
		return d.Name
	}
	return "the expected type"
}

func (g *Globals) ctorOf(data, name string) (*Ctor, bool) {
	gl, ok := g.Lookup(name)
	if !ok || gl.Kind != GCtor || gl.Ctor.Data.Name != data {
		return nil, false
	}
	return gl.Ctor, true
}

// elabCtorPattern checks a constructor pattern against a data type value.
func (g *Globals) elabCtorPattern(elab *Elaborator, ctor *Ctor, data *VData, args []Pattern) (Pattern, []Value, error) {
	env := append(Env{}, data.Args...)
	var out []Pattern
	var vals []Value
	ai := 0
	for _, b := range ctorFields(ctor) {
		ft, err := g.eval(b.Ty, env)
		if err != nil {
			return nil, nil, err
		}
		if b.Implicit {
			env = append(env, g.freshVar(b.Name))
			continue
		}
		if ai >= len(args) {
			return nil, nil, &TypeError{Pos: elab.pos, Kind: "MissingCases", Message: fmt.Sprintf("the constructor %s takes more fields than the pattern supplies", ctor.Name), Decl: elab.decl}
		}
		sub, subVals, err := g.elabPattern(elab, args[ai], ft, true)
		if err != nil {
			return nil, nil, err
		}
		ai++
		out = append(out, sub)
		vals = append(vals, subVals...)
		env = append(env, subVals...)
	}
	if ai != len(args) {
		return nil, nil, &TypeError{Pos: elab.pos, Kind: "OverlappingClauses", Message: fmt.Sprintf("the constructor %s takes %d fields, but the pattern has %d", ctor.Name, ai, len(args)), Decl: elab.decl}
	}
	return &PCon{Name: ctor.Name, Args: out}, vals, nil
}

// ctorFields returns a constructor's own binders (those after the data
// parameters).
func ctorFields(ctor *Ctor) []Binder {
	n := len(ctor.Bind) - len(ctor.Data.Params)
	if n < 0 {
		return nil
	}
	return ctor.Bind[len(ctor.Data.Params):]
}

// checkStructural verifies that every recursive call of fn descends into a
// strict subterm of one of the clause's patterns.
func checkStructural(t Term, fn string, ctx Context) error {
	var walk func(t Term, locals int) error
	walk = func(t Term, locals int) error {
		switch t := t.(type) {
		case *App:
			// A call is checked once, at its outermost application node
			// (the one that carries an explicit argument); the inner
			// implicit-only nodes of the same spine are skipped.
			if isCallOf(t, fn) {
				if arg := firstExplicitArg(t); arg != nil {
					if !isSmallVar(arg, locals, ctx) {
						return &TypeError{Kind: "NotStructural", Message: fmt.Sprintf("the recursive call of %s is not on a part of the clause's pattern", fn)}
					}
				}
			}
			if err := walk(t.Fn, locals); err != nil {
				return err
			}
			return walk(t.Arg, locals)
		case *Lam:
			return walk(t.Body, locals+1)
		case *Let:
			if t.Ann != nil {
				if err := walk(t.Ann, locals); err != nil {
					return err
				}
			}
			if err := walk(t.Val, locals); err != nil {
				return err
			}
			return walk(t.Body, locals+1)
		case *Pair:
			if err := walk(t.Fst, locals); err != nil {
				return err
			}
			return walk(t.Snd, locals)
		case *Proj:
			return walk(t.T, locals)
		case *PathT:
			if err := walk(t.Ty, locals); err != nil {
				return err
			}
			if err := walk(t.Left, locals); err != nil {
				return err
			}
			return walk(t.Right, locals)
		case *Pi:
			if err := walk(t.Dom, locals); err != nil {
				return err
			}
			return walk(t.Cod, locals+1)
		case *Sigma:
			if err := walk(t.Dom, locals); err != nil {
				return err
			}
			return walk(t.Cod, locals+1)
		}
		return nil
	}
	return walk(t, 0)
}

func isCallOf(t *App, fn string) bool {
	head := t
	for {
		a, ok := head.Fn.(*App)
		if !ok {
			break
		}
		head = a
	}
	c, ok := head.Fn.(*Const)
	return ok && c.Name == fn
}

// firstExplicitArg returns the first explicit argument of an application
// spine, in application order.
func firstExplicitArg(t *App) Term {
	var spine []*App
	cur := t
	for {
		spine = append([]*App{cur}, spine...)
		a, ok := cur.Fn.(*App)
		if !ok {
			break
		}
		cur = a
	}
	for _, ap := range spine {
		if !ap.Implicit {
			return ap.Arg
		}
	}
	return nil
}

// isSmallVar reports whether t names a variable that came from a constructor
// pattern, i.e. a strict subterm of the clause's matched value. t's de Bruijn
// index is relative to its own scope (locals enclosing λs at this point), and
// the rest maps into the elaboration context.
func isSmallVar(t Term, locals int, ctx Context) bool {
	v, ok := t.(*Var)
	if !ok {
		return false
	}
	level := len(ctx) - 1 - (v.Idx - locals)
	if level < 0 || level >= len(ctx) {
		return false
	}
	return ctx[level].small
}
