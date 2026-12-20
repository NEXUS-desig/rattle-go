package tt

import (
	"fmt"
	"strings"
)

// TypeError is a user-facing elaboration error.
type TypeError struct {
	Pos     Pos
	Kind    string
	Message string
	Decl    string
}

func (e *TypeError) Error() string {
	loc := ""
	if e.Pos.Line > 0 {
		loc = fmt.Sprintf("%d:%d: ", e.Pos.Line, e.Pos.Col)
	}
	msg := e.Message
	if e.Decl != "" {
		msg += " (in " + e.Decl + ")"
	}
	return loc + e.Kind + ": " + msg
}

func typeError(pos Pos, kind, format string, args ...any) error {
	return &TypeError{Pos: pos, Kind: kind, Message: fmt.Sprintf(format, args...)}
}

// ContextEntry is one binder in an elaboration context.
type ContextEntry struct {
	Name     string
	Ty       Value
	Implicit bool
	Level    int
	// small marks a binder that came from a constructor pattern field, i.e.
	// a strict subterm of the matched value.
	small bool
}

// Context is a telescope of binders, outermost first.
type Context []*ContextEntry

// Elaborator holds the state of checking one declaration.
type Elaborator struct {
	g    *Globals
	ctx  Context
	env  Env
	decl string
	pos  Pos
	// recArgLevel is the level of the clause argument that recursion is on.
	recArgLevel int
	// recArgValue is the value of that argument.
	recArgValue Value
}

func newElaborator(g *Globals) *Elaborator {
	return &Elaborator{g: g}
}

func (e *Elaborator) push(name string, ty Value, implicit bool) {
	level := len(e.ctx)
	e.ctx = append(e.ctx, &ContextEntry{Name: name, Ty: ty, Implicit: implicit, Level: level})
	hv := &HVar{Level: level, Name: name}
	if p, ok := e.g.force(ty).(*VPath); ok {
		hv.Path = p
	}
	e.env = append(e.env, &VNeutral{Head: hv})
}

func (e *Elaborator) pop() {
	e.ctx = e.ctx[:len(e.ctx)-1]
	e.env = e.env[:len(e.env)-1]
}

func (e *Elaborator) at(pos Pos) { e.pos = pos }

func (e *Elaborator) err(kind, format string, args ...any) error {
	te := typeError(e.pos, kind, format, args...).(*TypeError)
	te.Decl = e.decl
	return te
}

func (e *Elaborator) show(v Value) string {
	return e.g.ShowValueIn(v, len(e.ctx), contextNames(e.ctx))
}

// infer infers the type of a term, returning the elaborated term and its type.
func (e *Elaborator) infer(t Term) (Term, Value, error) {
	switch t := t.(type) {
	case *Var:
		if t.Idx < 0 || t.Idx >= len(e.ctx) {
			return nil, nil, e.err("Scope", "variable index out of scope")
		}
		return t, e.ctx[len(e.ctx)-1-t.Idx].Ty, nil
	case *Const:
		gl, ok := e.g.Lookup(t.Name)
		if !ok {
			return nil, nil, e.err("Scope", "the name %s is not in scope", t.Name)
		}
		ty, err := e.globalType(gl)
		if err != nil {
			return nil, nil, err
		}
		return t, ty, nil
	case *Ident:
		for i := len(e.ctx) - 1; i >= 0; i-- {
			if e.ctx[i].Name == t.Name {
				return &Var{Idx: len(e.ctx) - 1 - i}, e.ctx[i].Ty, nil
			}
		}
		if t.Name == "refl" {
			return nil, nil, e.err("CannotInfer", "refl needs its type: write it where a path type is expected")
		}
		gl, ok := e.g.Lookup(t.Name)
		if !ok {
			return nil, nil, e.err("Scope", "the name %s is not in scope", t.Name)
		}
		ty, err := e.globalType(gl)
		if err != nil {
			return nil, nil, err
		}
		if e.g.Open[gl.Name] {
			return e.insertImplicits(&Opened{Name: gl.Name}, ty)
		}
		return e.insertImplicits(&Const{Name: gl.Name}, ty)
	case *Meta:
		m := e.g.Meta(t.Id)
		if m == nil {
			return nil, nil, fmt.Errorf("internal: unknown meta ?%d", t.Id)
		}
		return t, m.Ty, nil
	case *Univ:
		l, err := EvalLevel(t.Level)
		if err != nil {
			return nil, nil, e.err("Level", "%v", err)
		}
		return t, &VType{Level: l + 1}, nil
	case *Interval:
		return t, &VType{Level: 0}, nil
	case *Pi:
		dom, domUniv, err := e.checkType(t.Dom)
		if err != nil {
			return nil, nil, err
		}
		domV, err := e.g.eval(dom, e.env)
		if err != nil {
			return nil, nil, err
		}
		e.push(t.Name, domV, t.Implicit)
		cod, codUniv, err := e.checkType(t.Cod)
		e.pop()
		if err != nil {
			return nil, nil, err
		}
		return &Pi{Name: t.Name, Implicit: t.Implicit, Dom: dom, Cod: cod}, &VType{Level: maxLevel(domUniv, codUniv)}, nil
	case *Sigma:
		dom, domUniv, err := e.checkType(t.Dom)
		if err != nil {
			return nil, nil, err
		}
		domV, err := e.g.eval(dom, e.env)
		if err != nil {
			return nil, nil, err
		}
		e.push(t.Name, domV, false)
		cod, codUniv, err := e.checkType(t.Cod)
		e.pop()
		if err != nil {
			return nil, nil, err
		}
		return &Sigma{Name: t.Name, Dom: dom, Cod: cod}, &VType{Level: maxLevel(domUniv, codUniv)}, nil
	case *PathT:
		if t.Ty == nil {
			// 'x ≡ y' without a written type: take it from x.
			l, lty, err := e.infer(t.Left)
			if err != nil {
				return nil, nil, err
			}
			r, err := e.check(t.Right, lty)
			if err != nil {
				return nil, nil, err
			}
			tyTerm := e.g.Quote(lty, len(e.ctx))
			return &PathT{Ty: tyTerm, Left: l, Right: r}, &VType{Level: 0}, nil
		}
		ty, _, err := e.checkType(t.Ty)
		if err != nil {
			return nil, nil, err
		}
		tyV, err := e.g.eval(ty, e.env)
		if err != nil {
			return nil, nil, err
		}
		l, err := e.check(t.Left, tyV)
		if err != nil {
			return nil, nil, err
		}
		r, err := e.check(t.Right, tyV)
		if err != nil {
			return nil, nil, err
		}
		return &PathT{Ty: ty, Left: l, Right: r}, &VType{Level: 0}, nil
	case *Lam:
		return nil, nil, e.err("CannotInfer", "a λ needs its type: give it by a typed let or a signature")
	case *Pair:
		return nil, nil, e.err("CannotInfer", "a tuple needs its type: give it by a typed let or a signature")
	case *Tuple:
		return nil, nil, e.err("CannotInfer", "a tuple needs its type: give it by a typed let or a signature")
	case *App:
		fn, fnTy, err := e.infer(t.Fn)
		if err != nil {
			return nil, nil, err
		}
		return e.applyElab(fn, fnTy, t)
	case *Let:
		var valTerm Term
		var valTy Value
		if t.Ann != nil {
			ann, _, err := e.checkType(t.Ann)
			if err != nil {
				return nil, nil, err
			}
			valTerm, err = e.checkIn(t.Val, ann)
			if err != nil {
				return nil, nil, err
			}
			valTy, err = e.g.eval(ann, e.env)
			if err != nil {
				return nil, nil, err
			}
		} else {
			v, vt, err := e.infer(t.Val)
			if err != nil {
				return nil, nil, err
			}
			valTerm, valTy = v, vt
		}
		e.push(t.Name, valTy, false)
		body, bodyTy, err := e.infer(t.Body)
		e.pop()
		if err != nil {
			return nil, nil, err
		}
		return &Let{Name: t.Name, Ann: t.Ann, Val: valTerm, Body: body}, bodyTy, nil
	case *Lit:
		return nil, nil, e.err("CannotInfer", "a numeral needs its type: write it where a type is expected")
	case *Proj:
		pt, ty, err := e.infer(t.T)
		if err != nil {
			return nil, nil, err
		}
		sv, ok := e.g.force(ty).(*VSig)
		if !ok {
			return nil, nil, e.err("ExpectedRecord", "projection .%d of a non-pair type", t.Field)
		}
		if t.Field == 0 {
			return &Proj{T: pt, Field: 0}, sv.Dom, nil
		}
		if t.Field == 1 {
			fst, err := e.g.eval(&Proj{T: pt, Field: 0}, e.env)
			if err != nil {
				return nil, nil, err
			}
			return &Proj{T: pt, Field: 1}, sv.Cod(fst), nil
		}
		return nil, nil, e.err("TypeMismatch", "a pair has fields .0 and .1 only")
	case *ListLit:
		return nil, nil, e.err("CannotInfer", "a list literal needs its type: write it where a list type is expected")
	case *Hole:
		return nil, nil, e.err("CannotInfer", "a hole needs its type: give it by a typed let or a signature")
	case *Placeholder:
		return nil, nil, e.err("CannotInfer", "_ needs its type: give it by a typed let or a signature")
	}
	return nil, nil, fmt.Errorf("internal: cannot infer %T", t)
}

func maxLevel(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// insertImplicits applies fresh metavariables for the leading implicit
// binders of a definition's type, so that a bare reference such as a
// nullary constructor (nil) has a complete type.
func (e *Elaborator) insertImplicits(fn Term, ty Value) (Term, Value, error) {
	for {
		pi, ok := e.g.force(ty).(*VPi)
		if !ok || !pi.Implicit {
			return fn, ty, nil
		}
		m := e.g.NewMeta(pi.Dom, append(Env{}, e.env...))
		mv := &VNeutral{Head: &HMeta{Id: m.Id}}
		fn = &App{Fn: fn, Arg: &Meta{Id: m.Id}, Implicit: true, ArgName: pi.Name}
		ty = pi.Cod(mv)
	}
}

// checkType checks that a term is a type and returns it with its universe.
func (e *Elaborator) checkType(t Term) (Term, int, error) {
	v, ty, err := e.infer(t)
	if err != nil {
		return nil, 0, err
	}
	tyV := e.g.force(ty)
	vt, ok := tyV.(*VType)
	if !ok {
		return nil, 0, e.err("TypeMismatch", "expected a type, but this has type %s", e.show(tyV))
	}
	return v, vt.Level, nil
}

// checkIn checks a term against an expected type written as a term.
func (e *Elaborator) checkIn(t Term, want Term) (Term, error) {
	wv, err := e.g.eval(want, e.env)
	if err != nil {
		return nil, err
	}
	return e.check(t, wv)
}

// check checks a term against an expected type value.
func (e *Elaborator) check(t Term, want Value) (Term, error) {
	want = e.g.force(want)
	switch t := t.(type) {
	case *Lam:
		return e.checkLam(t, want)
	case *Pair:
		return e.checkPair(t, want)
	case *Tuple:
		return e.checkTuple(t, want)
	case *ListLit:
		return e.checkListLit(t, want)
	case *Lit:
		return e.checkLit(t, want)
	case *Ident:
		if t.Name == "refl" {
			return e.checkRefl(want)
		}
	case *Placeholder:
		m := e.g.NewMeta(want, append(Env{}, e.env...))
		return &Meta{Id: m.Id}, nil
	case *Hole:
		e.g.Holes = append(e.g.Holes, &HoleEntry{
			Name: t.Name,
			Ty:   want,
			Env:  append(Env{}, e.env...),
			Pos:  t.Pos,
			Ctx:  append(Context{}, e.ctx...),
			Decl: e.decl,
		})
		return t, nil
	}
	v, ty, err := e.infer(t)
	if err != nil {
		return nil, err
	}
	ok, err := e.g.Unify(ty, want)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, e.err("TypeMismatch", "expected type %s, but this has type %s", e.show(want), e.show(ty))
	}
	return v, nil
}

// checkLit checks a numeral against a natural-number type.
func (e *Elaborator) checkLit(t *Lit, want Value) (Term, error) {
	nv, ok := e.g.force(want).(*VData)
	if ok && nv.Name == "ℕ" {
		return &Lit{N: t.N}, nil
	}
	// Allow a meta to become ℕ.
	if m, ok := e.g.force(want).(*VNeutral); ok {
		if h, ok := m.Head.(*HMeta); ok {
			nat := e.g.natValue()
			if ok, _ := e.g.Unify(&VNeutral{Head: h}, nat); ok {
				return &Lit{N: t.N}, nil
			}
		}
	}
	return nil, e.err("TypeMismatch", "a numeral where %s is expected; numerals are natural numbers", e.show(want))
}

// checkRefl checks refl against a path type.
func (e *Elaborator) checkRefl(want Value) (Term, error) {
	p, ok := e.g.force(want).(*VPath)
	if !ok {
		return nil, e.err("TypeMismatch", "refl where %s is expected; refl proves a path", e.show(want))
	}
	ok, err := e.g.Unify(p.Left, p.Right)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, e.err("BoundaryMismatch", "refl does not fit: %s is not %s", e.show(p.Left), e.show(p.Right))
	}
	return &Const{Name: "refl"}, nil
}

// checkLam checks a lambda against a function type or a path type. A λ
// checked against a path is a dimension abstraction: its body is checked at
// a fresh interval variable and must compute to the stated ends at 0 and 1.
func (e *Elaborator) checkLam(t *Lam, want Value) (Term, error) {
	want = e.g.force(want)
	if p, ok := want.(*VPath); ok {
		e.push(t.Name, &VInterval{}, false)
		body, err := e.check(t.Body, p.Ty)
		if err != nil {
			e.pop()
			return nil, err
		}
		// Boundary check: body[0/i] ≡ Left and body[1/i] ≡ Right.
		base := append(Env{}, e.env[:len(e.env)-1]...)
		env0 := append(base, &VDim{End: 0})
		env1 := append(append(Env{}, base...), &VDim{End: 1})
		e.pop()
		b0, err := e.g.eval(body, env0)
		if err != nil {
			return nil, err
		}
		if ok, err := e.g.Unify(b0, p.Left); err != nil || !ok {
			return nil, e.err("BoundaryMismatch", "the λ computes to %s at 0, but the path starts at %s", e.show(b0), e.show(p.Left))
		}
		b1, err := e.g.eval(body, env1)
		if err != nil {
			return nil, err
		}
		if ok, err := e.g.Unify(b1, p.Right); err != nil || !ok {
			return nil, e.err("BoundaryMismatch", "the λ computes to %s at 1, but the path ends at %s", e.show(b1), e.show(p.Right))
		}
		return &Lam{Name: t.Name, Body: body}, nil
	}
	pi, ok := want.(*VPi)
	if !ok {
		return nil, e.err("ExpectedFunctionType", "a λ where %s is expected", e.show(want))
	}
	e.push(t.Name, pi.Dom, pi.Implicit)
	body, err := e.check(t.Body, pi.Cod(e.env[len(e.env)-1]))
	e.pop()
	if err != nil {
		return nil, err
	}
	return &Lam{Name: t.Name, Body: body}, nil
}

// checkPair checks a pair against a Sigma type.
func (e *Elaborator) checkPair(t *Pair, want Value) (Term, error) {
	sig, ok := e.g.force(want).(*VSig)
	if !ok {
		return nil, e.err("ExpectedRecord", "a tuple where %s is expected", e.show(want))
	}
	fst, err := e.check(t.Fst, sig.Dom)
	if err != nil {
		return nil, err
	}
	fstV, err := e.g.eval(fst, e.env)
	if err != nil {
		return nil, err
	}
	snd, err := e.check(t.Snd, sig.Cod(fstV))
	if err != nil {
		return nil, err
	}
	return &Pair{Fst: fst, Snd: snd}, nil
}

func (e *Elaborator) checkTuple(t *Tuple, want Value) (Term, error) {
	if len(t.Elems) != 2 {
		return nil, e.err("Unsupported", "only binary tuples are supported")
	}
	return e.checkPair(&Pair{Fst: t.Elems[0], Snd: t.Elems[1]}, want)
}

// checkListLit elaborates [a, b, c] against a data type with a nullary and a
// binary constructor, in the manner of AnTT's [] and ◌∷◌ notation.
func (e *Elaborator) checkListLit(t *ListLit, want Value) (Term, error) {
	dv, ok := e.g.force(want).(*VData)
	if !ok {
		return nil, e.err("TypeMismatch", "a list literal where %s is expected", e.show(want))
	}
	dgl, ok := e.g.Lookup(dv.Name)
	if !ok || dgl.Data == nil {
		return nil, e.err("TypeMismatch", "a list literal where %s is expected", e.show(want))
	}
	var nilC, consC *Ctor
	for _, c := range dgl.Data.Ctors {
		n := 0
		for _, b := range ctorFields(c) {
			if !b.Implicit {
				n++
			}
		}
		if n == 0 {
			nilC = c
		} else if n == 2 {
			consC = c
		}
	}
	if nilC == nil || consC == nil {
		return nil, e.err("Unsupported", "list literals need a type with a nullary and a binary constructor; %s has none", dv.Name)
	}
	// The empty list.
	var cur Term
	{
		gl, _ := e.g.Lookup(nilC.Name)
		ty, err := e.globalType(gl)
		if err != nil {
			return nil, err
		}
		cur, _, err = e.insertImplicits(&Const{Name: gl.Name}, ty)
		if err != nil {
			return nil, err
		}
	}
	for i := len(t.Elems) - 1; i >= 0; i-- {
		gl, _ := e.g.Lookup(consC.Name)
		ty, err := e.globalType(gl)
		if err != nil {
			return nil, err
		}
		fn, fnTy, err := e.insertImplicits(&Const{Name: gl.Name}, ty)
		if err != nil {
			return nil, err
		}
		t1, ty1, err := e.applyElab(fn, fnTy, &App{Fn: fn, Arg: t.Elems[i]})
		if err != nil {
			return nil, err
		}
		cur, _, err = e.applyElab(t1, ty1, &App{Fn: t1, Arg: cur})
		if err != nil {
			return nil, err
		}
	}
	_ = dv
	return cur, nil
}

// supplyImplicit fills a named (or first) implicit metavariable that a bare
// reference inserted, for an application written {x = e} or {e}.
func (e *Elaborator) supplyImplicit(fn Term, app *App) (Term, bool, error) {
	// Split the application spine, innermost first.
	var chain []*App
	head := fn
	for {
		ap, ok := head.(*App)
		if !ok {
			break
		}
		chain = append(chain, ap)
		head = ap.Fn
	}
	// Search from the outermost binder inwards for an unsolved implicit meta.
	for i := len(chain) - 1; i >= 0; i-- {
		ap := chain[i]
		if !ap.Implicit {
			continue
		}
		m, ok := ap.Arg.(*Meta)
		if !ok {
			continue
		}
		if app.ArgName != "" && ap.ArgName != app.ArgName {
			continue
		}
		me := e.g.Meta(m.Id)
		if me == nil || me.Solved != nil {
			continue
		}
		argT, err := e.check(app.Arg, me.Ty)
		if err != nil {
			return nil, false, err
		}
		argV, err := e.g.eval(argT, e.env)
		if err != nil {
			return nil, false, err
		}
		if ok, err := e.g.solveMeta(m.Id, argV); err != nil || !ok {
			if err != nil {
				return nil, false, err
			}
			return nil, false, e.err("TypeMismatch", "the implicit argument %s does not fit", ap.ArgName)
		}
		chain[i] = &App{Fn: ap.Fn, Arg: argT, Implicit: true, ArgName: ap.ArgName}
		var out Term = head
		for j := len(chain) - 1; j >= 0; j-- {
			c := chain[j]
			out = &App{Fn: out, Arg: c.Arg, Implicit: c.Implicit, ArgName: c.ArgName}
		}
		return out, true, nil
	}
	return fn, false, nil
}

// applyElab elaborates an application whose function is elaborated.
func (e *Elaborator) applyElab(fn Term, fnTy Value, app *App) (Term, Value, error) {
	// Applying a path to an interval point: p i : A for p : x ≡ y in A.
	if p, ok := e.g.force(fnTy).(*VPath); ok && !app.Implicit {
		arg, err := e.check(app.Arg, &VInterval{})
		if err != nil {
			return nil, nil, err
		}
		return &App{Fn: fn, Arg: arg}, p.Ty, nil
	}
	if app.Implicit {
		if nf, ok, err := e.supplyImplicit(fn, app); err != nil {
			return nil, nil, err
		} else if ok {
			return nf, fnTy, nil
		}
	}
	for {
		pi, ok := e.g.force(fnTy).(*VPi)
		if !ok {
			return nil, nil, e.err("TypeMismatch", "cannot apply a term of type %s", e.show(fnTy))
		}
		if !pi.Implicit {
			// An explicit argument.
			arg, err := e.check(app.Arg, pi.Dom)
			if err != nil {
				return nil, nil, err
			}
			argV, err := e.g.eval(arg, e.env)
			if err != nil {
				return nil, nil, err
			}
			return &App{Fn: fn, Arg: arg, Implicit: app.Implicit, ArgName: app.ArgName}, pi.Cod(argV), nil
		}
		// An implicit binder. If the application is an explicit argument,
		// insert a metavariable; if it names this binder, use its argument.
		if app.Implicit && (app.ArgName == "" || app.ArgName == pi.Name) {
			arg, err := e.check(app.Arg, pi.Dom)
			if err != nil {
				return nil, nil, err
			}
			argV, err := e.g.eval(arg, e.env)
			if err != nil {
				return nil, nil, err
			}
			return &App{Fn: fn, Arg: arg, Implicit: true, ArgName: pi.Name}, pi.Cod(argV), nil
		}
		m := e.g.NewMeta(pi.Dom, append(Env{}, e.env...))
		mv := &VNeutral{Head: &HMeta{Id: m.Id}}
		fn = &App{Fn: fn, Arg: &Meta{Id: m.Id}, Implicit: true, ArgName: pi.Name}
		fnTy = pi.Cod(mv)
	}
}

// globalType computes and caches the type value of a global.
func (e *Elaborator) globalType(gl *Global) (Value, error) {
	if gl.Ty != nil {
		return gl.Ty, nil
	}
	if gl.Kind == GData {
		// A data type's type is its parameter telescope ending in its
		// result universe: List : (A : Type 0) → Type 0.
		v, err := e.g.typeValueOf(gl.Data.Params, gl.Data.Result)
		if err != nil {
			return nil, err
		}
		gl.Ty = v
		return v, nil
	}
	var v Value
	var err error
	if gl.Kind == GCtor {
		// The result is T applied to the data parameters: the first
		// len(params) entries of the telescope.
		nParams := len(gl.Ctor.Data.Params)
		v, err = e.g.typeValueWithResultValue(gl.Bind, func(env Env) Value {
			d := &VData{Name: gl.Ctor.Data.Name}
			d.Args = append(d.Args, env[:nParams]...)
			return d
		})
	} else {
		v, err = e.g.typeValueOf(gl.Bind, gl.Result)
	}
	if err != nil {
		return nil, err
	}
	gl.Ty = v
	return v, nil
}

// shiftTerm shifts de Bruijn indices >= cutoff in t by d.
func shiftTerm(t Term, d, cutoff int) Term {
	switch t := t.(type) {
	case *Var:
		if t.Idx >= cutoff {
			return &Var{Idx: t.Idx + d}
		}
		return t
	case *Univ, *Interval, *Lit, *DimLit, *Meta, *Const, *Opened, *Hole, *Placeholder:
		return t
	case *Pi:
		return &Pi{Name: t.Name, Implicit: t.Implicit, Dom: shiftTerm(t.Dom, d, cutoff), Cod: shiftTerm(t.Cod, d, cutoff+1)}
	case *Sigma:
		return &Sigma{Name: t.Name, Dom: shiftTerm(t.Dom, d, cutoff), Cod: shiftTerm(t.Cod, d, cutoff+1)}
	case *Lam:
		return &Lam{Name: t.Name, Body: shiftTerm(t.Body, d, cutoff+1)}
	case *App:
		return &App{Fn: shiftTerm(t.Fn, d, cutoff), Arg: shiftTerm(t.Arg, d, cutoff), Implicit: t.Implicit, ArgName: t.ArgName}
	case *PathT:
		return &PathT{Ty: shiftTerm(t.Ty, d, cutoff), Left: shiftTerm(t.Left, d, cutoff), Right: shiftTerm(t.Right, d, cutoff)}
	case *Pair:
		return &Pair{Fst: shiftTerm(t.Fst, d, cutoff), Snd: shiftTerm(t.Snd, d, cutoff)}
	case *Proj:
		return &Proj{T: shiftTerm(t.T, d, cutoff), Field: t.Field}
	case *Let:
		var ann Term
		if t.Ann != nil {
			ann = shiftTerm(t.Ann, d, cutoff)
		}
		return &Let{Name: t.Name, Ann: ann, Val: shiftTerm(t.Val, d, cutoff), Body: shiftTerm(t.Body, d, cutoff+1)}
	case *ListLit:
		var els []Term
		for _, el := range t.Elems {
			els = append(els, shiftTerm(el, d, cutoff))
		}
		return &ListLit{Elems: els}
	case *Tuple:
		var els []Term
		for _, el := range t.Elems {
			els = append(els, shiftTerm(el, d, cutoff))
		}
		return &Tuple{Elems: els}
	}
	return t
}

var _ = strings.Join
