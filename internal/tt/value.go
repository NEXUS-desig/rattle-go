package tt

import (
	"fmt"
)

// Value is a semantic value in the normalizing evaluator. Functions and
// dependent types are closures over the evaluation environment.
type Value interface{ isValue() }

type (
	// VType is a universe Type l.
	VType struct{ Level int }
	// VInterval is the interval type 𝕀.
	VInterval struct{}
	// VDim is an interval endpoint, 0 or 1.
	VDim struct{ End int }
	// VLam is a function value.
	VLam struct {
		Name     string
		Implicit bool
		Body     func(Value) Value
	}
	// VPi is a dependent function type value.
	VPi struct {
		Name     string
		Implicit bool
		Dom      Value
		Cod      func(Value) Value
	}
	// VSig is a dependent pair type value.
	VSig struct {
		Name string
		Dom  Value
		Cod  func(Value) Value
	}
	// VPair is a pair value.
	VPair struct{ Fst, Snd Value }
	// VPath is a path type value: a path in Ty from Left to Right.
	VPath struct{ Ty, Left, Right Value }
	// VData is an applied data type.
	VData struct {
		Name string
		Args []Value
	}
	// VLit is a natural-number literal.
	VLit struct{ N int }
	// VNeutral is a variable, meta, constructor or stuck elimination
	// applied to a spine of arguments.
	VNeutral struct {
		Head  NeutralHead
		Spine []VArg
	}
	// VArg is one spine entry.
	VArg struct {
		Name     string
		Implicit bool
		V        Value
	}
)

func (*VType) isValue()     {}
func (*VInterval) isValue() {}
func (*VDim) isValue()      {}
func (*VLam) isValue()      {}
func (*VPi) isValue()       {}
func (*VSig) isValue()      {}
func (*VPair) isValue()     {}
func (*VPath) isValue()     {}
func (*VData) isValue()     {}
func (*VLit) isValue()      {}
func (*VNeutral) isValue()  {}

// NeutralHead is the head of a neutral value.
type NeutralHead interface{ isHead() }

type (
	// HVar is a local variable. Level is its de Bruijn level. Path is set
	// when the variable's type is a path, so that p 0 and p 1 reduce to its
	// endpoints.
	HVar struct {
		Level int
		Name  string
		Path  *VPath
	}
	// HGlobal is a reference to a global definition. Open is true when the
	// reference came from an 'unfolding' line in the declaration that used it.
	HGlobal struct {
		G    *Global
		Open bool
	}
	// HMeta is an unsolved metavariable.
	HMeta struct{ Id int }
	// HCtor is a constructor value; its fields are in the spine.
	HCtor struct{ C *Ctor }
	// HElim is a stuck elim expression.
	HElim struct {
		Scrut Value
		Cases []ElimCase
		Env   Env
	}
	// HProj is a stuck projection.
	HProj struct {
		T     Value
		Field int
	}
)

func (*HVar) isHead()    {}
func (*HGlobal) isHead() {}
func (*HMeta) isHead()   {}
func (*HCtor) isHead()   {}
func (*HElim) isHead()   {}
func (*HProj) isHead()   {}

// Ctor describes a constructor. Bind holds its binders in order.
type Ctor struct {
	Name  string
	Data  *Data
	Index int
	Bind  []Binder
}

// NumFields returns the number of binders, implicit ones included.
func (c *Ctor) NumFields() int { return len(c.Bind) }

// Data describes an inductive family.
type Data struct {
	Name    string
	Params  []Binder
	Indices []Binder
	Result  Term
	Univ    int
	Ctors   []*Ctor
}

// GlobalKind classifies a global definition.
type GlobalKind int

const (
	GData GlobalKind = iota
	GCtor
	GFun
	GAbbrev
	GAxiom
)

// Global is a top-level definition.
type Global struct {
	Name     string
	Kind     GlobalKind
	Bind     []Binder // the telescope of the signature
	Result   Term     // result after the telescope
	Clauses  []Clause
	Axiom    bool
	HasHoles bool
	Native   func(g *Globals, args []Value) Value
	Data     *Data
	Ctor     *Ctor
	Pos      Pos
	// Ty caches the full type value once computed.
	Ty Value
}

// Env is an evaluation environment. The last element is de Bruijn index 0.
type Env []Value

// Lookup returns the value of de Bruijn index i.
func (e Env) Lookup(i int) (Value, error) {
	j := len(e) - 1 - i
	if j < 0 || j >= len(e) {
		return nil, fmt.Errorf("internal: de Bruijn index %d out of range (env %d)", i, len(e))
	}
	return e[j], nil
}

// eval evaluates a term under an environment.
func (g *Globals) eval(t Term, env Env) (Value, error) {
	switch t := t.(type) {
	case *Var:
		return env.Lookup(t.Idx)
	case *Univ:
		l, err := EvalLevel(t.Level)
		if err != nil {
			return nil, err
		}
		return &VType{Level: l}, nil
	case *Interval:
		return &VInterval{}, nil
	case *Pi:
		dom, err := g.eval(t.Dom, env)
		if err != nil {
			return nil, err
		}
		return &VPi{Name: t.Name, Implicit: t.Implicit, Dom: dom, Cod: func(v Value) Value {
			r, _ := g.eval(t.Cod, append(env, v))
			return r
		}}, nil
	case *Sigma:
		dom, err := g.eval(t.Dom, env)
		if err != nil {
			return nil, err
		}
		return &VSig{Name: t.Name, Dom: dom, Cod: func(v Value) Value {
			r, _ := g.eval(t.Cod, append(env, v))
			return r
		}}, nil
	case *Lam:
		return &VLam{Name: t.Name, Body: func(v Value) Value {
			r, _ := g.eval(t.Body, append(env, v))
			return r
		}}, nil
	case *PathT:
		ty, err := g.eval(t.Ty, env)
		if err != nil {
			return nil, err
		}
		l, err := g.eval(t.Left, env)
		if err != nil {
			return nil, err
		}
		r, err := g.eval(t.Right, env)
		if err != nil {
			return nil, err
		}
		return &VPath{Ty: ty, Left: l, Right: r}, nil
	case *Pair:
		f, err := g.eval(t.Fst, env)
		if err != nil {
			return nil, err
		}
		s, err := g.eval(t.Snd, env)
		if err != nil {
			return nil, err
		}
		return &VPair{Fst: f, Snd: s}, nil
	case *App:
		fn, err := g.eval(t.Fn, env)
		if err != nil {
			return nil, err
		}
		arg, err := g.eval(t.Arg, env)
		if err != nil {
			return nil, err
		}
		return g.apply(fn, VArg{Name: t.ArgName, Implicit: t.Implicit, V: arg}), nil
	case *Let:
		v, err := g.eval(t.Val, env)
		if err != nil {
			return nil, err
		}
		return g.eval(t.Body, append(env, v))
	case *Lit:
		return &VLit{N: t.N}, nil
	case *Const:
		return g.constValue(t.Name)
	case *Opened:
		return g.openedValue(t.Name)
	case *Meta:
		return &VNeutral{Head: &HMeta{Id: t.Id}}, nil
	case *Proj:
		v, err := g.eval(t.T, env)
		if err != nil {
			return nil, err
		}
		return g.project(v, t.Field), nil
	case *Elim:
		var scrut Value
		if t.Scrutinee != nil {
			var err error
			scrut, err = g.eval(t.Scrutinee, env)
			if err != nil {
				return nil, err
			}
		}
		return g.elimValue(scrut, t.Cases, env), nil
	case *Hole:
		return nil, fmt.Errorf("internal: hole reached evaluation")
	case *Placeholder:
		return nil, fmt.Errorf("internal: placeholder reached evaluation")
	}
	return nil, fmt.Errorf("internal: cannot evaluate %T", t)
}

// openedValue builds a value for a definition named on an 'unfolding'
// line: the reference is marked open, so the evaluator unfolds it even
// though the definition is opaque elsewhere.
func (g *Globals) openedValue(name string) (Value, error) {
	gl, ok := g.Lookup(name)
	if !ok {
		return nil, fmt.Errorf("internal: unknown constant %q", name)
	}
	if gl.Kind == GData {
		return &VData{Name: gl.Name}, nil
	}
	if gl.Kind == GCtor {
		return &VNeutral{Head: &HCtor{C: gl.Ctor}}, nil
	}
	return &VNeutral{Head: &HGlobal{G: gl, Open: true}}, nil
}

// constValue looks up a constant.
func (g *Globals) constValue(name string) (Value, error) {
	gl, ok := g.Lookup(name)
	if !ok {
		return nil, fmt.Errorf("internal: unknown constant %q", name)
	}
	switch gl.Kind {
	case GData:
		return &VData{Name: gl.Name}, nil
	case GCtor:
		return &VNeutral{Head: &HCtor{C: gl.Ctor}}, nil
	}
	return &VNeutral{Head: &HGlobal{G: gl}}, nil
}

// apply applies a function value to one argument.
func (g *Globals) apply(fn Value, arg VArg) Value {
	switch fn := fn.(type) {
	case *VLam:
		return fn.Body(arg.V)
	case *VPath:
		return fn.Left
	case *VNeutral:
		nv := &VNeutral{Head: fn.Head, Spine: append(append([]VArg{}, fn.Spine...), arg)}
		switch h := fn.Head.(type) {
		case *HVar:
			if d, ok := arg.V.(*VDim); ok && h.Path != nil {
				if d.End == 0 {
					return h.Path.Left
				}
				if d.End == 1 {
					return h.Path.Right
				}
			}
		case *HGlobal:
			return g.fire(h.G, nv, h.Open)
		case *HCtor:
			if len(nv.Spine) >= h.C.NumFields() {
				return g.fireCtor(h.C, nv)
			}
		}
		return nv
	case *VData:
		return &VData{Name: fn.Name, Args: append(append([]Value{}, fn.Args...), arg.V)}
	}
	return fn
}

// fire tries to reduce a global applied to a spine. Definitions are opaque
// by default: a plain definition reduces only when the reference came from
// an 'unfolding' line (opened), while an abbrev always unfolds.
func (g *Globals) fire(gl *Global, nv *VNeutral, opened bool) Value {
	if gl.Native != nil {
		if len(nv.Spine) < len(gl.Bind) {
			return nv
		}
		args := make([]Value, len(gl.Bind))
		for i := range gl.Bind {
			args[i] = nv.Spine[i].V
		}
		return gl.Native(g, args)
	}
	if gl.Kind == GData || gl.Kind == GCtor || gl.Axiom || gl.HasHoles {
		return nv
	}
	if len(nv.Spine) < len(gl.Bind) {
		return nv
	}
	if gl.Kind == GFun && !opened && !g.Open[gl.Name] {
		return nv
	}
	body, ok := g.fireClauses(gl, nv.Spine)
	if !ok {
		return nv
	}
	return body
}

// fireCtor returns the constructor application as its own value.
func (g *Globals) fireCtor(c *Ctor, nv *VNeutral) Value { return nv }

// fireClauses matches a function's clauses against a spine and evaluates the
// first clause that matches.
func (g *Globals) fireClauses(gl *Global, spine []VArg) (Value, bool) {
	for _, cl := range gl.Clauses {
		ok, env := g.matchClause(gl.Bind, cl.Patterns, spine)
		if !ok {
			continue
		}
		// A function is transparent to itself while its clause runs, so that
		// recursive calls in the body reduce.
		prev := g.Open[gl.Name]
		g.Open[gl.Name] = true
		v, err := g.eval(cl.Body, env)
		if prev {
			g.Open[gl.Name] = true
		} else {
			delete(g.Open, gl.Name)
		}
		if err != nil {
			return nil, false
		}
		return v, true
	}
	return nil, false
}

// matchClause matches explicit patterns against the explicit spine entries,
// placing implicit values and bound variables in the environment in the
// order of the telescope.
func (g *Globals) matchClause(bind []Binder, pats []Pattern, spine []VArg) (bool, Env) {
	env := make(Env, 0, len(bind))
	pi := 0
	for i, b := range bind {
		v := g.force(spine[i].V)
		if b.Implicit {
			env = append(env, v)
			continue
		}
		if pi >= len(pats) {
			return false, nil
		}
		ok, vals := matchPattern(pats[pi], v)
		if !ok {
			return false, nil
		}
		for _, bv := range vals {
			env = append(env, g.force(bv))
		}
		pi++
	}
	if pi != len(pats) {
		return false, nil
	}
	return true, env
}

// matchPattern reports whether a pattern matches a value and returns the
// values bound by its variables, left to right.
func matchPattern(p Pattern, v Value) (bool, []Value) {
	switch p := p.(type) {
	case *PVar:
		return true, []Value{v}
	case *PWild:
		return true, nil
	case *PCon:
		v = constructorForm(v)
		nv, ok := v.(*VNeutral)
		if !ok {
			return false, nil
		}
		h, ok := nv.Head.(*HCtor)
		if !ok || h.C.Name != p.Name || len(p.Args) > len(nv.Spine) {
			return false, nil
		}
		off := len(nv.Spine) - len(p.Args)
		var all []Value
		for i, ap := range p.Args {
			ok, vs := matchPattern(ap, nv.Spine[off+i].V)
			if !ok {
				return false, nil
			}
			all = append(all, vs...)
		}
		return true, all
	}
	return false, nil
}

// constructorForm puts a literal number into the constructor spine form that
// patterns match: 2 becomes suc (suc zero).
func constructorForm(v Value) Value {
	lit, ok := v.(*VLit)
	if !ok {
		return v
	}
	var out Value = &VNeutral{Head: &HCtor{C: zeroCtor}}
	for i := 0; i < lit.N; i++ {
		out = &VNeutral{Head: &HCtor{C: sucCtor}, Spine: []VArg{{V: out}}}
	}
	return out
}

// elimValue builds the value of an elim expression.
func (g *Globals) elimValue(scrut Value, cases []ElimCase, env Env) Value {
	return &VNeutral{Head: &HElim{Scrut: scrut, Cases: cases, Env: append(Env{}, env...)}}
}

// force reduces a neutral value one step where possible.
func (g *Globals) force(v Value) Value {
	nv, ok := v.(*VNeutral)
	if !ok {
		return v
	}
	switch h := nv.Head.(type) {
	case *HMeta:
		if m := g.Meta(h.Id); m != nil && m.Solved != nil && len(nv.Spine) == 0 {
			return g.force(m.Solved)
		}
		return nv
	case *HGlobal:
		r := g.fire(h.G, nv, h.Open)
		if r != Value(nv) {
			if rv, ok := r.(*VNeutral); !ok || rv.Head != nv.Head || len(rv.Spine) != len(nv.Spine) {
				return g.force(r)
			}
		}
		return nv
	case *HElim:
		dv := g.force(h.Scrut)
		if cv, ok := dv.(*VNeutral); ok {
			if ch, ok := cv.Head.(*HCtor); ok {
				for _, c := range h.Cases {
					pc, ok := c.Pattern.(*PCon)
					if !ok || pc.Name != ch.C.Name {
						continue
					}
					matches, vals := matchPattern(pc, dv)
					if !matches {
						continue
					}
					env := append(append(Env{}, h.Env...), vals...)
					if r, err := g.eval(c.Body, env); err == nil {
						return r
					}
				}
			}
		}
		return nv
	case *HProj:
		tv := g.force(h.T)
		if pv, ok := tv.(*VPair); ok {
			if h.Field == 0 {
				return pv.Fst
			}
			return pv.Snd
		}
		return nv
	}
	return v
}

// project projects field 0 or 1 from a pair value.
func (g *Globals) project(v Value, field int) Value {
	switch v := v.(type) {
	case *VPair:
		if field == 0 {
			return v.Fst
		}
		if field == 1 {
			return v.Snd
		}
	}
	if nv, ok := v.(*VNeutral); ok {
		return &VNeutral{Head: &HProj{T: nv, Field: field}}
	}
	return v
}

// typeValueOf builds the value of a Pi telescope ending in result. Each
// binder's type is elaborated relative to the binders before it, and result
// relative to the whole telescope.
func (g *Globals) typeValueOf(bind []Binder, result Term) (Value, error) {
	var build func(bind []Binder, env Env) (Value, error)
	build = func(bind []Binder, env Env) (Value, error) {
		if len(bind) == 0 {
			return g.eval(result, env)
		}
		dom, err := g.eval(bind[0].Ty, env)
		if err != nil {
			return nil, err
		}
		b := bind[0]
		return &VPi{Name: b.Name, Implicit: b.Implicit, Dom: dom, Cod: func(v Value) Value {
			r, err := build(bind[1:], append(env, v))
			if err != nil {
				return &VType{Level: 0}
			}
			return r
		}}, nil
	}
	return build(bind, nil)
}

// typeValueWithResultValue builds the Pi telescope of bind whose result is a
// fixed value (used for constructors, whose result is the data type applied
// to its parameters).
func (g *Globals) typeValueWithResultValue(bind []Binder, result func(env Env) Value) (Value, error) {
	var build func(bind []Binder, env Env) (Value, error)
	build = func(bind []Binder, env Env) (Value, error) {
		if len(bind) == 0 {
			return result(env), nil
		}
		dom, err := g.eval(bind[0].Ty, env)
		if err != nil {
			return nil, err
		}
		b := bind[0]
		return &VPi{Name: b.Name, Implicit: b.Implicit, Dom: dom, Cod: func(v Value) Value {
			r, err := build(bind[1:], append(env, v))
			if err != nil {
				return &VType{Level: 0}
			}
			return r
		}}, nil
	}
	return build(bind, nil)
}

// EvalLevel evaluates a closed universe level.
func EvalLevel(l *LvlExpr) (int, error) {
	if l == nil {
		return 0, fmt.Errorf("missing level")
	}
	switch l.Kind {
	case LNum:
		return l.N, nil
	case LSucc:
		a, err := EvalLevel(l.A)
		if err != nil {
			return 0, err
		}
		return a + 1, nil
	case LMax:
		a, err := EvalLevel(l.A)
		if err != nil {
			return 0, err
		}
		b, err := EvalLevel(l.B)
		if err != nil {
			return 0, err
		}
		if a > b {
			return a, nil
		}
		return b, nil
	case LAdd:
		a, err := EvalLevel(l.A)
		if err != nil {
			return 0, err
		}
		b, err := EvalLevel(l.B)
		if err != nil {
			return 0, err
		}
		return a + b, nil
	case LVar:
		return 0, fmt.Errorf("level variables are outside this fragment: %s", l.Name)
	}
	return 0, fmt.Errorf("bad level expression")
}

// PrintLevel renders a level expression.
func PrintLevel(l *LvlExpr) string {
	if l == nil {
		return "?"
	}
	switch l.Kind {
	case LNum:
		return fmt.Sprintf("%d", l.N)
	case LVar:
		return l.Name
	case LSucc:
		return "(" + PrintLevel(l.A) + " + 1)"
	case LMax:
		return "(" + PrintLevel(l.A) + " ⊔ " + PrintLevel(l.B) + ")"
	case LAdd:
		return "(" + PrintLevel(l.A) + " + " + PrintLevel(l.B) + ")"
	}
	return "?"
}
