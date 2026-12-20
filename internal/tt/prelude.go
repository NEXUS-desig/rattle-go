package tt

// zeroCtor and sucCtor are the prelude's natural-number constructors.
var (
	zeroCtor *Ctor
	sucCtor  *Ctor
)

// installPrelude defines the built-in fragment of AnTT's Prim module: the
// natural numbers with zero and suc, and a marker for refl (which the
// elaborator treats specially for path types).
func installPrelude(g *Globals) {
	// data ℕ : Type 0 where zero : ℕ; suc : ℕ → ℕ
	nat := &Data{Name: "ℕ", Result: &Univ{Level: LNumOf(0)}, Univ: 0}
	natGl := &Global{Name: "ℕ", Kind: GData, Data: nat, Result: &Univ{Level: LNumOf(0)}}
	natGl.Ty = &VType{Level: 0}
	g.byName["ℕ"] = natGl
	g.order = append(g.order, natGl)

	zero := &Ctor{Name: "zero", Data: nat, Index: 0}
	zeroGl := &Global{Name: "zero", Kind: GCtor, Ctor: zero}
	zeroGl.Ty = &VData{Name: "ℕ"}
	g.byName["zero"] = zeroGl
	g.order = append(g.order, zeroGl)
	nat.Ctors = append(nat.Ctors, zero)
	zeroCtor = zero

	suc := &Ctor{Name: "suc", Data: nat, Index: 1, Bind: []Binder{{Name: "", Ty: &Const{Name: "ℕ"}}}}
	sucGl := &Global{Name: "suc", Kind: GCtor, Ctor: suc, Bind: suc.Bind}
	sucGl.Ty = &VPi{Name: "", Dom: &VData{Name: "ℕ"}, Cod: func(Value) Value { return &VData{Name: "ℕ"} }}
	g.byName["suc"] = sucGl
	g.order = append(g.order, sucGl)
	nat.Ctors = append(nat.Ctors, suc)
	sucCtor = suc

	// refl: a constant the elaborator uses for proofs of paths.
	reflGl := &Global{Name: "refl", Kind: GAxiom, Axiom: true}
	reflGl.Ty = &VType{Level: 0}
	g.byName["refl"] = reflGl
	g.order = append(g.order, reflGl)
}

// natValue returns the value of the natural-number type.
func (g *Globals) natValue() Value { return &VData{Name: "ℕ"} }
