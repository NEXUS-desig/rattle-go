// Package tt implements a Go port of the core of AnTT, the dependent type
// theory used by github.com/anthropics/rattle for its contracts and proofs.
//
// The port is a self-contained fragment: universes with level expressions,
// dependent functions (Pi), pairs (Sigma), an interval and path type with
// boundary conditions, inductive data types with parameters and indices,
// structural recursion with pattern-matching clauses, bidirectional
// elaboration with metavariables, and a normalizing evaluator (NbE).
//
// It deliberately omits the cubical Kan operations (hcom, coe), higher
// inductive types, records, and most tactics; see README.md.
package tt

// Term is a source term, in de Bruijn representation for bound variables.
type Term interface{ isTerm() }

type (
	// Var is a de Bruijn index into the current context.
	Var struct{ Idx int }

	// Univ is a universe, Type l.
	Univ struct{ Level *LvlExpr }

	// Pi is a dependent function type (x : Dom) -> Cod. An implicit Pi
	// stands for AnTT's {x : Dom} -> Cod and is inserted automatically
	// at application sites.
	Pi struct {
		Name     string
		Implicit bool
		Dom      Term
		Cod      Term
	}

	// Lam is a lambda abstraction; multi-binder lambdas are nested.
	Lam struct {
		Name string
		Body Term
	}

	// App is an application. Implicit marks an argument written as
	// {x = e}; ArgName is x (empty for anonymous {e}).
	App struct {
		Fn       Term
		Arg      Term
		Implicit bool
		ArgName  string
	}

	// Sigma is a dependent pair type (x : Dom) × Cod.
	Sigma struct {
		Name string
		Dom  Term
		Cod  Term
	}

	// Pair is (Fst, Snd).
	Pair struct{ Fst, Snd Term }

	// Proj is (T).0, (T).1, ...; Field is zero-based.
	Proj struct {
		T     Term
		Field int
	}

	// PathT is a path type: Path Ty Left Right, i.e. Left ≡ Right in Ty.
	PathT struct{ Ty, Left, Right Term }

	// Let is let Name (: Ann)? = Val in Body.
	Let struct {
		Name string
		Ann  Term // may be nil
		Val  Term
		Body Term
	}

	// Lit is a natural-number literal.
	Lit struct{ N int }

	// DimLit is an interval endpoint 0 or 1, produced only by quotation.
	DimLit struct{ N int }

	// Hole is ? or ?name.
	Hole struct {
		Name string
		Pos  Pos
	}

	// Placeholder is _, a metavariable the user does not want to hear about.
	Placeholder struct{}

	// Ident is an unresolved name produced by the parser.
	Ident struct{ Name string }

	// Const is a reference to a global definition, constructor or data type.
	Const struct{ Name string }

	// Opened is a reference to a definition that this declaration's
	// 'unfolding' line makes transparent. The evaluator unfolds it even
	// though the definition is opaque elsewhere.
	Opened struct{ Name string }

	// Tuple is an n-ary tuple; checked against a Sigma telescope or a
	// record. Only binary pairs are implemented so far.
	Tuple struct{ Elems []Term }

	// ListLit is [a, b, ...], parsed as sugar for cons chains.
	ListLit struct{ Elems []Term }

	// Meta is an elaboration metavariable.
	Meta struct{ Id int }

	// ElimCase is one branch of an elim expression.
	ElimCase struct {
		Pattern Pattern
		Body    Term
	}

	// Elim is elim [ cases ], optionally on a scrutinee: elim e [ ... ].
	Elim struct {
		Scrutinee Term // may be nil
		Cases     []ElimCase
	}

	// The primitive interval type, written 𝕀.
	Interval struct{}
)

func (*Var) isTerm()         {}
func (*Univ) isTerm()        {}
func (*Pi) isTerm()          {}
func (*Lam) isTerm()         {}
func (*App) isTerm()         {}
func (*Sigma) isTerm()       {}
func (*Pair) isTerm()        {}
func (*Proj) isTerm()        {}
func (*PathT) isTerm()       {}
func (*Let) isTerm()         {}
func (*Lit) isTerm()         {}
func (*DimLit) isTerm()      {}
func (*Hole) isTerm()        {}
func (*Placeholder) isTerm() {}
func (*Ident) isTerm()       {}
func (*Const) isTerm()       {}
func (*Opened) isTerm()      {}
func (*Tuple) isTerm()       {}
func (*ListLit) isTerm()     {}
func (*Meta) isTerm()        {}
func (*Elim) isTerm()        {}
func (*Interval) isTerm()    {}

// --- Universe levels ---

type LvlKind int

const (
	LNum  LvlKind = iota // a numeral
	LVar                 // a level variable or metavariable
	LSucc                // A + 1
	LMax                 // A ⊔ B
	LAdd                 // A + B
)

// LvlExpr is a universe-level expression.
type LvlExpr struct {
	Kind LvlKind
	N    int
	Name string
	A, B *LvlExpr
}

func LNumOf(n int) *LvlExpr         { return &LvlExpr{Kind: LNum, N: n} }
func LVarOf(name string) *LvlExpr   { return &LvlExpr{Kind: LVar, Name: name} }
func LSuccOf(a *LvlExpr) *LvlExpr   { return &LvlExpr{Kind: LSucc, A: a} }
func LMaxOf(a, b *LvlExpr) *LvlExpr { return &LvlExpr{Kind: LMax, A: a, B: b} }
func LAddOf(a, b *LvlExpr) *LvlExpr { return &LvlExpr{Kind: LAdd, A: a, B: b} }

// --- Patterns ---

// Pattern is a left-hand-side pattern of a function clause.
type Pattern interface{ isPattern() }

type (
	// PName is an unresolved pattern name: a constructor if one of that
	// name is in scope, otherwise a variable binder. Args are the explicit
	// arguments written after the name.
	PName struct {
		Name string
		Args []Pattern
	}
	// PVar binds a variable.
	PVar struct{ Name string }
	// PWild matches anything and binds nothing.
	PWild struct{}
	// PCon matches a constructor and its explicit fields, after elaboration.
	PCon struct {
		Name string
		Args []Pattern
	}
)

func (*PName) isPattern() {}
func (*PVar) isPattern()  {}
func (*PWild) isPattern() {}
func (*PCon) isPattern()  {}

// Binder is one entry in the telescope of a definition or constructor.
type Binder struct {
	Name     string
	Implicit bool
	Ty       Term
}

// Clause is one equation of a function definition. Patterns correspond to
// the explicit binders of the telescope, in order.
type Clause struct {
	Patterns []Pattern
	Body     Term
	Pos      Pos
}

// Pos is a source position (1-based).
type Pos struct {
	Line, Col int
}
