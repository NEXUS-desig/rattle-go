package tt

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func check(t *testing.T, src string) (*Globals, *CheckResult) {
	t.Helper()
	g, res := CheckFile(src)
	return g, res
}

func wantOK(t *testing.T, src string) *Globals {
	t.Helper()
	g, res := check(t, src)
	if len(res.Errors) > 0 {
		t.Fatalf("expected success, got errors:\n%s", joinErrors(res))
	}
	return g
}

func wantErr(t *testing.T, src string, kind string) {
	t.Helper()
	_, res := check(t, src)
	if len(res.Errors) == 0 {
		t.Fatalf("expected an error of kind %s, got success", kind)
	}
	found := false
	for _, e := range res.Errors {
		if te, ok := e.(*TypeError); ok && te.Kind == kind {
			found = true
		}
	}
	if !found {
		t.Fatalf("expected an error of kind %s, got:\n%s", kind, joinErrors(res))
	}
}

func joinErrors(res *CheckResult) string {
	var sb strings.Builder
	for _, e := range res.Errors {
		sb.WriteString(e.Error())
		sb.WriteString("\n")
	}
	return sb.String()
}

func TestIdentity(t *testing.T) {
	wantOK(t, `
id : (A : Type 0) → A → A
id A x = x
`)
}

func TestConstant(t *testing.T) {
	wantOK(t, `
const : (A B : Type 0) → A → B → A
const A B a b = a
`)
}

func TestDouble(t *testing.T) {
	wantOK(t, `
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))
`)
}

func TestDoubleComputes(t *testing.T) {
	g := wantOK(t, `
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

r : ℕ
unfolding double
r = double 2
`)
	rGl, _ := g.Lookup("r")
	v, err := g.eval(rGl.Clauses[0].Body, nil)
	if err != nil {
		t.Fatal(err)
	}
	if got := g.ShowValueIn(v, 0, nil); got != "4" {
		t.Fatalf("double 2 = %s, want 4", got)
	}
}

func TestOpaqueFunctionDoesNotCompute(t *testing.T) {
	// Without an unfolding line, a call does not reduce.
	wantErr(t, `
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

bad : double 1 ≡ 2
bad = refl
`, "BoundaryMismatch")
}

func TestImplicitArguments(t *testing.T) {
	wantOK(t, `
const' : {A : Type 0} {B : Type 0} → A → B → A
const' a b = a

use_const : ℕ
use_const = const' zero (suc zero)
`)
}

func TestImplicitExplicitUse(t *testing.T) {
	wantOK(t, `
const' : {A : Type 0} {B : Type 0} → A → B → A
const' a b = a

use_const : ℕ
use_const = const' {A = ℕ} {B = ℕ} zero (suc zero)
`)
}

func TestAbbrevUnfolds(t *testing.T) {
	wantOK(t, `
abbrev two : ℕ
two = suc (suc zero)

two_is_two : two ≡ suc (suc zero)
two_is_two = refl
`)
}

func TestOpaqueDoesNotUnfold(t *testing.T) {
	wantErr(t, `
opaque : ℕ
opaque = suc zero

bad : suc zero ≡ opaque
bad = refl
`, "BoundaryMismatch")
}

func TestUnfolding(t *testing.T) {
	wantOK(t, `
opaque : ℕ
opaque = suc zero

open_it : ℕ
unfolding opaque
open_it = opaque

open_is : suc zero ≡ open_it
unfolding open_it
open_is = refl
`)
}

func TestSigmaPair(t *testing.T) {
	wantOK(t, `
swap : (A B : Type 0) → (A × B) → (B × A)
swap A B p = (p.1, p.0)
`)
}

func TestSigmaPairCompute(t *testing.T) {
	g := wantOK(t, `
swap : (A B : Type 0) → (B × A) → (A × B)
swap A B p = (p.1, p.0)

pair : ℕ × ℕ
pair = (zero, suc zero)
`)
	_ = g
}

func TestPathRefl(t *testing.T) {
	wantOK(t, `
id : ℕ → ℕ
id x = x

p : id zero ≡ zero
unfolding id
p = refl
`)
}

func TestPathFails(t *testing.T) {
	wantErr(t, `
p : zero ≡ suc zero
p = refl
`, "BoundaryMismatch")
}

func TestTypeMismatch(t *testing.T) {
	wantErr(t, `
bad : ℕ
bad = zero zero
`, "TypeMismatch")
}

func TestScopeError(t *testing.T) {
	wantErr(t, `
bad : ℕ
bad = notdefined
`, "Scope")
}

func TestNonStructuralRejected(t *testing.T) {
	wantErr(t, `
loop : ℕ → ℕ
loop n = loop n
`, "NotStructural")
}

func TestStructuralAccepted(t *testing.T) {
	wantOK(t, `
plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
`)
}

func TestHoleReported(t *testing.T) {
	g, res := check(t, `
test : ℕ → ℕ
test n = ?
`)
	if len(res.Errors) > 0 {
		t.Fatalf("holes should not be errors: %v", res.Errors)
	}
	if len(res.Holes) != 1 {
		t.Fatalf("want 1 hole, got %d", len(res.Holes))
	}
	goal := g.GoalText(res.Holes[0])
	if !strings.Contains(goal, "⊢ ℕ") {
		t.Fatalf("goal should mention ℕ, got:\n%s", goal)
	}
	if !strings.Contains(goal, "n : ℕ") {
		t.Fatalf("goal should mention the context, got:\n%s", goal)
	}
}

func TestDataTypeWithParams(t *testing.T) {
	wantOK(t, `
data List (A : Type 0) where
  nil : List A
  cons : A → List A → List A

length : {A : Type 0} → List A → ℕ
length nil = zero
length (cons x xs) = suc (length xs)
`)
}

func TestDataTypeCompute(t *testing.T) {
	g := wantOK(t, `
data List (A : Type 0) where
  nil : List A
  cons : A → List A → List A

length : {A : Type 0} → List A → ℕ
length nil = zero
length (cons x xs) = suc (length xs)

abbrev l : List ℕ
l = cons zero (cons zero nil)

n : ℕ
unfolding length
n = length l
`)
	nGl, _ := g.Lookup("n")
	v, err := g.eval(nGl.Clauses[0].Body, nil)
	if err != nil {
		t.Fatal(err)
	}
	if got := g.ShowValueIn(v, 0, nil); got != "2" {
		t.Fatalf("n = %s, want 2", got)
	}
}

func TestUniverses(t *testing.T) {
	wantOK(t, `
A : Type 1
A = Type 0

B : Type 2
B = Type 1
`)
}

func TestUniverseMismatch(t *testing.T) {
	wantErr(t, `
A : Type 0
A = Type 0
`, "TypeMismatch")
}

func TestLet(t *testing.T) {
	wantOK(t, `
f : ℕ
f = let n : ℕ = suc zero in suc n
`)
}

func TestExampleFiles(t *testing.T) {
	files, err := filepath.Glob("../../examples/*.antt")
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Skip("no example files")
	}
	for _, f := range files {
		t.Run(filepath.Base(f), func(t *testing.T) {
			data, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			_, res := CheckFile(string(data))
			if len(res.Errors) > 0 {
				t.Fatalf("%s:\n%s", f, joinErrors(res))
			}
		})
	}
}

func TestPathLambda(t *testing.T) {
	wantOK(t, `
const_path : (x : ℕ) → x ≡ x
const_path x = λ i. x

refl' : zero ≡ zero
refl' = λ i. zero
`)
}

func TestPathLambdaBoundary(t *testing.T) {
	wantErr(t, `
bad : zero ≡ suc zero
bad = λ i. zero
`, "BoundaryMismatch")
}

func TestPathApplication(t *testing.T) {
	wantOK(t, `
ap_id : (A : Type 0) → (x y : A) → x ≡ y → x ≡ y
ap_id A x y p = λ i. p i
`)
}

func TestUnsolvedMeta(t *testing.T) {
	wantErr(t, `
bad : ℕ
bad = _
`, "unsolved")
}

func TestUnfoldingScopedToDeclaration(t *testing.T) {
	wantErr(t, `
one : ℕ
one = suc zero

open_one : ℕ
unfolding one
open_one = one

closed : suc zero ≡ open_one
closed = refl
`, "BoundaryMismatch")
}

func TestListLiteralNeedsExpectedType(t *testing.T) {
	wantErr(t, `
bad : ℕ
bad = [zero]
`, "Unsupported")
}

func TestSigmaProjectionCompute(t *testing.T) {
	wantOK(t, `
swap : (A B : Type 0) → (A × B) → (B × A)
swap A B p = (p.1, p.0)

abbrev pair : ℕ × ℕ
pair = (zero, suc zero)

abbrev result : ℕ × ℕ
result = swap ℕ ℕ pair

first_is : result.0 ≡ 1
unfolding result swap
first_is = refl
`)
}
