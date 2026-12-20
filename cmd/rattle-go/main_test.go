package main

import (
	"os"
	"path/filepath"
	"testing"
)

func writeTemp(t *testing.T, src string) string {
	t.Helper()
	dir := t.TempDir()
	p := filepath.Join(dir, "test.antt")
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestCheckExitCodes(t *testing.T) {
	good := writeTemp(t, "id : (A : Type 0) → A → A\nid A x = x\n")
	if code := check(good, false); code != 0 {
		t.Fatalf("check good = %d, want 0", code)
	}
	bad := writeTemp(t, "bad : ℕ\nbad = notdefined\n")
	if code := check(bad, false); code != 1 {
		t.Fatalf("check bad = %d, want 1", code)
	}
	hole := writeTemp(t, "test : ℕ → ℕ\ntest n = ?\n")
	if code := check(hole, false); code != 1 {
		t.Fatalf("check hole without --allow-holes = %d, want 1", code)
	}
	if code := check(hole, true); code != 0 {
		t.Fatalf("check hole with --allow-holes = %d, want 0", code)
	}
}

func TestQueries(t *testing.T) {
	p := writeTemp(t, `
abbrev two : ℕ
two = suc (suc zero)

add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)
`)
	if code := typeOf(p, "add"); code != 0 {
		t.Fatalf("typeOf add = %d, want 0", code)
	}
	if code := normalForm(p, "two"); code != 0 {
		t.Fatalf("normalForm two = %d, want 0", code)
	}
	if code := typeOf(p, "nope"); code != 1 {
		t.Fatalf("typeOf missing = %d, want 1", code)
	}
	if code := normalForm(p, "add"); code != 1 {
		t.Fatalf("normalForm of a function should fail, got %d", code)
	}
}

func TestMissingFile(t *testing.T) {
	if code := check(filepath.Join(t.TempDir(), "missing.antt"), false); code != 2 {
		t.Fatalf("missing file = %d, want 2", code)
	}
}
