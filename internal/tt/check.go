package tt

import (
	"fmt"
	"strings"
)

// CheckResult holds the outcome of checking a file.
type CheckResult struct {
	Errors []error
	Holes  []*HoleEntry
	// Accepted counts declarations that checked.
	Accepted int
}

// CheckFile parses and checks a whole file against the prelude, returning
// the globals that survive. A parse error voids the file.
func CheckFile(src string) (*Globals, *CheckResult) {
	res := &CheckResult{}
	decls, err := ParseFile(src)
	if err != nil {
		res.Errors = append(res.Errors, err)
		return nil, res
	}
	g := NewGlobals()
	for _, d := range decls {
		if err := g.ProcessDecl(d); err != nil {
			res.Errors = append(res.Errors, err)
			continue
		}
		res.Accepted++
	}
	res.Holes = g.Holes
	return g, res
}

// GoalText renders a hole's context and goal for display.
func (g *Globals) GoalText(h *HoleEntry) string {
	var sb strings.Builder
	name := h.Name
	if name == "" {
		name = "?"
	} else {
		name = "?" + name
	}
	decl := h.Decl
	if decl == "" {
		decl = "?"
	}
	fmt.Fprintf(&sb, "goal %s in `%s`\n", name, decl)
	names := make([]string, len(h.Ctx))
	for i, c := range h.Ctx {
		names[i] = c.Name
		ty := g.ShowValueIn(c.Ty, i, names[:i])
		fmt.Fprintf(&sb, "    %s : %s\n", c.Name, ty)
	}
	sb.WriteString("  ⊢ ")
	sb.WriteString(g.ShowValueIn(h.Ty, len(h.Ctx), names))
	return sb.String()
}
