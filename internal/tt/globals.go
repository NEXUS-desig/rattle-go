package tt

import (
	"fmt"
	"sort"
)

// Globals holds every top-level definition of a file, in declaration order,
// plus the built-in prelude.
type Globals struct {
	byName   map[string]*Global
	order    []*Global
	metas    map[int]*MetaEntry
	NextMeta int
	// Metas is the metavariable table, exposed for diagnostics.
	Metas map[int]*MetaEntry
	// FreshLevel is the next free de Bruijn level for quotation and
	// unification.
	FreshLevel int
	// Holes collects the user's ? holes.
	Holes []*HoleEntry
	// Open holds the names the current declaration's 'unfolding' line
	// opens.
	Open map[string]bool
}

// MetaEntry is an unsolved metavariable.
type MetaEntry struct {
	Id     int
	Ty     Value
	Env    Env
	Solved Value
}

// HoleEntry is a user hole reported by the checker.
type HoleEntry struct {
	Name string
	Ty   Value
	Env  Env
	Pos  Pos
	Ctx  []*ContextEntry
	Decl string
}

// NewGlobals builds a Globals with the prelude installed.
func NewGlobals() *Globals {
	metas := map[int]*MetaEntry{}
	g := &Globals{byName: map[string]*Global{}, metas: metas, Metas: metas, Open: map[string]bool{}}
	installPrelude(g)
	return g
}

// Lookup finds a global by name.
func (g *Globals) Lookup(name string) (*Global, bool) {
	gl, ok := g.byName[name]
	return gl, ok
}

// Define adds a global, refusing duplicates.
func (g *Globals) Define(gl *Global) error {
	if _, ok := g.byName[gl.Name]; ok {
		return fmt.Errorf("the name %s is already defined", gl.Name)
	}
	g.byName[gl.Name] = gl
	g.order = append(g.order, gl)
	return nil
}

// SortedNames returns the defined names in declaration order.
func (g *Globals) SortedNames() []string {
	names := make([]string, 0, len(g.order))
	for _, gl := range g.order {
		names = append(names, gl.Name)
	}
	return names
}

// NewMeta allocates a metavariable in a context with the given type.
func (g *Globals) NewMeta(ty Value, env Env) *MetaEntry {
	id := g.NextMeta
	g.NextMeta++
	m := &MetaEntry{Id: id, Ty: ty, Env: env}
	g.metas[id] = m
	return m
}

// Meta looks up a metavariable.
func (g *Globals) Meta(id int) *MetaEntry { return g.metas[id] }

var _ = sort.Strings
