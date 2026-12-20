package tt

import "fmt"

// GlobalType exposes a global's type to the CLI.
func (g *Globals) GlobalType(gl *Global) (Value, error) {
	e := newElaborator(g)
	e.decl = gl.Name
	return e.globalType(gl)
}

// GlobalValue evaluates a closed global definition. A plain definition is
// opaque, so its normal form is its own name. An abbrev unfolds.
func (g *Globals) GlobalValue(gl *Global) (Value, error) {
	switch gl.Kind {
	case GData:
		return &VType{Level: gl.Data.Univ}, nil
	case GCtor:
		return &VNeutral{Head: &HCtor{C: gl.Ctor}}, nil
	case GFun:
		if len(gl.Bind) > 0 {
			return nil, fmt.Errorf("%s is a function; only closed values can be normalized", gl.Name)
		}
		return &VNeutral{Head: &HGlobal{G: gl}}, nil
	}
	if len(gl.Bind) > 0 {
		return nil, fmt.Errorf("%s is a function; only closed values can be normalized", gl.Name)
	}
	if len(gl.Clauses) != 1 {
		return nil, fmt.Errorf("%s has no single body to normalize", gl.Name)
	}
	return g.eval(gl.Clauses[0].Body, nil)
}
