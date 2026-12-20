// Command rattle-go is a Go port of the small kernel of AnTT, the proof
// checker of github.com/anthropics/rattle.
//
// Usage:
//
//	rattle-go check [--allow-holes] FILE   check a file, report goals and errors
//	rattle-go type FILE NAME               print the type of a definition
//	rattle-go nf FILE NAME                 print a definition's normal form
package main

import (
	"fmt"
	"os"

	"rattle-go/internal/tt"
)

func main() {
	if len(os.Args) < 2 {
		usage()
		os.Exit(2)
	}
	switch os.Args[1] {
	case "check":
		args := os.Args[2:]
		allowHoles := false
		if len(args) > 0 && args[0] == "--allow-holes" {
			allowHoles = true
			args = args[1:]
		}
		if len(args) != 1 {
			usage()
			os.Exit(2)
		}
		os.Exit(check(args[0], allowHoles))
	case "type":
		if len(os.Args) != 4 {
			usage()
			os.Exit(2)
		}
		os.Exit(typeOf(os.Args[2], os.Args[3]))
	case "nf":
		if len(os.Args) != 4 {
			usage()
			os.Exit(2)
		}
		os.Exit(normalForm(os.Args[2], os.Args[3]))
	case "help", "--help", "-h":
		usage()
	default:
		usage()
		os.Exit(2)
	}
}

func usage() {
	fmt.Fprintln(os.Stderr, `rattle-go, a Go port of the AnTT small kernel

usage:
  rattle-go check [--allow-holes] FILE   check a file; exit 0 accepted, 1 refused, 2 bad call
  rattle-go type FILE NAME               print the type of NAME
  rattle-go nf FILE NAME                 print the normal form of NAME`)
}

func readFile(path string) (string, int) {
	data, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%s: %v\n", path, err)
		return "", 2
	}
	return string(data), 0
}

func check(path string, allowHoles bool) int {
	src, code := readFile(path)
	if code != 0 {
		return code
	}
	g, res := tt.CheckFile(src)
	if g == nil {
		fmt.Println(res.Errors[0])
		return 1
	}
	for _, err := range res.Errors {
		fmt.Println(err)
	}
	for _, h := range res.Holes {
		fmt.Println(g.GoalText(h))
	}
	status := 0
	if len(res.Errors) > 0 {
		status = 1
	}
	if len(res.Holes) > 0 && !allowHoles {
		status = 1
	}
	summary := fmt.Sprintf("%d accepted", res.Accepted)
	if n := len(res.Errors); n > 0 {
		summary += fmt.Sprintf(", %d rejected", n)
	}
	if n := len(res.Holes); n > 0 {
		summary += fmt.Sprintf(", %d with holes", n)
	}
	fmt.Println(summary)
	return status
}

func loadForQuery(path string) (*tt.Globals, int) {
	src, code := readFile(path)
	if code != 0 {
		return nil, code
	}
	g, res := tt.CheckFile(src)
	if g == nil {
		fmt.Println(res.Errors[0])
		return nil, 1
	}
	if len(res.Errors) > 0 {
		for _, err := range res.Errors {
			fmt.Println(err)
		}
		return nil, 1
	}
	return g, 0
}

func typeOf(path, name string) int {
	g, code := loadForQuery(path)
	if code != 0 {
		return code
	}
	gl, ok := g.Lookup(name)
	if !ok {
		fmt.Printf("Scope: the name %s is not defined\n", name)
		return 1
	}
	ty, err := g.GlobalType(gl)
	if err != nil {
		fmt.Println(err)
		return 1
	}
	fmt.Println(g.ShowValueIn(ty, 0, nil))
	return 0
}

func normalForm(path, name string) int {
	g, code := loadForQuery(path)
	if code != 0 {
		return code
	}
	gl, ok := g.Lookup(name)
	if !ok {
		fmt.Printf("Scope: the name %s is not defined\n", name)
		return 1
	}
	v, err := g.GlobalValue(gl)
	if err != nil {
		fmt.Println(err)
		return 1
	}
	fmt.Println(g.ShowValueIn(v, 0, nil))
	return 0
}
