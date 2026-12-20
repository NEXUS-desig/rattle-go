package tt

import (
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// TokenKind enumerates lexical token kinds. AnTT's names are maximal runs of
// characters other than whitespace and the delimiters below, so most
// operators (→, λ, ×, ≡, ↦) arrive as Name tokens and are recognised by the
// parser by their exact spelling.
type TokenKind int

const (
	TName TokenKind = iota
	TNum
	TLParen
	TRParen
	TLBrace // {
	TRBrace // }
	TLBracket
	TRBracket
	TDot
	TComma
	TSemi
	TColon
	TEq
	TPipe
	TUnderscore
	TInstanceOpen  // ⦃
	TInstanceClose // ⦄
	THole          // ? or ?name
	TProbeOpen     // {!
	TProbeEnd      // !}
	TEOF
)

type Token struct {
	Kind TokenKind
	Text string // Name spelling; the digits for TNum; hole name for THole
	N    int
	Line int
	Col  int
}

func (t Token) String() string {
	switch t.Kind {
	case TName:
		return t.Text
	case TNum:
		return strconv.Itoa(t.N)
	case TEOF:
		return "<eof>"
	}
	return t.Text
}

// Lexer scans AnTT source into tokens. Indentation is preserved through each
// token's Line and Col.
type Lexer struct {
	src  string
	pos  int
	line int
	col  int
}

func NewLexer(src string) *Lexer {
	return &Lexer{src: src, line: 1, col: 1}
}

func isSpace(r rune) bool {
	return r == ' ' || r == '\t' || r == '\n' || r == '\r'
}

func isDelimiter(r rune) bool {
	switch r {
	case '(', ')', '{', '}', '.', ';', ',', '@', '"', '«', '»', '⦃', '⦄':
		return true
	}
	return false
}

// Lex returns all tokens of the source, ending with a TEOF token.
func (l *Lexer) Lex() ([]Token, error) {
	var toks []Token
	for {
		t, err := l.next()
		if err != nil {
			return nil, err
		}
		toks = append(toks, t)
		if t.Kind == TEOF {
			return toks, nil
		}
	}
}

func (l *Lexer) peek() rune {
	if l.pos >= len(l.src) {
		return 0
	}
	r, _ := utf8.DecodeRuneInString(l.src[l.pos:])
	return r
}

func (l *Lexer) peek2() rune {
	if l.pos >= len(l.src) {
		return 0
	}
	_, w := utf8.DecodeRuneInString(l.src[l.pos:])
	if l.pos+w >= len(l.src) {
		return 0
	}
	r, _ := utf8.DecodeRuneInString(l.src[l.pos+w:])
	return r
}

func (l *Lexer) advance() rune {
	r, w := utf8.DecodeRuneInString(l.src[l.pos:])
	l.pos += w
	if r == '\n' {
		l.line++
		l.col = 1
	} else {
		l.col++
	}
	return r
}

func (l *Lexer) skipSpaceAndComments() error {
	for {
		for l.pos < len(l.src) && isSpace(l.peek()) {
			l.advance()
		}
		if strings.HasPrefix(l.src[l.pos:], "--") {
			for l.pos < len(l.src) && l.peek() != '\n' {
				l.advance()
			}
			continue
		}
		if strings.HasPrefix(l.src[l.pos:], "{-") {
			depth := 0
			for l.pos < len(l.src) {
				if strings.HasPrefix(l.src[l.pos:], "{-") {
					depth++
					l.advance()
					l.advance()
					continue
				}
				if strings.HasPrefix(l.src[l.pos:], "-}") {
					depth--
					l.advance()
					l.advance()
					if depth == 0 {
						break
					}
					continue
				}
				l.advance()
			}
			if depth != 0 {
				return fmt.Errorf("unterminated block comment")
			}
			continue
		}
		return nil
	}
}

func (l *Lexer) next() (Token, error) {
	if err := l.skipSpaceAndComments(); err != nil {
		return Token{}, err
	}
	if l.pos >= len(l.src) {
		return Token{Kind: TEOF, Line: l.line, Col: l.col}, nil
	}
	startLine, startCol := l.line, l.col
	r := l.peek()
	switch r {
	case '(':
		l.advance()
		return Token{Kind: TLParen, Text: "(", Line: startLine, Col: startCol}, nil
	case ')':
		l.advance()
		return Token{Kind: TRParen, Text: ")", Line: startLine, Col: startCol}, nil
	case '{':
		l.advance()
		if l.peek() == '!' {
			l.advance()
			return Token{Kind: TProbeOpen, Text: "{!", Line: startLine, Col: startCol}, nil
		}
		return Token{Kind: TLBrace, Text: "{", Line: startLine, Col: startCol}, nil
	case '}':
		l.advance()
		return Token{Kind: TRBrace, Text: "}", Line: startLine, Col: startCol}, nil
	case '⦃':
		l.advance()
		return Token{Kind: TInstanceOpen, Text: "⦃", Line: startLine, Col: startCol}, nil
	case '⦄':
		l.advance()
		return Token{Kind: TInstanceClose, Text: "⦄", Line: startLine, Col: startCol}, nil
	case '[':
		// '[' alone is not a name; inside a word it is.
		l.advance()
		return Token{Kind: TLBracket, Text: "[", Line: startLine, Col: startCol}, nil
	case ']':
		l.advance()
		return Token{Kind: TRBracket, Text: "]", Line: startLine, Col: startCol}, nil
	case '.':
		l.advance()
		return Token{Kind: TDot, Text: ".", Line: startLine, Col: startCol}, nil
	case ',':
		l.advance()
		return Token{Kind: TComma, Text: ",", Line: startLine, Col: startCol}, nil
	case ';':
		l.advance()
		return Token{Kind: TSemi, Text: ";", Line: startLine, Col: startCol}, nil
	case '@':
		l.advance()
		return Token{Kind: TName, Text: "@", Line: startLine, Col: startCol}, nil
	case '«':
		// Escaped name: consume until ».
		l.advance()
		var sb strings.Builder
		for l.pos < len(l.src) && l.peek() != '»' {
			sb.WriteRune(l.advance())
		}
		if l.peek() == '»' {
			l.advance()
		}
		return Token{Kind: TName, Text: sb.String(), Line: startLine, Col: startCol}, nil
	case '!':
		l.advance()
		if l.peek() == '}' {
			l.advance()
			return Token{Kind: TProbeEnd, Text: "!}", Line: startLine, Col: startCol}, nil
		}
		return Token{Kind: TName, Text: "!", Line: startLine, Col: startCol}, nil
	}

	// Maximal run of name characters.
	var sb strings.Builder
	for l.pos < len(l.src) {
		c := l.peek()
		if isSpace(c) || isDelimiter(c) || c == '[' || c == ']' {
			break
		}
		sb.WriteRune(l.advance())
	}
	word := sb.String()
	if word == "" {
		return Token{}, fmt.Errorf("line %d:%d: unexpected character %q", startLine, startCol, string(r))
	}
	// A numeral takes its meaning where it stands; scan its forms.
	if n, ok := parseNumeral(word); ok {
		return Token{Kind: TNum, Text: word, N: n, Line: startLine, Col: startCol}, nil
	}
	switch word {
	case "_":
		return Token{Kind: TUnderscore, Text: word, Line: startLine, Col: startCol}, nil
	case ":":
		return Token{Kind: TColon, Text: word, Line: startLine, Col: startCol}, nil
	case "=":
		return Token{Kind: TEq, Text: word, Line: startLine, Col: startCol}, nil
	case "|":
		return Token{Kind: TPipe, Text: word, Line: startLine, Col: startCol}, nil
	case "?":
		return Token{Kind: THole, Text: "", Line: startLine, Col: startCol}, nil
	}
	if strings.HasPrefix(word, "?") {
		return Token{Kind: THole, Text: strings.TrimPrefix(word, "?"), Line: startLine, Col: startCol}, nil
	}
	return Token{Kind: TName, Text: word, Line: startLine, Col: startCol}, nil
}

// parseNumeral parses decimal, 0x, 0o, 0b numerals with single underscores
// between digits. A byte literal b'a' is read as its code point.
func parseNumeral(w string) (int, bool) {
	if w == "" {
		return 0, false
	}
	if len(w) > 3 && strings.HasPrefix(w, "b'") && strings.HasSuffix(w, "'") {
		r, _ := utf8.DecodeRuneInString(w[2:])
		return int(r), true
	}
	base := 10
	s := w
	if len(s) > 2 && s[0] == '0' {
		switch s[1] {
		case 'x', 'X':
			base, s = 16, s[2:]
		case 'o', 'O':
			base, s = 8, s[2:]
		case 'b', 'B':
			base, s = 2, s[2:]
		}
	}
	if s == "" {
		return 0, false
	}
	prevUnderscore := true
	for _, c := range s {
		if c == '_' {
			if prevUnderscore {
				return 0, false
			}
			prevUnderscore = true
			continue
		}
		prevUnderscore = false
		var ok bool
		switch base {
		case 10:
			ok = c >= '0' && c <= '9'
		case 16:
			ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
		case 8:
			ok = c >= '0' && c <= '7'
		case 2:
			ok = c == '0' || c == '1'
		}
		if !ok {
			return 0, false
		}
	}
	if prevUnderscore {
		return 0, false
	}
	clean := strings.ReplaceAll(s, "_", "")
	n, err := strconv.ParseInt(clean, base, 64)
	if err != nil {
		return 0, false
	}
	return int(n), true
}
