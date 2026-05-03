/**
 * parser.js — Tokenizer + Recursive-Descent Parser for the Nullary Calculator
 *
 * Converts a raw input string into an Abstract Syntax Tree (AST).
 * Handles:
 *   • Numbers (integer, decimal, negative)
 *   • Keywords: eta (η), i, pi (π), e, ans, sqrt, abs
 *   • Operators: +, -, *, /, ^
 *   • Implicit multiplication (e.g. 3eta, 2pi, (a)(b))
 *   • Parentheses, function calls
 */

// ─────────────────────────────────────────────────
// Token Types
// ─────────────────────────────────────────────────

const TokenType = {
    NUMBER: 'NUMBER',
    IDENT: 'IDENT',
    OP: 'OP',
    LPAREN: 'LPAREN',
    RPAREN: 'RPAREN',
    COMMA: 'COMMA',
    EOF: 'EOF',
};

// Known identifiers
const KEYWORDS = {
    eta: 'eta',
    i: 'i',
    pi: 'pi',
    e: 'e_const',
    ans: 'ans',
    sqrt: 'func_sqrt',
    abs: 'func_abs',
};

// ─────────────────────────────────────────────────
// Tokenizer
// ─────────────────────────────────────────────────

/**
 * Convert a string into an array of tokens.
 * @param {string} input
 * @returns {Array<{type, value, raw}>}
 */
function tokenize(input) {
    const tokens = [];
    let pos = 0;

    while (pos < input.length) {
        const ch = input[pos];

        // Skip whitespace
        if (/\s/.test(ch)) {
            pos++;
            continue;
        }

        // Number (integer or decimal)
        if (/[0-9]/.test(ch) || (ch === '.' && pos + 1 < input.length && /[0-9]/.test(input[pos + 1]))) {
            let numStr = '';
            while (pos < input.length && /[0-9]/.test(input[pos])) {
                numStr += input[pos++];
            }
            if (pos < input.length && input[pos] === '.') {
                numStr += input[pos++];
                while (pos < input.length && /[0-9]/.test(input[pos])) {
                    numStr += input[pos++];
                }
            }
            tokens.push({ type: TokenType.NUMBER, value: parseFloat(numStr), raw: numStr });
            continue;
        }

        // Identifier (alpha or underscore)
        if (/[a-zA-Z_]/.test(ch)) {
            let ident = '';
            while (pos < input.length && /[a-zA-Z_0-9]/.test(input[pos])) {
                ident += input[pos++];
            }
            tokens.push({ type: TokenType.IDENT, value: ident, raw: ident });
            continue;
        }

        // Operators
        if ('+-*/^'.includes(ch)) {
            tokens.push({ type: TokenType.OP, value: ch, raw: ch });
            pos++;
            continue;
        }

        // Special dot operator (cdot)
        if (ch === '\u00B7') {
            tokens.push({ type: TokenType.OP, value: '\u00B7', raw: ch });
            pos++;
            continue;
        }

        // Parentheses
        if (ch === '(') {
            tokens.push({ type: TokenType.LPAREN, value: '(', raw: '(' });
            pos++;
            continue;
        }
        if (ch === ')') {
            tokens.push({ type: TokenType.RPAREN, value: ')', raw: ')' });
            pos++;
            continue;
        }

        // Comma
        if (ch === ',') {
            tokens.push({ type: TokenType.COMMA, value: ',', raw: ',' });
            pos++;
            continue;
        }

        // Unknown character — skip
        pos++;
    }

    tokens.push({ type: TokenType.EOF, value: null, raw: '' });
    return tokens;
}

// ─────────────────────────────────────────────────
// Parser
// ─────────────────────────────────────────────────

class Parser {
    constructor(tokens) {
        this.tokens = tokens;
        this.pos = 0;
    }

    peek() {
        return this.tokens[this.pos];
    }
    advance() {
        return this.tokens[this.pos++];
    }
    expect(type, value) {
        const tok = this.peek();
        if (tok.type !== type || (value !== undefined && tok.value !== value)) {
            throw new Error(`Expected ${type} '${value}' but got '${tok.type}' '${tok.value}' at token ${this.pos}`);
        }
        return this.advance();
    }

    atEnd() {
        return this.peek().type === TokenType.EOF;
    }

    // ── Precedence levels (low to high) ──
    // 1. Addition / Subtraction
    // 2. Multiplication / Division (explicit and implicit)
    // 3. Unary +/-
    // 4. Exponentiation (right-associative)
    // 5. Atom (number, ident, func, paren)

    parse() {
        const ast = this.parseAddSub();
        return ast;
    }

    // Addition / Subtraction
    parseAddSub() {
        let left = this.parseMulDiv();

        while (
            !this.atEnd() &&
            this.peek().type === TokenType.OP &&
            (this.peek().value === '+' || this.peek().value === '-')
        ) {
            const op = this.advance().value;
            const right = this.parseMulDiv();
            left = { type: 'binop', op, left, right };
        }

        return left;
    }

    // Multiplication / Division (explicit * / and implicit)
    parseMulDiv() {
        let left = this.parseUnary();

        // Loop: check for explicit ops and implicit multiplication alternately
        while (true) {
            // Check for explicit * or /
            if (
                !this.atEnd() &&
                this.peek().type === TokenType.OP &&
                (this.peek().value === '*' || this.peek().value === '/' || this.peek().value === '\u00B7')
            ) {
                const op = this.advance().value;
                const right = this.parseUnary();
                left = { type: 'binop', op, left, right };
                continue;
            }

            // Check for implicit multiplication
            if (!this.atEnd() && this.canStartImplicitMul()) {
                const right = this.parseUnary();
                left = { type: 'binop', op: '*', left, right };
                continue;
            }

            break;
        }

        return left;
    }

    /**
     * Can the next token start an implicit multiplication?
     * This checks if the current state supports juxtaposition (e.g. 3eta, 2pi).
     */
    canStartImplicitMul() {
        const next = this.peek();
        if (next.type === TokenType.NUMBER) return true;
        if (next.type === TokenType.IDENT) return true;
        if (next.type === TokenType.LPAREN) return true;
        return false;
    }

    // Unary +/-
    parseUnary() {
        if (
            !this.atEnd() &&
            this.peek().type === TokenType.OP &&
            (this.peek().value === '+' || this.peek().value === '-')
        ) {
            const op = this.advance().value;
            const operand = this.parseUnary(); // right-associative for unary
            return { type: 'unary', op, operand };
        }
        return this.parsePower();
    }

    // Exponentiation (right-associative)
    parsePower() {
        let base = this.parseAtom();

        if (!this.atEnd() && this.peek().type === TokenType.OP && this.peek().value === '^') {
            this.advance(); // consume ^
            const exp = this.parsePower(); // right-associative: recurse into parsePower
            return { type: 'power', base, exponent: exp };
        }

        return base;
    }

    // Atom: number, identifier, function call, parenthesized expression
    parseAtom() {
        const tok = this.peek();

        // Number
        if (tok.type === TokenType.NUMBER) {
            this.advance();
            // Check if followed by 'i' (e.g. 3i)
            if (!this.atEnd() && this.peek().type === TokenType.IDENT && this.peek().value === 'i') {
                this.advance(); // consume 'i'
                return { type: 'number', value: tok.value, imaginary: true };
            }
            return { type: 'number', value: tok.value, imaginary: false };
        }

        // Identifier
        if (tok.type === TokenType.IDENT) {
            const ident = tok.value.toLowerCase();
            this.advance();

            // Function call: sqrt(...), abs(...)
            if (ident === 'sqrt' || ident === 'abs') {
                this.expect(TokenType.LPAREN);
                const arg = this.parseAddSub();
                this.expect(TokenType.RPAREN);
                return { type: 'func', name: ident, arg };
            }

            // Keywords
            if (ident === 'eta') return { type: 'eta' };
            if (ident === 'i') return { type: 'i' };
            if (ident === 'pi') return { type: 'pi' };
            if (ident === 'e') return { type: 'e_const' };
            if (ident === 'ans') return { type: 'ans' };

            // Unknown identifier — treat as 0
            return { type: 'number', value: 0, imaginary: false };
        }

        // Parenthesized expression
        if (tok.type === TokenType.LPAREN) {
            this.advance(); // consume (
            const expr = this.parseAddSub();
            this.expect(TokenType.RPAREN);
            return { type: 'paren', expr };
        }

        // Unexpected token
        this.advance();
        return { type: 'number', value: 0, imaginary: false };
    }
}

// ─────────────────────────────────────────────────
// Public API
// ─────────────────────────────────────────────────

/**
 * Parse an input string into an AST.
 * @param {string} input
 * @returns {object} AST node
 */
function parse(input) {
    const tokens = tokenize(input);
    const parser = new Parser(tokens);
    return parser.parse();
}

// ─────────────────────────────────────────────────
// Live Token Preview (for UI highlighting)
// ─────────────────────────────────────────────────

/**
 * Convert input string into styled token spans for live preview.
 * This is used by the UI to render the input bar in real-time.
 */
function tokenizeForPreview(input) {
    const tokens = tokenize(input);
    const spans = [];

    for (const tok of tokens) {
        if (tok.type === TokenType.EOF) break;

        const cls = getTokenClass(tok);
        const display = getTokenDisplay(tok);
        spans.push({ text: tok.raw, display, cls });
    }

    return spans;
}

function getTokenClass(tok) {
    switch (tok.type) {
        case TokenType.NUMBER:
            return 'tok-number';
        case TokenType.IDENT:
            const v = tok.value.toLowerCase();
            if (v === 'eta') return 'tok-eta';
            if (v === 'i') return 'tok-i';
            if (v === 'pi') return 'tok-pi';
            if (v === 'e') return 'tok-e';
            if (v === 'ans') return 'tok-ans';
            if (v === 'sqrt' || v === 'abs') return 'tok-func';
            return 'tok-ident';
        case TokenType.OP:
            return 'tok-op';
        case TokenType.LPAREN:
        case TokenType.RPAREN:
            return 'tok-paren';
        case TokenType.COMMA:
            return 'tok-comma';
        default:
            return '';
    }
}

function getTokenDisplay(tok) {
    const v = tok.value;
    if (tok.type === TokenType.IDENT) {
        const vl = v.toLowerCase();
        if (vl === 'eta') return '\u03B7';
        if (vl === 'pi') return '\u03C0';
        if (vl === 'sqrt') return '\u221A';
    }
    return tok.raw;
}

if (typeof module !== 'undefined' && module.exports) {
    module.exports = { parse, tokenize, tokenizeForPreview, Parser, TokenType };
}
