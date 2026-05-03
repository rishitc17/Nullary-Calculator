/**
 * renderer.js — AST → Styled DOM Math Renderer
 *
 * Converts AST nodes into DOM elements that display formatted math.
 * No external libraries (MathJax/KaTeX) — pure vanilla DOM manipulation.
 *
 * Features:
 *   • Superscripts for powers
 *   • √ symbol for sqrt
 *   • η rendered with proper styling
 *   • Fractions with visual structure (numerator/denominator with bar)
 *   • Proper spacing and grouping
 *   • Implicit multiplication shown with thin space or ·
 */

// ─────────────────────────────────────────────────
// Utility: create a DOM element with class
// ─────────────────────────────────────────────────

function el(tag, className, text) {
    const node = document.createElement(tag);
    if (className) node.className = className;
    if (text !== undefined) node.textContent = text;
    return node;
}

// ─────────────────────────────────────────────────
// Main Renderer
// ─────────────────────────────────────────────────

/**
 * Render an AST node into a DOM element.
 * @param {object} node — AST node from parser.js
 * @returns {HTMLElement}
 */
function renderAST(node) {
    if (!node) return el('span', 'math-empty', '0');

    switch (node.type) {
        case 'number': {
            const wrap = el('span', 'math-number');
            if (node.imaginary) {
                const coeff = node.value;
                if (coeff === 1) {
                    wrap.appendChild(el('span', 'math-i', 'i'));
                } else if (coeff === -1) {
                    wrap.appendChild(el('span', 'math-neg', '\u2212'));
                    wrap.appendChild(el('span', 'math-i', 'i'));
                } else {
                    wrap.appendChild(el('span', 'math-coeff', formatNum(coeff)));
                    wrap.appendChild(el('span', 'math-i', 'i'));
                }
            } else {
                wrap.appendChild(el('span', 'math-coeff', formatNum(node.value)));
            }
            return wrap;
        }

        case 'eta':
            return el('span', 'math-eta', '\u03B7');

        case 'i':
            return el('span', 'math-i', 'i');

        case 'pi':
            return el('span', 'math-const', '\u03C0');

        case 'e_const':
            return el('span', 'math-const', 'e');

        case 'ans': {
            const wrap = el('span', 'math-ans');
            wrap.appendChild(el('span', 'math-ans-label', 'ans'));
            return wrap;
        }

        case 'unary': {
            const wrap = el('span', 'math-unary');
            if (node.op === '-') {
                wrap.appendChild(el('span', 'math-neg', '\u2212'));
            }
            wrap.appendChild(renderAST(node.operand));
            return wrap;
        }

        case 'binop': {
            // Division renders as a fraction
            if (node.op === '/') {
                return renderFraction(node.left, node.right);
            }
            // Multiplication renders with · or implicit
            if (node.op === '*' || node.op === '\u00B7') {
                return renderProduct(node.left, node.right);
            }
            // Addition and subtraction
            const wrap = el('span', 'math-binop');
            wrap.appendChild(renderAST(node.left));
            const opSpan = el('span', 'math-op', node.op === '-' ? ' \u2212 ' : ' + ');
            wrap.appendChild(opSpan);
            wrap.appendChild(renderAST(node.right));
            return wrap;
        }

        case 'power': {
            const wrap = el('span', 'math-power');
            wrap.appendChild(renderAST(node.base));
            const sup = el('sup', 'math-sup');
            sup.appendChild(renderAST(node.exponent));
            wrap.appendChild(sup);
            return wrap;
        }

        case 'func': {
            const wrap = el('span', 'math-func');
            // Function name
            const nameSpan = el('span', 'math-func-name');
            if (node.name === 'sqrt') {
                nameSpan.textContent = '\u221A';
                wrap.appendChild(nameSpan);
                // Wrap argument in special styling
                const argWrap = el('span', 'math-sqrt-arg');
                argWrap.appendChild(renderAST(node.arg));
                // If argument is simple (number or single token), no parens needed
                // Otherwise, show parens
                if (
                    node.arg.type === 'number' ||
                    node.arg.type === 'i' ||
                    node.arg.type === 'eta' ||
                    node.arg.type === 'pi' ||
                    node.arg.type === 'e_const' ||
                    node.arg.type === 'ans' ||
                    node.arg.type === 'paren'
                ) {
                    wrap.appendChild(argWrap);
                } else {
                    const open = el('span', 'math-paren', '(');
                    const close = el('span', 'math-paren', ')');
                    wrap.appendChild(open);
                    wrap.appendChild(argWrap);
                    wrap.appendChild(close);
                }
            } else {
                // abs or other functions
                nameSpan.textContent = node.name;
                wrap.appendChild(nameSpan);
                const open = el('span', 'math-paren', '(');
                const close = el('span', 'math-paren', ')');
                wrap.appendChild(open);
                wrap.appendChild(renderAST(node.arg));
                wrap.appendChild(close);
            }
            return wrap;
        }

        case 'paren': {
            const wrap = el('span', 'math-paren-group');
            wrap.appendChild(el('span', 'math-paren', '('));
            wrap.appendChild(renderAST(node.expr));
            wrap.appendChild(el('span', 'math-paren', ')'));
            return wrap;
        }

        default:
            return el('span', 'math-empty', '?');
    }
}

// ─────────────────────────────────────────────────
// Fraction Rendering
// ─────────────────────────────────────────────────

/**
 * Render a/b as a visual fraction with a horizontal bar.
 */
function renderFraction(numerator, denominator) {
    const wrap = el('span', 'math-fraction');

    const numWrap = el('span', 'math-numerator');
    numWrap.appendChild(renderAST(numerator));

    const bar = el('span', 'math-fraction-bar');

    const denWrap = el('span', 'math-denominator');
    denWrap.appendChild(renderAST(denominator));

    wrap.appendChild(numWrap);
    wrap.appendChild(bar);
    wrap.appendChild(denWrap);

    return wrap;
}

// ─────────────────────────────────────────────────
// Product Rendering (Multiplication)
// ─────────────────────────────────────────────────

/**
 * Render a * b with appropriate symbol.
 * Uses · for most cases, but hides for number × η, number × i, etc.
 */
function renderProduct(left, right) {
    const wrap = el('span', 'math-product');

    wrap.appendChild(renderAST(left));

    // Decide on the multiplication symbol
    const rightIsSimple =
        right.type === 'number' ||
        right.type === 'i' ||
        right.type === 'eta' ||
        right.type === 'pi' ||
        right.type === 'e_const';
    const leftIsSimple =
        left.type === 'number' ||
        left.type === 'i' ||
        left.type === 'eta' ||
        left.type === 'pi' ||
        left.type === 'e_const';

    // For simple juxtapositions (number followed by variable), use thin space
    if (
        (leftIsSimple && (right.type === 'eta' || right.type === 'i' || right.type === 'pi')) ||
        (rightIsSimple && (left.type === 'eta' || left.type === 'i' || left.type === 'pi'))
    ) {
        // Implicit multiplication — no visible operator
        // Just add a thin space for readability
        const space = el('span', 'math-implicit-mul', '\u2009');
        wrap.appendChild(space);
    } else {
        // Show · for other multiplications
        const dot = el('span', 'math-mul-op', ' \u00B7 ');
        wrap.appendChild(dot);
    }

    wrap.appendChild(renderAST(right));
    return wrap;
}

// ─────────────────────────────────────────────────
// Result Rendering
// ─────────────────────────────────────────────────

/**
 * Render a Nullary result as a styled DOM element.
 * @param {Nullary} result
 * @returns {HTMLElement}
 */
function renderResult(result) {
    if (Nullary.isUndefined(result)) {
        return el('span', 'result-undefined', 'undefined');
    }

    const wrap = el('span', 'result-value');
    wrap.innerHTML = result.toHTML();
    return wrap;
}

// ─────────────────────────────────────────────────
// Format number helper (reuse from engine or define locally)
// ─────────────────────────────────────────────────

function formatNum(n) {
    if (Number.isNaN(n)) return 'NaN';
    if (!Number.isFinite(n)) return n > 0 ? '\u221E' : '-\u221E';
    const rounded = Math.round(n * 1e10) / 1e10;
    if (Number.isInteger(rounded) && Math.abs(rounded) < 1e15) return String(rounded);
    const str = rounded.toString();
    if (str.includes('.') && str.split('.')[1].length > 8) {
        return rounded.toFixed(6).replace(/\.?0+$/, '');
    }
    return str;
}

if (typeof module !== 'undefined' && module.exports) {
    module.exports = { renderAST, renderResult };
}
