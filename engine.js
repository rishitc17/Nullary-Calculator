/**
 * engine.js — Nullary Number System Evaluation Engine
 *
 * Implements the Nullary system from the formal paper by Rishit Choudhary.
 * Numbers have the form: a + bi + cη + diη  where η = 1/0.
 *
 * Key axioms encoded here:
 *   Axiom 1.1  η · 0 = 1
 *   Axiom 1.2  0/0 = 0η = 1 (symbolic)
 *   Axiom 1.3  x/(y/z) = x·(z/y), (x/y)/z = x/(y·z)
 *   Axiom 1.4  + is associative and commutative
 *   Axiom 1.5  × is associative (Θ\{0,η}) and commutative
 *   Axiom 1.6  xη + 1 = xη  (1 is additive identity for η terms)
 *   Axiom 1.7  xη · 1 = xη  (1 is multiplicative identity)
 *   Axiom 1.8  x(y+z) = xy+xz  (y,z ≠ 0, limited distributivity)
 *   Axiom 1.9  xη · 0 = x  (nullary into zero)
 *   Axiom 1.10 xη/y = (x/y)η   (x ≠ 0)
 *   Axiom 1.11 0η/y = 1/y
 *   Axiom 1.12 xη / yη = x/y
 *   Axiom 1.13 x^η = undefined
 *   Axiom 1.14 0^0 = 1
 *   Axiom 1.15 η^k = η  (k ∈ ℤ⁺)
 *   Axiom 1.16 η^0 = 1
 */

// ─────────────────────────────────────────────────
// Nullary Number Class
// ─────────────────────────────────────────────────

class Nullary {
    /**
     * Construct a Nullary number  a + b·i + c·η + d·i·η
     * @param {number} re   – real coefficient
     * @param {number} im   – imaginary coefficient
     * @param {number} eta  – η coefficient
     * @param {number} iEta – i·η coefficient
     */
    constructor(re = 0, im = 0, eta = 0, iEta = 0) {
        this.re = re;
        this.im = im;
        this.eta = eta;
        this.iEta = iEta;
    }

    // ── Predicates ────────────────────────────────

    isZero() {
        return this.re === 0 && this.im === 0 && this.eta === 0 && this.iEta === 0;
    }
    isOne() {
        return this.re === 1 && this.im === 0 && this.eta === 0 && this.iEta === 0;
    }
    hasEta() {
        return this.eta !== 0 || this.iEta !== 0;
    }
    isPureComplex() {
        return this.eta === 0 && this.iEta === 0;
    }
    isPureReal() {
        return this.im === 0 && this.eta === 0 && this.iEta === 0;
    }
    isPureEta() {
        return this.re === 0 && this.im === 0 && (this.eta !== 0 || this.iEta !== 0);
    }

    /**
     * Is this number exactly η  (0 + 0i + 1η + 0iη)?
     */
    isEta() {
        return this.re === 0 && this.im === 0 && this.eta === 1 && this.iEta === 0;
    }

    /**
     * Is this number exactly i·η  (0 + 0i + 0η + 1iη)?
     */
    isIEta() {
        return this.re === 0 && this.im === 0 && this.eta === 0 && this.iEta === 1;
    }

    clone() {
        return new Nullary(this.re, this.im, this.eta, this.iEta);
    }

    // ── Static constructors ───────────────────────

    static ZERO = new Nullary(0, 0, 0, 0);
    static ONE = new Nullary(1, 0, 0, 0);
    static I = new Nullary(0, 1, 0, 0);
    static ETA = new Nullary(0, 0, 1, 0);
    static I_ETA = new Nullary(0, 0, 0, 1);

    static fromComplex(re, im = 0) {
        return new Nullary(re, im, 0, 0);
    }
    static fromEta(c, d = 0) {
        return new Nullary(0, 0, c, d);
    }

    /** Sentinel value for "undefined" results */
    static UNDEFINED = new Nullary(NaN, NaN, NaN, NaN);
    static isUndefined(n) {
        return n instanceof Nullary && Number.isNaN(n.re);
    }

    // ── Addition ──────────────────────────────────
    /**
     * Addition in Θ.
     *   • Pure η terms add via Theorem 4.1: (xη)+(yη) = (x+y)η
     *   • Axiom 9: xη + 1 = xη   (1 is additive identity for η terms)
     *   • When η terms cancel to 0η, that equals 1 (Axiom 2)
     */
    add(other) {
        // Addition in Θ is component-wise:
        //   (a₁+b₁i+c₁η+d₁iη) + (a₂+b₂i+c₂η+d₂iη)
        //   = (a₁+a₂) + (b₁+b₂)i + (c₁+c₂)η + (d₁+d₂)iη
        //
        // Note: Axiom 6 (xη + 1 = xη) is a derived algebraic identity,
        // NOT a computational simplification rule. Applying it during
        // addition corrupts the (C, N·η) decomposition and breaks
        // multiplication. All four components must be preserved.

        const hadEta = this.hasEta() || other.hasEta();

        const re = this.re + other.re;
        const im = this.im + other.im;
        const eta = this.eta + other.eta;
        const iEta = this.iEta + other.iEta;

        // When η terms cancel completely → 0η = 1  (Axiom 2 / Theorem 4.2)
        if (hadEta && eta === 0 && iEta === 0) {
            return new Nullary(re + 1, im, 0, 0);
        }

        return new Nullary(re, im, eta, iEta);
    }

    // ── Subtraction ───────────────────────────────
    sub(other) {
        return this.add(other.neg());
    }

    neg() {
        return new Nullary(-this.re, -this.im, -this.eta, -this.iEta);
    }

    // ── Multiplication ────────────────────────────
    /**
     * Multiplication in Θ.
     *
     * Decompose each operand as:  C + N·η
     * where C = re + im·i  (complex part)
     *       N = eta + iEta·i  (nullary coefficient)
     *
     * Product = C1·C2 + (C1·N2 + N1·C2 + N1·N2)·η
     *
     * Special cases:
     *   • Axiom 7:  η · 0 = 0 · η = 1
     *   • Axiom 11: xη · 0 = x
     *   • Theorem 4.3: (xη)(yη) = (xy)η  (idempotence of η² = η)
     */
    mul(other) {
        // ── η · 0 = 1  and  xη · 0 = x ──
        if (other.isZero()) {
            if (this.hasEta()) {
                // xη · 0 = x  →  η coefficients become the complex result
                return new Nullary(this.eta, this.iEta, 0, 0);
            }
            return Nullary.ZERO;
        }
        if (this.isZero()) {
            if (other.hasEta()) {
                // 0 · yη = y  (by commutativity)
                return new Nullary(other.eta, other.iEta, 0, 0);
            }
            return Nullary.ZERO;
        }

        // ── Pure complex × Pure complex → standard complex multiplication ──
        if (this.isPureComplex() && other.isPureComplex()) {
            return new Nullary(this.re * other.re - this.im * other.im, this.re * other.im + this.im * other.re, 0, 0);
        }

        // ── General case using C + N·η decomposition ──
        // Complex parts: C1 = (a1 + b1·i), C2 = (a2 + b2·i)
        // η coefficients: N1 = (c1 + d1·i), N2 = (c2 + d2·i)

        const c1Re = this.re,
            c1Im = this.im;
        const n1Re = this.eta,
            n1Im = this.iEta;
        const c2Re = other.re,
            c2Im = other.im;
        const n2Re = other.eta,
            n2Im = other.iEta;

        // C1 · C2  (standard complex multiplication)
        const resRe = c1Re * c2Re - c1Im * c2Im;
        const resIm = c1Re * c2Im + c1Im * c2Re;

        // C1 · N2  (complex mult, gives η part)
        const cnRe = c1Re * n2Re - c1Im * n2Im;
        const cnIm = c1Re * n2Im + c1Im * n2Re;

        // N1 · C2  (complex mult, gives η part)
        const ncRe = n1Re * c2Re - n1Im * c2Im;
        const ncIm = n1Re * c2Im + n1Im * c2Re;

        // N1 · N2  (complex mult of η-coefficients, gives η part)
        // Uses (xη)(yη) = (xy)η by Theorem 4.3 / idempotence
        const nnRe = n1Re * n2Re - n1Im * n2Im;
        const nnIm = n1Re * n2Im + n1Im * n2Re;

        const totalEtaRe = cnRe + ncRe + nnRe;
        const totalEtaIm = cnIm + ncIm + nnIm;

        return new Nullary(resRe, resIm, totalEtaRe, totalEtaIm);
    }

    // ── Division ──────────────────────────────────
    /**
     * Division in Θ  (x / y).
     *
     * Rules from the paper:
     *   • Definition 1.4:  x/0 = xη   (∀ x ∈ ℂ)
     *   • Definition 1.7:  if y ∉ {0,η} → solve z·y = x
     *   • Definition 1.7:  if y = η, x ≠ η → x/η = 0
     *   • Axiom 2:         0/0 = 0η = 1  (symbolic)
     *   • Theorem 4.5:     x/η = 0  (∀ x ≠ η)
     *   • Theorem 4.6:     η/η = 1
     *   • Theorem 4.7:     η/0 = η
     *   • Theorem 4.8:     0/η = 0
     *   • Theorem 4.9:     x/(0η) = x
     *   • Theorem 4.10:    x/(yη) = 0  (y ≠ 0)
     *   • Theorem 4.11:    0η/0 = η
     *   • Axiom 12:        xη/y = (x/y)η   (x ≠ 0)
     *   • Axiom 13:        0η/y = 1/y
     *   • Axiom 14:        xη / yη = x/y
     */
    div(other) {
        // ── Division by zero: x / 0 = xη ──
        if (other.isZero()) {
            // 0/0 = 1 (symbolic, Axiom 2)
            if (this.isZero()) return Nullary.ONE;

            // x/0 = xη  — convert x to its η form
            // a + bi + cη + diη  divided by 0  becomes  (a+c)η + (b+d)iη
            // Because: a/0 = aη, cη/0 = cη (Thm 4.11), etc.
            return new Nullary(0, 0, this.re + this.eta, this.im + this.iEta);
        }

        // ── η/η = 1 ──
        if (this.isEta() && other.isEta()) return Nullary.ONE;

        // ── Special theorems for division involving i and η ──
        // Theorem 4.14: i/η = 0
        if (this.isIEta() === false && this.isPureComplex() && this.re === 0 && this.im === 1 && other.isPureEta()) {
            return Nullary.ZERO;
        }

        // ── Pure η numerator / pure complex denominator ──
        if (this.isPureEta() && other.isPureComplex()) {
            const xRe = this.eta,
                xIm = this.iEta;
            const yRe = other.re,
                yIm = other.im;

            // Theorem 4.13: η/i = η  (via fraction manipulation Axiom 3)
            // Theorem 4.15: xη/i = xη  (via fraction manipulation Axiom 3)
            // These override Axiom 12 for the case y = i
            if (yRe === 0 && yIm === 1) {
                // xη / i = xη  (Theorem 4.15)
                return this.clone();
            }
            if (yRe === 0 && yIm === -1) {
                // xη / (-i) = xη  (by commutativity and fraction manipulation)
                return this.clone();
            }

            // Axiom 12: xη/y = (x/y)η  for x ≠ 0
            if (xRe !== 0 || xIm !== 0) {
                const denom = yRe * yRe + yIm * yIm;
                if (denom === 0) return Nullary.UNDEFINED;
                return new Nullary(0, 0, (xRe * yRe + xIm * yIm) / denom, (xIm * yRe - xRe * yIm) / denom);
            }

            // 0η / y = 1/y  (Axiom 13)
            const denom = yRe * yRe + yIm * yIm;
            if (denom === 0) return Nullary.UNDEFINED;
            return new Nullary(yRe / denom, -yIm / denom, 0, 0);
        }

        // ── Pure complex numerator / pure η denominator ──
        if (this.isPureComplex() && other.isPureEta()) {
            // Theorem 4.5: x/η = 0  (x ≠ η, and since this is pure complex, it's never η)
            // Theorem 4.10: x/(yη) = 0  (y ≠ 0)
            return Nullary.ZERO;
        }

        // ── xη / yη = x/y  (Axiom 14) ──
        if (this.isPureEta() && other.isPureEta()) {
            const xRe = this.eta,
                xIm = this.iEta;
            const yRe = other.eta,
                yIm = other.iEta;

            const denom = yRe * yRe + yIm * yIm;
            if (denom === 0) {
                // yη part is 0η, so we're dividing by 0η = 1
                // x/(0η) = x  (Theorem 4.9)
                return new Nullary(xRe, xIm, 0, 0);
            }
            return new Nullary((xRe * yRe + xIm * yIm) / denom, (xIm * yRe - xRe * yIm) / denom, 0, 0);
        }

        // ── General case: both have mixed components ──
        // If the denominator has η components, the complex part of the denominator
        // determines most behavior.
        if (other.hasEta()) {
            // The dominant behavior: if denominator has η component, result tends toward 0
            // or follows x/(yη) = 0 pattern for the non-η part of numerator
            // and xη/yη = x/y for the η part of numerator

            let resultRe = 0,
                resultIm = 0;

            // If numerator has η parts, xη / (yη part + complex) ...
            // This is the most complex case. We approximate:
            // If denominator has η components with nonzero coefficient:
            if (other.eta !== 0 || other.iEta !== 0) {
                if (this.isPureComplex()) {
                    return Nullary.ZERO; // x / (anything with η) ≈ 0
                }
                if (this.isPureEta()) {
                    // xη / yη = x/y  (where y is the η coefficient of other)
                    // But other might also have complex part...
                    // Simplification: treat denominator's η part as dominant
                    return this.div(new Nullary(0, 0, other.eta, other.iEta));
                }
                // Mixed case: approximate
                // η-part of numerator / η-part of denominator = ratio
                // complex-part of numerator / η-part of denominator ≈ 0
                const xRe = this.eta,
                    xIm = this.iEta;
                const yRe = other.eta,
                    yIm = other.iEta;
                const denom = yRe * yRe + yIm * yIm;
                if (denom === 0) {
                    // other's η part is 0η = 1, treat as dividing by 1
                    return this.clone();
                }
                resultRe = (xRe * yRe + xIm * yIm) / denom;
                resultIm = (xIm * yRe - xRe * yIm) / denom;
                return new Nullary(resultRe, resultIm, 0, 0);
            }
        }

        // ── Denominator is pure complex (no η), numerator is mixed ──
        // (a + bi + cη + diη) / (e + fi)
        // = (a + bi)/(e + fi) + (cη + diη)/(e + fi)
        // = (a + bi)/(e + fi) + (c+di)η/(e+fi)
        // = (a + bi)/(e + fi) + ((c+di)/(e+fi))η  (Axiom 12)
        const cRe = this.re,
            cIm = this.im;
        const eRe = other.re,
            eIm = other.im;
        const denom = eRe * eRe + eIm * eIm;

        if (denom === 0) {
            // Shouldn't reach here (handled above), but safety
            return Nullary.UNDEFINED;
        }

        const resRe = (cRe * eRe + cIm * eIm) / denom;
        const resIm = (cIm * eRe - cRe * eIm) / denom;

        if (this.hasEta()) {
            const nRe = this.eta,
                nIm = this.iEta;
            const etaRe = (nRe * eRe + nIm * eIm) / denom;
            const etaIm = (nIm * eRe - nRe * eIm) / denom;
            return new Nullary(resRe, resIm, etaRe, etaIm);
        }

        return new Nullary(resRe, resIm, 0, 0);
    }

    // ── Power ─────────────────────────────────────
    /**
     * Exponentiation.
     *   • Axiom 15: x^η = undefined
     *   • Axiom 16: 0^0 = 1
     *   • Axiom 17: η^k = η  (k ∈ ℤ⁺)
     *   • Axiom 18: η^0 = 1
     *   • Theorem 4.12: (xη)^y = x^y · η
     */
    pow(other) {
        // x^η = undefined  (Axiom 15)
        if (other.isEta() || other.hasEta()) {
            return Nullary.UNDEFINED;
        }

        // ── Base is η ──
        if (this.isEta()) {
            // η^0 = 1
            if (other.isZero()) return Nullary.ONE;

            // η^k = η for positive integer k
            if (other.isPureReal() && other.re > 0 && Number.isInteger(other.re)) {
                return Nullary.ETA;
            }

            // Negative integer: η^(-k) = 1/η^k = 1/η = 0 (Thm 4.5)
            if (other.isPureReal() && other.re < 0 && Number.isInteger(other.re)) {
                return Nullary.ZERO;
            }

            return Nullary.UNDEFINED;
        }

        // ── Base is pure η (cη + diη) ──
        if (this.isPureEta()) {
            // (xη)^y = x^y · η  (Theorem 4.12)
            if (other.isZero()) return Nullary.ONE;

            // x = this.eta + this.iEta · i
            const xRe = this.eta,
                xIm = this.iEta;
            const eRe = other.re,
                eIm = other.im;

            // x^y where x is complex and y is complex
            const xMag = Math.sqrt(xRe * xRe + xIm * xIm);
            const xArg = Math.atan2(xIm, xRe);

            if (xMag === 0) {
                // 0η ^ y. Since 0η = 1, this is 1^y = 1
                return Nullary.ONE;
            }

            // (r·e^(iθ))^y = r^y · e^(iθy)
            // r^y = e^(y·ln(r))
            // If y is real: straightforward
            if (eIm === 0) {
                const newMag = Math.pow(xMag, eRe);
                const newArg = xArg * eRe;
                return new Nullary(0, 0, newMag * Math.cos(newArg), newMag * Math.sin(newArg));
            }

            // Complex exponent — use polar form
            // r^(a+bi) = e^((a+bi)·ln(r)) = e^(a·ln(r)) · e^(bi·ln(r))
            //           = r^a · (cos(b·ln(r)) + i·sin(b·ln(r)))
            const lnR = Math.log(xMag);
            const magResult = Math.exp(eRe * lnR - eIm * xArg);
            const argResult = eIm * lnR + eRe * xArg;

            return new Nullary(0, 0, magResult * Math.cos(argResult), magResult * Math.sin(argResult));
        }

        // ── 0^0 = 1 ──
        if (this.isZero() && other.isZero()) return Nullary.ONE;

        // ── 0^k = 0 for k > 0 ──
        if (this.isZero() && other.isPureReal() && other.re > 0) return Nullary.ZERO;

        // ── Pure complex ^ Pure complex ──
        if (this.isPureComplex() && other.isPureComplex()) {
            return Nullary._complexPow(this.re, this.im, other.re, other.im);
        }

        // ── Mixed base with η components ──
        // For a general base like (a + cη), exponentiation is not well-defined in the paper.
        // If exponent is a positive integer, expand using multiplication.
        if (other.isPureReal() && other.re > 0 && Number.isInteger(other.re)) {
            let result = Nullary.ONE;
            for (let i = 0; i < other.re; i++) {
                result = result.mul(this);
            }
            return result;
        }

        // Negative integer exponent
        if (other.isPureReal() && other.re < 0 && Number.isInteger(other.re)) {
            let result = Nullary.ONE;
            for (let i = 0; i < -other.re; i++) {
                result = result.mul(this);
            }
            return Nullary.ONE.div(result);
        }

        return Nullary.UNDEFINED;
    }

    /**
     * Complex power: (a + bi)^(c + di)
     */
    static _complexPow(a, b, c, d) {
        // (a+bi) = r·e^(iθ)
        const r = Math.sqrt(a * a + b * b);
        const theta = Math.atan2(b, a);

        if (r === 0) {
            // 0^positive = 0
            if (c > 0) return Nullary.ZERO;
            // 0^0 = 1
            if (c === 0 && d === 0) return Nullary.ONE;
            return Nullary.UNDEFINED;
        }

        // (r·e^(iθ))^(c+di) = r^c · e^(-dθ) · e^(i(cθ + d·ln(r)))
        const lnR = Math.log(r);
        const realCoeff = Math.pow(r, c) * Math.exp(-d * theta);
        const imagAngle = c * theta + d * lnR;

        return new Nullary(realCoeff * Math.cos(imagAngle), realCoeff * Math.sin(imagAngle), 0, 0);
    }

    // ── Square root ───────────────────────────────
    sqrt() {
        // If has η components: sqrt(xη) is not well-defined in the paper
        if (this.hasEta()) return Nullary.UNDEFINED;

        // Pure complex sqrt
        const a = this.re,
            b = this.im;
        const r = Math.sqrt(a * a + b * b);
        const newRe = Math.sqrt((r + a) / 2);
        const newIm = b >= 0 ? Math.sqrt((r - a) / 2) : -Math.sqrt((r - a) / 2);
        return new Nullary(newRe, newIm, 0, 0);
    }

    // ── Absolute value ────────────────────────────
    abs() {
        if (this.hasEta()) return Nullary.UNDEFINED;
        const mag = Math.sqrt(this.re * this.re + this.im * this.im);
        return new Nullary(mag, 0, 0, 0);
    }

    // ── String representation ─────────────────────
    toString() {
        if (Nullary.isUndefined(this)) return 'undefined';

        const parts = [];

        // Real part
        if (this.re !== 0 || (!this.hasEta() && this.im === 0)) {
            parts.push(formatNum(this.re));
        }

        // Imaginary part
        if (this.im !== 0) {
            if (this.im === 1) {
                parts.push('i');
            } else if (this.im === -1) {
                parts.push('-i');
            } else {
                parts.push(formatNum(this.im) + 'i');
            }
        }

        // η part
        if (this.eta !== 0) {
            if (this.eta === 1) {
                parts.push('\u03B7');
            } else {
                parts.push(formatNum(this.eta) + '\u03B7');
            }
        }

        // iη part
        if (this.iEta !== 0) {
            if (this.iEta === 1) {
                parts.push('i\u03B7');
            } else {
                parts.push(formatNum(this.iEta) + 'i\u03B7');
            }
        }

        if (parts.length === 0) return '0';
        return parts.join(' + ').replace(/\+ -/g, '- ');
    }

    /** Pretty HTML representation */
    toHTML() {
        if (Nullary.isUndefined(this)) return '<span class="undefined">undefined</span>';

        const parts = [];

        // Real part
        if (this.re !== 0 || (!this.hasEta() && this.im === 0)) {
            parts.push(`<span class="num-real">${formatNum(this.re)}</span>`);
        }

        // Imaginary part
        if (this.im !== 0) {
            if (this.im === 1) {
                parts.push('<span class="num-i">i</span>');
            } else if (this.im === -1) {
                parts.push('<span class="num-op">-</span><span class="num-i">i</span>');
            } else {
                const sign = this.im < 0 ? '-' : parts.length > 0 ? ' + ' : '';
                parts.push(
                    `<span class="num-op">${sign}</span><span class="num-coeff">${formatNum(Math.abs(this.im))}</span><span class="num-i">i</span>`,
                );
            }
        }

        // η part
        if (this.eta !== 0) {
            const sign = parts.length > 0 ? ' + ' : '';
            if (this.eta === 1) {
                parts.push(`<span class="num-op">${sign}</span><span class="num-eta">\u03B7</span>`);
            } else if (this.eta === -1) {
                parts.push(`<span class="num-op"> - </span><span class="num-eta">\u03B7</span>`);
            } else {
                const sign = this.eta > 0 ? (parts.length > 0 ? ' + ' : '') : ' - ';
                parts.push(
                    `<span class="num-op">${sign}</span><span class="num-coeff">${formatNum(Math.abs(this.eta))}</span><span class="num-eta">\u03B7</span>`,
                );
            }
        }

        // iη part
        if (this.iEta !== 0) {
            if (this.iEta === 1) {
                parts.push(
                    `<span class="num-op"> + </span><span class="num-i">i</span><span class="num-eta">\u03B7</span>`,
                );
            } else if (this.iEta === -1) {
                parts.push(
                    `<span class="num-op"> - </span><span class="num-i">i</span><span class="num-eta">\u03B7</span>`,
                );
            } else {
                const sign = this.iEta > 0 ? (parts.length > 0 ? ' + ' : '') : ' - ';
                parts.push(
                    `<span class="num-op">${sign}</span><span class="num-coeff">${formatNum(Math.abs(this.iEta))}</span><span class="num-i">i</span><span class="num-eta">\u03B7</span>`,
                );
            }
        }

        if (parts.length === 0) return '<span class="num-real">0</span>';
        return parts.join('');
    }
}

// ─────────────────────────────────────────────────
// Helper: format a number nicely
// ─────────────────────────────────────────────────

function formatNum(n) {
    if (Number.isNaN(n)) return 'NaN';
    if (!Number.isFinite(n)) return n > 0 ? '\u221E' : '-\u221E';
    // Round to avoid floating point artifacts
    const rounded = Math.round(n * 1e10) / 1e10;
    if (Number.isInteger(rounded) && Math.abs(rounded) < 1e15) return String(rounded);
    const str = rounded.toString();
    // Limit decimal places
    if (str.includes('.') && str.split('.')[1].length > 8) {
        return rounded.toFixed(6).replace(/\.?0+$/, '');
    }
    return str;
}

// ─────────────────────────────────────────────────
// AST Evaluator
// ─────────────────────────────────────────────────

/**
 * Evaluate an AST node and return a Nullary number.
 * @param {object} node  – AST node from parser.js
 * @param {Nullary|null} ans – previous answer for 'ans' references
 * @returns {Nullary}
 */
function evaluate(node, ans = null) {
    if (!node) return Nullary.ZERO;

    switch (node.type) {
        case 'number': {
            if (node.eta) return new Nullary(0, 0, node.value, 0);
            if (node.iEta) return new Nullary(0, 0, 0, node.value);
            if (node.imaginary) return new Nullary(0, node.value, 0, 0);
            return new Nullary(node.value, 0, 0, 0);
        }

        case 'eta':
            return Nullary.ETA;

        case 'i':
            return Nullary.I;

        case 'pi':
            return new Nullary(Math.PI, 0, 0, 0);

        case 'e_const':
            return new Nullary(Math.E, 0, 0, 0);

        case 'ans':
            return ans ? ans.clone() : Nullary.ZERO;

        case 'unary': {
            const val = evaluate(node.operand, ans);
            if (node.op === '-') return val.neg();
            return val;
        }

        case 'binop': {
            const left = evaluate(node.left, ans);
            const right = evaluate(node.right, ans);

            switch (node.op) {
                case '+':
                    return left.add(right);
                case '-':
                    return left.sub(right);
                case '*':
                case '\u00B7':
                    return left.mul(right);
                case '/':
                    return left.div(right);
                default:
                    return Nullary.UNDEFINED;
            }
        }

        case 'power': {
            const base = evaluate(node.base, ans);
            const exp = evaluate(node.exponent, ans);
            return base.pow(exp);
        }

        case 'func': {
            const arg = evaluate(node.arg, ans);
            switch (node.name) {
                case 'sqrt':
                    return arg.sqrt();
                case 'abs':
                    return arg.abs();
                default:
                    return Nullary.UNDEFINED;
            }
        }

        case 'paren':
            return evaluate(node.expr, ans);

        default:
            return Nullary.UNDEFINED;
    }
}

// Export for use in other modules
if (typeof module !== 'undefined' && module.exports) {
    module.exports = { Nullary, evaluate, formatNum };
}
