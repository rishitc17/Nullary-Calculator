/**
 * ui.js — Desmos-Style UI Controller
 *
 * Manages:
 *   • Vertical stack of expression lines (history)
 *   • Bottom-fixed input bar with live math preview
 *   • Keyboard navigation (Enter to evaluate, ArrowUp to recall)
 *   • ans referencing (previous result)
 *   • Smooth transitions for new entries
 *   • Auto-scroll and auto-focus
 */

// ─────────────────────────────────────────────────
// State
// ─────────────────────────────────────────────────

const state = {
    history: [], // Array of { input, ast, result }
    lastResult: null, // Nullary — the most recent answer (for 'ans')
    inputEl: null, // Reference to the current input element
    previewEl: null, // Reference to the live preview element
    historyContainer: null,
    welcomeEl: null,
};

// ─────────────────────────────────────────────────
// Initialization
// ─────────────────────────────────────────────────

document.addEventListener('DOMContentLoaded', () => {
    state.historyContainer = document.getElementById('history');
    state.welcomeEl = document.getElementById('welcome');
    createInputBar();
    setTimeout(() => focusInput(), 100);
});

// ─────────────────────────────────────────────────
// Input Bar Creation
// ─────────────────────────────────────────────────

function createInputBar() {
    const inputArea = document.getElementById('input-area');

    // Create input bar container
    const bar = document.createElement('div');
    bar.className = 'input-bar';
    bar.id = 'active-input-bar';

    // Line number
    const lineNum = document.createElement('span');
    lineNum.className = 'line-number';
    lineNum.textContent = state.history.length + 1;
    bar.appendChild(lineNum);

    // Input field
    const input = document.createElement('input');
    input.type = 'text';
    input.className = 'input-field';
    input.id = 'main-input';
    input.autocomplete = 'off';
    input.spellcheck = false;
    input.placeholder = 'Type an expression\u2026  (e.g. 5/0, eta*0, (2eta)^3)';

    bar.appendChild(input);
    inputArea.appendChild(bar);

    // Live preview (separate element below input bar)
    const preview = document.createElement('div');
    preview.className = 'live-preview-panel';
    preview.id = 'live-preview';
    inputArea.appendChild(preview);

    state.inputEl = input;
    state.previewEl = preview;

    // Event listeners
    input.addEventListener('keydown', onKeyDown);
    input.addEventListener('input', onInput);
    input.addEventListener('focus', () => bar.classList.add('focused'));
    input.addEventListener('blur', () => bar.classList.remove('focused'));
}

// ─────────────────────────────────────────────────
// Event Handlers
// ─────────────────────────────────────────────────

function onKeyDown(e) {
    if (e.key === 'Enter') {
        e.preventDefault();
        evaluateCurrentInput();
    } else if (e.key === 'ArrowUp') {
        e.preventDefault();
        if (state.history.length > 0) {
            const last = state.history[state.history.length - 1];
            state.inputEl.value = last.input;
            onInput();
        }
    }
}

function onInput() {
    const raw = state.inputEl.value;
    updateLivePreview(raw);
}

// ─────────────────────────────────────────────────
// Live Preview
// ─────────────────────────────────────────────────

/**
 * Update the live preview as the user types.
 * Shows a formatted math rendering below the input bar.
 */
function updateLivePreview(raw) {
    if (!raw.trim()) {
        state.previewEl.innerHTML = '';
        state.previewEl.classList.remove('visible');
        return;
    }

    try {
        // Try full AST render for pretty math
        const ast = parse(raw);
        const rendered = renderAST(ast);
        state.previewEl.innerHTML = '';
        state.previewEl.appendChild(rendered);
        state.previewEl.classList.add('visible');
    } catch (err) {
        // Fallback: token-based preview
        try {
            const tokens = tokenizeForPreview(raw);
            let html = '';
            for (const tok of tokens) {
                const escaped = escapeHtml(tok.display || tok.text);
                html += `<span class="${tok.cls}">${escaped}</span>`;
            }
            state.previewEl.innerHTML = html;
            state.previewEl.classList.add('visible');
        } catch (err2) {
            state.previewEl.innerHTML = '';
            state.previewEl.classList.remove('visible');
        }
    }
}

function escapeHtml(str) {
    return str.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

// ─────────────────────────────────────────────────
// Evaluation
// ─────────────────────────────────────────────────

function evaluateCurrentInput() {
    const raw = state.inputEl.value.trim();
    if (!raw) return;

    let ast, result;

    try {
        // Remove welcome message on first evaluation
        if (state.welcomeEl) {
            state.welcomeEl.style.animation = 'fadeOut 0.4s ease-out forwards';
            const welcomeRef = state.welcomeEl;
            setTimeout(() => welcomeRef.remove(), 400);
            state.welcomeEl = null;
        }

        // Parse the input
        ast = parse(raw);

        // Evaluate using the Nullary engine
        result = evaluate(ast, state.lastResult);

        // Update state
        state.lastResult = result;
        state.history.push({ input: raw, ast, result });

        // Push current line to history
        pushToHistory(raw, ast, result);

        // Clear input
        state.inputEl.value = '';
        state.previewEl.innerHTML = '';
        state.previewEl.classList.remove('visible');
        updateLineNumbers();
        focusInput();
    } catch (err) {
        showError(err.message);
    }
}

// ─────────────────────────────────────────────────
// History Management
// ─────────────────────────────────────────────────

/**
 * Push the evaluated expression into the history stack.
 */
function pushToHistory(input, ast, result) {
    const entry = document.createElement('div');
    entry.className = 'history-entry';
    entry.style.animation = 'slideDown 0.3s ease-out';

    // Left side: rendered expression
    const exprSide = document.createElement('div');
    exprSide.className = 'expr-side';

    const lineNum = document.createElement('span');
    lineNum.className = 'line-number';
    lineNum.textContent = state.history.length;

    const exprContent = document.createElement('span');
    exprContent.className = 'expr-content';
    try {
        exprContent.appendChild(renderAST(ast));
    } catch (err) {
        exprContent.textContent = input;
    }

    exprSide.appendChild(lineNum);
    exprSide.appendChild(exprContent);

    // Right side: result
    const resultSide = document.createElement('div');
    resultSide.className = 'result-side';
    try {
        resultSide.appendChild(renderResult(result));
    } catch (err) {
        resultSide.textContent = 'error';
    }

    // Equals sign
    const equals = document.createElement('span');
    equals.className = 'expr-equals';
    equals.textContent = '=';

    entry.appendChild(exprSide);
    entry.appendChild(equals);
    entry.appendChild(resultSide);

    // Insert before the input area
    state.historyContainer.appendChild(entry);

    // Scroll to show the new entry
    requestAnimationFrame(() => {
        entry.scrollIntoView({ behavior: 'smooth', block: 'end' });
    });
}

// ─────────────────────────────────────────────────
// Error Display
// ─────────────────────────────────────────────────

function showError(message) {
    const errEl = document.createElement('div');
    errEl.className = 'error-entry';
    errEl.textContent = message || 'Invalid expression';
    errEl.style.animation = 'slideDown 0.3s ease-out';

    state.historyContainer.appendChild(errEl);

    // Auto-remove error after 3 seconds
    setTimeout(() => {
        errEl.style.animation = 'fadeOut 0.5s ease-out forwards';
        setTimeout(() => errEl.remove(), 500);
    }, 3000);

    state.inputEl.value = '';
    state.previewEl.innerHTML = '';
    state.previewEl.classList.remove('visible');
    focusInput();
}

// ─────────────────────────────────────────────────
// UI Helpers
// ─────────────────────────────────────────────────

function focusInput() {
    if (state.inputEl) {
        state.inputEl.focus();
    }
}

function updateLineNumbers() {
    const bars = document.querySelectorAll('.input-bar');
    bars.forEach((bar) => {
        const ln = bar.querySelector('.line-number');
        if (ln) ln.textContent = state.history.length + 1;
    });
}

// ─────────────────────────────────────────────────
// Click-to-Focus on Background
// ─────────────────────────────────────────────────

document.addEventListener('click', (e) => {
    if (
        !e.target.closest('.input-bar') &&
        !e.target.closest('#input-area') &&
        !e.target.closest('button') &&
        !e.target.closest('a') &&
        !e.target.closest('.welcome')
    ) {
        focusInput();
    }
});

// ─────────────────────────────────────────────────
// Keyboard Shortcut
// ─────────────────────────────────────────────────

document.addEventListener('keydown', (e) => {
    if (e.key === '/' && document.activeElement !== state.inputEl) {
        e.preventDefault();
        focusInput();
    }
});
