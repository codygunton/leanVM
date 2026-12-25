#!/usr/bin/env python3
"""Keccak-f's tables as the prover's crates write them, as Lean literals.

Reads `RC`, `RHO` and `PI` from `crates/keccak256/src/lib.rs` and `KECCAK_RC`, `KECCAK_RHO` and
`KECCAK_PI` from `crates/verifier/src/hash.rs`: the round constants and rotations from their array
literals, `PI` by evaluating its `const` loop (`p[i] = <expr>` over `i < STATE_LANES`, with
`let (x, y) = (<expr>, <expr>)` if the loop binds them). It writes them, and their equality to the
statement's `keccakRC`, `keccakRho` and `keccakPi`, into
`ProverAsm/Model/KeccakGkr/Verifier/RustTables.lean`. Also `OUTPUT_WINDOWS` from
`crates/verifier/src/keccak.rs`: its `const` block and the `const fn`s it calls, checked to be the
text the evaluation here follows, evaluated from `STATE_LANES`, `PIECE_LANE`, `VALUE_BYTES`,
`PIECE_BITS` and `WINDOW_OFFSETS`, and their equality to the model's `outputWordWindowsRs`; and
`VALUE_AT` there, evaluated from `VALUE_BYTES`, and its equality to the model's `valueAtRs`.

Usage, from anywhere:
  scripts/gen-rust-tables.py            # writes RustTables.lean
  scripts/gen-rust-tables.py --check    # fails unless RustTables.lean is what the sources give
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent
REPO = PKG.parent.parent.parent
OUT = PKG / "ProverAsm/Model/KeccakGkr/Verifier/RustTables.lean"
SOURCES = [
    ("keccak256", REPO / "crates/keccak256/src/lib.rs", "RC", "RHO", "PI"),
    ("verifier", REPO / "crates/verifier/src/hash.rs", "KECCAK_RC", "KECCAK_RHO", "KECCAK_PI"),
]
STATE_LANES = 25
KECCAK_RS = REPO / "crates/verifier/src/keccak.rs"
HASH_RS = REPO / "crates/verifier/src/hash.rs"


def fail(msg):
    sys.exit(f"gen-rust-tables: {msg}")


def const_body(src, name, path):
    """The text between `pub const NAME: ... = ` and the `;` that ends the item."""
    m = re.search(rf"pub const {name}\s*:[^=]*=\s*", src)
    if not m:
        fail(f"{path}: no `pub const {name}`")
    i, depth = m.end(), 0
    for j in range(i, len(src)):
        c = src[j]
        if c in "[{(":
            depth += 1
        elif c in "]})":
            depth -= 1
        elif c == ";" and depth == 0:
            return src[i:j].strip()
    fail(f"{path}: `{name}` does not end")


def int_array(body, name, path):
    if not (body.startswith("[") and body.endswith("]")):
        fail(f"{path}: `{name}` is not an array literal")
    items = [t.strip().replace("_", "") for t in body[1:-1].split(",") if t.strip()]
    try:
        return [int(t, 0) for t in items]
    except ValueError:
        fail(f"{path}: `{name}` has an entry that is not an integer literal")


EXPR = re.compile(r"^[\sixy0-9+*/%()]+$")


def eval_expr(expr, env, path):
    if not EXPR.match(expr):
        fail(f"{path}: `{expr}` is not an expression of `i`, `x`, `y` and integers")
    return eval(expr.replace("/", "//"), {"__builtins__": {}}, dict(env))


def pi_loop(body, name, path):
    """`PI`'s `const` block: an array of zeros, `i` from `0` while below `STATE_LANES`, the store."""
    lines = [l.strip() for l in body.strip("{} \n").splitlines() if l.strip()]
    pat = [
        r"let mut (\w+) = \[0(usize)?; STATE_LANES\];",
        r"let mut i = 0;",
        r"while i < STATE_LANES \{",
    ]
    for p, l in zip(pat, lines):
        if not re.fullmatch(p, l):
            fail(f"{path}: `{name}`'s loop line `{l}` is not of the expected form `{p}`")
    arr = re.fullmatch(pat[0], lines[0]).group(1)
    rest = lines[3:]
    bind = None
    if rest and rest[0].startswith("let (x, y)"):
        m = re.fullmatch(r"let \(x, y\) = \((.+), (.+)\);", rest[0])
        if not m:
            fail(f"{path}: `{name}`'s `let (x, y)` is not of the expected form")
        bind = (m.group(1), m.group(2))
        rest = rest[1:]
    m = re.fullmatch(rf"{arr}\[i\] = (.+);", rest[0]) if rest else None
    if not m or rest[1:] != ["i += 1;", "}", arr]:
        fail(f"{path}: `{name}`'s loop is not `{arr}[i] = <expr>; i += 1;` then `{arr}`")
    out = []
    for i in range(STATE_LANES):
        env = {"i": i}
        if bind:
            env["x"] = eval_expr(bind[0], env, path)
            env["y"] = eval_expr(bind[1], env, path)
        out.append(eval_expr(m.group(1), env, path))
    return out


def tables():
    out = []
    for crate, path, rc, rho, pi in SOURCES:
        src = path.read_text()
        rel = path.relative_to(REPO)
        rcs = int_array(const_body(src, rc, rel), rc, rel)
        rhos = int_array(const_body(src, rho, rel), rho, rel)
        pis = pi_loop(const_body(src, pi, rel), pi, rel)
        if len(rcs) != 24 or len(rhos) != STATE_LANES:
            fail(f"{rel}: `{rc}` or `{rho}` has the wrong length")
        out.append((crate, rel, (rc, rcs), (rho, rhos), (pi, pis)))
    return out


# `OUTPUT_WINDOWS`' `const` block and the `const fn`s it runs, as the evaluation below follows them (whitespace
# aside): a change to any of them fails, to be followed here.
OW_ITEMS = {
    "fn window": """const fn window(slot: usize, from: usize, len: usize, to: usize) -> Window {
    Window { slot, from, len, to }
}""",
    "fn byte_windows": """const fn byte_windows(from: usize, to: usize, at: usize) -> [Option<Window>; 2] {
    let mut out = [None; 2];
    let (mut k, mut b) = (0, from);
    while b < to {
        let lane_end = (b / 8 + 1) * 8;
        let end = if lane_end < to { lane_end } else { to };
        out[k] = Some(window(b / 8, 8 * (b % 8), 8 * (end - b), 8 * (at + b - from)));
        k += 1;
        b = end;
    }
    out
}""",
    "fn value_windows": """const fn value_windows(s: isize) -> [Option<Window>; 2] {
    let from = if s > 0 { s } else { 0 };
    let to = if s + 8 < VALUE_BYTES as isize {
        s + 8
    } else {
        VALUE_BYTES as isize
    };
    byte_windows(from as usize, to as usize, (from - s) as usize)
}""",
    "struct WordWindows": """struct WordWindows<const N: usize, const M: usize> {
    windows: [[Window; M]; N],
    len: [usize; N],
}""",
    "fn push": """const fn push(&mut self, w: usize, win: Window) {
        self.windows[w][self.len[w]] = win;
        self.len[w] += 1;
    }""",
    "fn push_all": """const fn push_all(&mut self, w: usize, wins: [Option<Window>; 2]) {
        let mut k = 0;
        while k < wins.len() {
            if let Some(win) = wins[k] {
                self.push(w, win);
            }
            k += 1;
        }
    }""",
    "static OUTPUT_WINDOWS": """static OUTPUT_WINDOWS: WordWindows<OUTPUT_WORDS, 2> = {
    let mut t = WordWindows::new();
    let mut w = 0;
    while w < OUTPUT_WORDS {
        if w < STATE_LANES {
            t.push(w, window(w, 0, 64, 0));
        } else if w == STATE_LANES {
            t.push(w, window(PIECE_LANE, 0, PIECE_BITS, 0));
        } else {
            t.push_all(w, value_windows(WINDOW_OFFSETS[w - STATE_LANES - 1]));
        }
        w += 1;
    }
    t
};""",
    "const OUTPUT_WORDS": "pub const OUTPUT_WORDS: usize = STATE_LANES + 1 + WINDOW_OFFSETS.len();",
}


def squash(t):
    return re.sub(r"\s+", " ", t).strip()


def const_expr(src, name, path):
    m = re.search(rf"(?:pub )?const {name}\s*:\s*\w+\s*=\s*([^;]+);", src)
    if not m:
        fail(f"{path}: no `const {name}`")
    return m.group(1).strip()


def output_windows():
    src = KECCAK_RS.read_text()
    rel = KECCAK_RS.relative_to(REPO)
    flat = squash(src)
    for key, text in OW_ITEMS.items():
        if squash(text) not in flat:
            fail(f"{rel}: `{key}` is not the text this generator evaluates; follow its change here")
    lanes = int(const_expr(HASH_RS.read_text(), "STATE_LANES", HASH_RS.relative_to(REPO)))
    if lanes != STATE_LANES:
        fail(f"STATE_LANES is {lanes}, not {STATE_LANES}")
    value_bytes = int(const_expr(src, "VALUE_BYTES", rel))
    piece_lane = int(const_expr(src, "PIECE_LANE", rel))
    pb = const_expr(src, "PIECE_BITS", rel)
    if pb != "8 * (VALUE_BYTES - 16)":
        fail(f"{rel}: `PIECE_BITS` is not `8 * (VALUE_BYTES - 16)`")
    piece_bits = 8 * (value_bytes - 16)
    offsets = int_array(re.sub(r"\s+", "", const_body(src, "WINDOW_OFFSETS", rel)), "WINDOW_OFFSETS", rel)

    def byte_windows(lo, hi, at):
        out, k, b = [None, None], 0, lo
        while b < hi:
            end = min((b // 8 + 1) * 8, hi)
            out[k] = (b // 8, 8 * (b % 8), 8 * (end - b), 8 * (at + b - lo))
            k, b = k + 1, end
        return out

    def value_windows(s):
        lo = s if s > 0 else 0
        hi = s + 8 if s + 8 < value_bytes else value_bytes
        return byte_windows(lo, hi, lo - s)

    words = STATE_LANES + 1 + len(offsets)
    t = [[] for _ in range(words)]
    for w in range(words):
        if w < STATE_LANES:
            t[w].append((w, 0, 64, 0))
        elif w == STATE_LANES:
            t[w].append((piece_lane, 0, piece_bits, 0))
        else:
            t[w] += [x for x in value_windows(offsets[w - STATE_LANES - 1]) if x]
        if len(t[w]) > 2:
            fail(f"{rel}: `OUTPUT_WINDOWS` word {w} has {len(t[w])} windows, more than its 2")
    return rel, t, value_at(src, rel, value_bytes)


def value_at(src, rel, value_bytes):
    """`VALUE_AT`: an array literal whose entries are sums of integers and `VALUE_BYTES`."""
    body = re.sub(r"\s+", "", const_body(src, "VALUE_AT", rel))
    if not (body.startswith("[") and body.endswith("]")):
        fail(f"{rel}: `VALUE_AT` is not an array literal")
    out = []
    for e in body[1:-1].split(","):
        terms = e.split("+")
        if not all(re.fullmatch(r"\d+|VALUE_BYTES", x) for x in terms):
            fail(f"{rel}: `VALUE_AT` has an entry `{e}` that is not a sum of integers and `VALUE_BYTES`")
        out.append(sum(value_bytes if x == "VALUE_BYTES" else int(x) for x in terms))
    return out


def output_windows_lean(rel, t, va):
    rows = ",\n  ".join("[" + ", ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in ws) + "]" for ws in t)
    return f'''
/-- `OUTPUT_WINDOWS` (`{rel}`), its `const` block evaluated: per output word its windows
`(slot, from, len, to)`, at most two (the `[Window; 2]` it fills, which the `KECCAK` padding's loop in
`layout::tables` checks, `cmpq $3`). -/
def outputWindows : List (List (Nat × Nat × Nat × Nat)) := [
  {rows}]

theorem outputWindows_eq : outputWordsCountRs = outputWindows.length ∧ ∀ w < outputWordsCountRs,
    (outputWordWindowsRs w).map (fun x => (x.slot, x.fromBit, x.len, x.toBit)) = outputWindows.getD w [] := by
  decide +kernel

theorem outputWindows_two : ∀ ws ∈ outputWindows, ws.length ≤ 2 := by decide +kernel

/-- `VALUE_AT` (`{rel}`), evaluated: the input bytes the value slots `x0` and `x1`
start at. -/
def valueAt : List Nat := [{", ".join(map(str, va))}]

theorem valueAt_eq : valueAt = valueAtRs := by decide +kernel
'''


def lean(ts, ow):
    def wrap(xs, fmt, per):
        rows = [", ".join(fmt(x) for x in xs[k:k + per]) for k in range(0, len(xs), per)]
        return "[\n  " + ",\n  ".join(rows) + "]"

    parts = []
    for crate, rel, (rc, rcs), (rho, rhos), (pi, pis) in ts:
        p = crate
        parts.append(f'''/-- `{rc}` (`{rel}`). -/
def {p}RC : List UInt64 := {wrap(rcs, lambda v: f"0x{v:016X}", 4)}

/-- `{rho}` (`{rel}`). -/
def {p}RHO : List Nat := {wrap(rhos, str, 25)}

/-- `{pi}` (`{rel}`), its `const` loop evaluated. -/
def {p}PI : List Nat := {wrap(pis, str, 25)}

theorem {p}RC_eq : {p}RC = keccakRC := by decide +kernel

theorem {p}RHO_eq : {p}RHO = keccakRho := by decide +kernel

theorem {p}PI_eq : ∀ i < 25, {p}PI.getD i 0 = keccakPi i := by decide +kernel
''')
    body = "\n".join(parts) + output_windows_lean(*ow)
    return f'''-- Generated by `scripts/gen-rust-tables.py` from the crates' sources; do not edit.
module

public import Spec.Keccak
public meta import Spec.Keccak
public import ProverAsm.Model.Layout.Verifier.Words

/-!
# Keccak-f's tables in the prover's crates are the statement's

`keccak256`'s `RC`, `RHO`, `PI` (which the witness build reads through `primitives::hash`) and the
verifier crate's `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`, as the crates write them, and their
equality to `keccakRC`, `keccakRho` and `keccakPi`. `scripts/gen-rust-tables.py --check` fails when
the sources change. The output and input words' windows (`OUTPUT_WINDOWS`, `INPUT_WINDOWS`) are
modelled from their `const` loops in `ProverAsm.Model.Layout.Verifier` (`outputWordWindowsRs_eq`,
`inputWordWindowsRs_eq`, `outputWordsCountRs_eq`, `inputWordsCountRs_eq`); `OUTPUT_WINDOWS`' `const`
block evaluated here is the model's (`outputWindows_eq`), at most two windows a word, and `VALUE_AT`
evaluated here is the model's `valueAtRs` (`valueAt_eq`).
-/

namespace ProverAsm.Model.KeccakGkr.Verifier

open LeanVM.Parameters ProverAsm.Model.Layout.Verifier

@[expose] public section

{body}
end

end ProverAsm.Model.KeccakGkr.Verifier
'''


def main():
    args = sys.argv[1:]
    text = lean(tables(), output_windows())
    if args == []:
        OUT.write_text(text)
    elif args == ["--check"]:
        if not OUT.exists() or OUT.read_text() != text:
            fail(f"{OUT.relative_to(REPO)} is not what the crates' sources give: run scripts/gen-rust-tables.py")
    else:
        sys.exit("usage: scripts/gen-rust-tables.py [--check]")


if __name__ == "__main__":
    main()
