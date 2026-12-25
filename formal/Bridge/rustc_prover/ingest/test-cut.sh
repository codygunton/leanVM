#!/usr/bin/env bash
# Tests the slicing of a cut function (`prover-names.txt`'s fifth column), which `split.py` (`faithful.sh`) and
# `placement.py` share (`split.function_extent`, `placement.prefix_lines`): a cut label defined twice in the function,
# missing, or defined only outside it, and a function without its `.Lfunc_end` before the next symbol or the end of
# the file, are each rejected; a well-formed cut keeps the function's text up to and including the label and the
# `.Lfunc_end` on. With the pinned assembly present (`../build.sh`), also the actual `Register` cut: its prefix is the
# 23 instructions up to `.LBB1017_2`, with its two reads of `__cxa_thread_atexit_impl`'s GOT slot and its `lea` of
# `__dso_handle`, and `placement.py`'s cut assembly holds exactly `split.py`'s slice of it.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
python3 -I - "$here" <<'EOF'
import importlib.util, os, sys

here = sys.argv[1]


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(here, file))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


placement = load("placement", "placement.py")
split = placement.split  # the one slicer placement.py loads from split.py
fails = []


def rejects(name, text, cut):
    lines = text.split("\n")
    try:
        placement.prefix_lines(lines, {"f": cut})
    except split.ExtentError:
        return
    fails.append(f"{name}: accepted")


F = "\t.type\tf,@function\nf:\n\tpushq\t%rbp\n"
G = "\t.type\tg,@function\ng:\n\tretq\n.Lfunc_end1:\n"
rejects("duplicate label", F + ".LBB0_2:\n\tnop\n.LBB0_2:\n\tretq\n.Lfunc_end0:\n" + G, ".LBB0_2")
rejects("missing label", F + "\tretq\n.Lfunc_end0:\n" + G, ".LBB0_2")
rejects("label outside the function", F + "\tretq\n.Lfunc_end0:\n" + G + ".LBB0_2:\n", ".LBB0_2")
rejects("label only in the next function", F + "\tretq\n.Lfunc_end0:\n\t.type\tg,@function\ng:\n.LBB0_2:\n\tretq\n"
        ".Lfunc_end1:\n", ".LBB0_2")
rejects("no terminator before the next symbol", F + ".LBB0_2:\n\tretq\n" + G, ".LBB0_2")
rejects("no terminator at the end", F + ".LBB0_2:\n\tretq\n", ".LBB0_2")
rejects("no label for the function", G, ".LBB0_2")

ok = F + "\tje\t.LBB0_2\n\tretq\n.LBB0_2:\n\tnop\n\tretq\n.Lfunc_end0:\n\t.size\tf, .Lfunc_end0-f\n" + G
out = placement.prefix_lines(ok.split("\n"), {"f": ".LBB0_2"})
want = (F + "\tje\t.LBB0_2\n\tretq\n.LBB0_2:\n.Lfunc_end0:\n\t.size\tf, .Lfunc_end0-f\n" + G).split("\n")
if out != want:
    fails.append(f"well-formed cut: got {out}")

asm = os.path.join(here, "..", "shim", "asm", "prover-x86v3clmul.s")
reg = "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register"
if os.path.exists(asm):
    lines = open(asm, encoding="utf-8", errors="replace").read().split("\n")
    starts = split.function_starts(lines)
    i, end = split.function_extent(lines, starts, reg, ".LBB1017_2")
    insns = [l.strip() for l in lines[i:end] if l.startswith("\t") and not l.startswith("\t.")]
    if len(insns) != 23 or lines[end - 1] != ".LBB1017_2:":
        fails.append(f"Register: {len(insns)} instructions up to {lines[end - 1]!r}, not 23 up to .LBB1017_2")
    got = [x for x in insns if "__cxa_thread_atexit_impl@GOTPCREL(%rip)" in x]
    if [x.split()[0] for x in got] != ["cmpq", "jmpq"] or not any("___dso_handle(%rip)" in x for x in insns):
        fails.append(f"Register: GOT reads {got}, or no lea of __dso_handle")
    cut = placement.prefix_lines(lines, {reg: ".LBB1017_2"})
    ci = cut.index(f"{reg}:")
    if cut[ci:ci + (end - i)] != lines[i:end] or not cut[ci + (end - i)].startswith(".Lfunc_end"):
        fails.append("Register: placement.py's cut assembly is not split.py's slice followed by .Lfunc_end")
    print(f"test-cut: Register prefix of {len(insns)} instructions checked")
else:
    print("test-cut: no pinned assembly, the Register case skipped")

if fails:
    sys.exit("test-cut: " + "\n  ".join(fails))
print("test-cut: all cases pass")
EOF
