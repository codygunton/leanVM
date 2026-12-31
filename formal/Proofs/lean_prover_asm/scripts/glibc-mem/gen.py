#!/usr/bin/env python3
"""Writes the text of glibc's memory functions from a library file, for the proofs in `ProverGlibc`.

`gen.py [--lib FILE] [--out DIR] [--list]`. glibc is LGPL: its text is never committed. This script cuts each function out of the library by the
ranges in `.eh_frame`, prints it as assembler text with labels (in a Lean module, git-ignored), and accepts it only if the text's hash is the pinned one (`TEXTS`). The library itself must be one of
`libraries.txt` (`--any` lifts this; the text's hash is checked all the same). `--list` prints what it finds and writes nothing.
"""
import argparse, bisect, hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
# name of the text: its labels at the entry, the names of the data words in the order of their first use, the hash of the text
TEXTS = {
    "Memmove": (["memmove", "memcpy"],
                ["__x86_rep_movsb_threshold", "__x86_shared_non_temporal_threshold", "__x86_rep_movsb_stop_threshold", "__x86_string_control"],
                "b2a1c8b20da007a4066905d96ec0213754d8248c2495ba8b7c0b343df0454338"),
    "Memcmp": (["bcmp"], [], "4f4e4e03975ecfa5d3dc887168945b5b475c223c4a320da46e5e86a6d1f99650"),
    "Memset": (["memset"], ["__x86_rep_stosb_threshold", "__x86_memset_non_temporal_threshold"], "8e995364cb928ef5769548e83910cde569d62695fcb8c16dadf46e5a140d78d2"),
}
BYTES = {"Memcmp": range(1000, 1060), "Memmove": range(1700, 1820), "Memset": range(380, 410)}  # the function's length in `.eh_frame`, to find the candidates


def run(*a, ok=False):
    return subprocess.run(a, capture_output=True, text=True, check=not ok).stdout


def ranges(lib):
    return sorted({(int(a, 16), int(b, 16)) for a, b in re.findall(r"pc=([0-9a-f]+)\.\.([0-9a-f]+)", run("readelf", "-W", "--debug-dump=frames", lib, ok=True))})


def text(lib, name, lo, hi):
    """The function's assembler text: labels at the branch targets, an alignment for each run of no-op padding, names for the data words."""
    entry, words, _ = TEXTS[name]
    ins = []
    for l in run("objdump", "-d", "-w", "--no-show-raw-insn", f"--start-address={lo}", f"--stop-address={hi}", lib).splitlines():
        m = re.match(r"\s+([0-9a-f]+):\s+(.*)", l)
        if m:
            ins.append((int(m[1], 16), re.sub(r"\s+", " ", re.sub(r"<.*?>", "", m[2]).strip())))
    if endbr := ins[0][1] == "endbr64":
        ins = ins[1:]
    jump = re.compile(r"(j\w+|call) ([0-9a-f]+)$")
    targets = {int(m[2], 16) for _, t in ins if (m := jump.match(t.split("#")[0].strip()))}
    pad = lambda t: re.match(r"(data16 |cs )*nop|xchg %ax,%ax", t) is not None
    label = lambda a: f".L{name}_{a - lo:x}"
    named, out, i = {}, [f".L{name}_{e}:" for e in entry], 0
    while i < len(ins):
        a, t = ins[i]
        if pad(t):
            j = i
            while j < len(ins) and pad(ins[j][1]):
                j += 1
            end = ins[j][0] if j < len(ins) else hi
            if any(x in targets for x, _ in ins[i:j]):
                raise ValueError("a branch into padding")
            k = next(k for k in range(4, 13) if -(-a // 2**k) * 2**k == end)
            out.append(f"  .align {2**k}, 0x90")
            i = j
            continue
        if a in targets:
            out.append(f"{label(a)}:")
        t, _, c = (x.strip() for x in t.partition("#"))
        if m := jump.match(t):
            t = f"{m[1]} {label(int(m[2], 16))}"
        elif "(%rip)" in t:
            w = named.setdefault(int(c.split()[0], 16), words[len(named)] if len(named) < len(words) else None)
            if w is None:
                raise ValueError("an unknown data word")
            t = re.sub(r"-?0x[0-9a-f]+\(%rip\)", f"{w}(%rip)", t)
        t = re.sub(r"^rep movsb.*", "rep movsb", t)
        t = re.sub(r"^rep stos %al.*", "rep stosb", t)
        out.append(f"  {t}")
        i += 1
    if len(named) != len(words):
        raise ValueError("a data word is missing")
    return "\n".join(out) + "\n", named, endbr


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lib", default="/lib/x86_64-linux-gnu/libc.so.6")
    ap.add_argument("--out", default=os.path.join(HERE, "../../ProverGlibc/Text"))
    ap.add_argument("--any", action="store_true")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    sha = hashlib.sha256(open(a.lib, "rb").read()).hexdigest()
    known = {l.split()[0]: " ".join(l.split()[1:]) for l in open(os.path.join(HERE, "libraries.txt")) if l.strip() and l[0] != "#"}
    if sha not in known and not (a.any or a.list):
        sys.exit(f"{a.lib}: sha256 {sha} is not in libraries.txt")
    rs = ranges(a.lib)
    for name, (_, _, pin) in TEXTS.items():
        found = []
        for lo, hi in rs:
            if hi - lo not in BYTES[name]:
                continue
            try:
                t, named, endbr = text(a.lib, name, lo, hi)
            except (ValueError, StopIteration):
                continue
            h = hashlib.sha256(t.encode()).hexdigest()
            if a.list:
                print(name, hex(lo), hex(hi), h)
            if h == pin:
                found.append((lo, hi, t, named, endbr))
        if a.list:
            continue
        if len(found) != 1:
            sys.exit(f"{a.lib}: {len(found)} functions have the pinned text of {name}")
        os.makedirs(a.out, exist_ok=True)
        lo, hi, t, named, endbr = found[0]
        with open(os.path.join(a.out, f"{name}.lean"), "w") as f:
            f.write(LEAN.format(name=name, text=t, pre="".join(f"{e}:\n" for e in TEXTS[name][0]) + ("  endbr64\n" if endbr else ""), addr=hex(lo), size=hi - lo, words=", ".join(f'("{w}", {hex(x)})' for x, w in named.items())))
        print(f"{name}: {hex(lo)} of {a.lib} ({known.get(sha, sha)})")


LEAN = '''module

public import Kraken.X64.Syntax
import Kraken.X64.Parser

/-! Written by `scripts/glibc-mem/gen.py` from a library file. Not in Git: glibc's text is under the LGPL. -/

open Kraken.X64.Parser

namespace ProverGlibc.Text.{name}

/-- What stands before the function's body: its names, and `endbr64` in a library built for indirect-branch tracking. -/
@[expose] public def pre : Program := ⸨prog|
{pre}⸩

/-- The function's body: its text after `pre`. The local labels at its start take the names' place, so that it does not depend on `pre`. -/
@[expose] public def code : Program := ⸨prog|
{text}⸩

/-- Its address in the file, and those of the data words. Only `check.lean` reads them. -/
public def addr : Nat := {addr}

/-- Its length in the file. -/
public def size : Nat := {size}

/-- The addresses of the data words. -/
public def words : List (String × Nat) := [{words}]

end ProverGlibc.Text.{name}
'''

if __name__ == "__main__":
    main()
