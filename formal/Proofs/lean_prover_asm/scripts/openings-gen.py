#!/usr/bin/env python3
"""Generate ProverX64V3Clmul/Runtime/Threads/Pool/Sites.lean: the pool's openings in the prover's code.

An opening is `movq $0, 128(%r)`, `movq $0, 384(%r)`, `movq $0, 256(%r)`, `lock incq (%r)` (the counter, `exited` and the
entry word set to 0, then the generation bumped). This script finds them in the assembly, names the ingested function
that holds each, and asks Lean for the directive index of each in that function's code, so that `Pool/Openings.lean`
checks every one by `decide +kernel`.

Run from formal/Proofs/lean_prover_asm: python3 -I scripts/openings-gen.py [--check]
"""

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BRIDGE = ROOT.parent.parent / "Bridge"
ASM = BRIDGE / "rustc_prover/shim/asm/prover-x86v3clmul.s"
CODE = BRIDGE / "ProverX64V3Clmul/Code"
OUT = ROOT / "ProverX64V3Clmul/Runtime/Threads/Pool/Sites.lean"

REG = {"%rax": "rax", "%rbx": "rbx", "%rcx": "rcx", "%rdx": "rdx", "%rsi": "rsi", "%rdi": "rdi", "%rbp": "rbp",
       "%r8": "r8", "%r9": "r9", "%r10": "r10", "%r11": "r11", "%r12": "r12", "%r13": "r13", "%r14": "r14",
       "%r15": "r15"}


def sites():
    """(function symbol, register) of each opening, in the assembly's order."""
    lines = ASM.read_text().splitlines()
    fn = None
    out = []
    pats = [r"movq\t\$0, 128\((%\w+)\)$", r"movq\t\$0, 384\((%\w+)\)$", r"movq\t\$0, 256\((%\w+)\)$",
            r"lock\t\tincq\t\((%\w+)\)$"]
    for n, line in enumerate(lines):
        if re.match(r"^[_A-Za-z][^ \t:]*:$", line):
            fn = line[:-1]
        ms = [re.search(p, lines[n + j]) if n + j < len(lines) else None for j, p in enumerate(pats)]
        if all(ms) and len({m.group(1) for m in ms}) == 1:
            out.append((fn, REG[ms[0].group(1)]))
    return out


def lean_name(sym):
    """The ingested function (namespace, name) that holds the symbol: the file that ingests it whole."""
    for f in sorted(CODE.rglob("*.lean")):
        m = re.search(r'ingest_x64_prover "(\w+)" "' + re.escape(sym) + r'" "(\w+)" "(\w+)"(?: "(\w+)")?\s*$',
                      f.read_text(), re.M)
        if m and m.group(2) == m.group(3) and m.group(4) in (None, m.group(2)):
            return m.group(1), m.group(2)
    sys.exit(f"no ingested function for {sym}")


def main():
    ss = sites()
    fns = {}
    for sym, reg in ss:
        fns.setdefault(sym, []).append(reg)
    names = {sym: lean_name(sym) for sym in fns}
    imports = "\n".join(sorted({f"import Bridge.ProverX64V3Clmul.Code.{ns}.{nm}" for ns, nm in names.values()}))
    evals = "\n".join(
        f'#eval IO.println s!"{ns}.{nm} {{opens ProverX64V3Clmul.{ns}.{nm}.code}}"' for ns, nm in names.values())
    gen = f"""{imports}
import Elf.X64.Sym
open NativeRustcX64

def isOpen : List Directive → Option String
  | .instr (.regular .W64 .W64 (.mov (.mem {{ base := some (.reg r), idx := none, disp := .int64 128 }}) (.imm (.int64 0)))) ::
    .instr (.regular .W64 .W64 (.mov (.mem {{ base := some (.reg r2), idx := none, disp := .int64 384 }}) (.imm (.int64 0)))) ::
    .instr (.regular .W64 .W64 (.mov (.mem {{ base := some (.reg r3), idx := none, disp := .int64 256 }}) (.imm (.int64 0)))) ::
    .instr (.regular .W64 .W64 (.lock .inc {{ base := some (.reg r4), idx := none, disp := .int64 0 }})) :: _ =>
    if r = r2 ∧ r = r3 ∧ r = r4 then some (toString (repr r)) else none
  | _ => none

def opens (c : List Directive) : String :=
  " ".intercalate ((List.range c.length).filterMap fun i ↦ (isOpen (c.drop i)).map fun r ↦ s!"{{i}}:{{r}}")

{evals}
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
        t.write(gen)
    res = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True)
    if res.returncode != 0:
        sys.exit(res.stdout + res.stderr)
    found = {}
    for line in res.stdout.splitlines():
        fn, *rest = line.split(" ")
        found[fn] = [(int(i), r.removeprefix("Reg64.")) for i, r in (x.split(":") for x in rest if x)]
    entries = []
    for sym, regs in fns.items():
        ns, nm = names[sym]
        got = found[f"{ns}.{nm}"]
        if [r for _, r in got] != regs:
            sys.exit(f"{ns}.{nm}: the assembly has {regs}, the ingested code {got}")
        entries += [(ns, nm, i, r) for i, r in got]
    body = ",\n".join(f"  ⟨{ns}.{nm}.code, {i}, .{r}⟩" for ns, nm, i, r in entries)
    src = f"""module

{chr(10).join(sorted({f"public import Bridge.ProverX64V3Clmul.Code.{ns}.{nm}" for ns, nm in names.values()}))}
public import Elf.X64.Sym

/-!
# The pool's openings in the prover's code (generated)

Written by `scripts/openings-gen.py` from the assembly: each opening of the pool, `movq $0, 128(%r)`, `movq $0, 384(%r)`,
`movq $0, 256(%r)`, `lock incq (%r)`, as the ingested function that holds it, the directive index of its first store
and its base register. {len(entries)} openings in {len(fns)} functions. `Pool/Openings.lean` checks each.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverX64V3Clmul

@[expose] public section

/-- **The pool's openings**: the function's code, the index of the opening's first store, its base register. -/
def openings : List (List Directive × Nat × Reg64) := [
{body}]

end

end ProverAsm.Threads.Pool
"""
    if "--check" in sys.argv:
        if OUT.read_text() != src:
            sys.exit(f"{OUT} is stale: run scripts/openings-gen.py")
    else:
        OUT.write_text(src)
    print(f"{len(entries)} openings in {len(fns)} functions")


if __name__ == "__main__":
    main()
