#!/usr/bin/env python3
"""The Lean byte lists of the read-only constants a proof states, from `rodata-contracts.json`'s `constants`.

Usage: constants-lean.py [--check]

A proof that states a constant's bytes (a contract's `TablesIn` list) takes them from
`ProverAsm/Witness/X64/Consts.lean`, which this script writes from the `constants` entries of `rodata-contracts.json`
(their bytes come from the pinned assembly, `placement.py --state`), so that the proof and the placement state the same
bytes. `LABELS` names the constants a proof states: one `abbrev` each, `.LCPI206_1` as `lcpi206_1`. With `--check`, it
fails when the file is stale or a label of `LABELS` has no `constants` entry.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONTRACTS = os.path.join(HERE, "rodata-contracts.json")
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "Proofs", "lean_prover_asm", "ProverAsm", "Witness", "X64",
                                    "Consts.lean"))
# The constants a proof states: `from_committed`'s trampoline's (`Tramp.Fc.fcTables`) and its `lanes` closure's
# (`Lanes.fcLanesTables`).
LABELS = [".LCPI206_1", ".LCPI206_2", ".LCPI206_3", ".LCPI206_4", ".LCPI206_5",
          ".LCPI211_1", ".LCPI211_2", ".LCPI211_3", ".LCPI211_4"]


def lean_name(label: str) -> str:
    return label.lstrip(".").replace(".", "_").lower()


def render(consts: dict[str, str]) -> str:
    defs = []
    for lab in LABELS:
        head = f"abbrev {lean_name(lab)} : List UInt8 :="
        lines, cur = [], "["
        for b in bytes.fromhex(consts[lab]):
            item = f"{b}, "
            if len(cur) + len(item) > 96:
                lines.append(cur.rstrip())
                cur = ""
            cur += item
        lines.append(cur[:-2] + "]")
        bs = "\n    ".join(lines)
        defs.append(f"/-- The bytes of `{lab}`. -/\n{head}\n  {bs}\n")
    body = "\n".join(defs)
    return f"""module

/-!
# The read-only constants the proofs state

Written by `Bridge/rustc_prover/ingest/constants-lean.py` from the `constants` of
`rodata-contracts.json`, whose bytes are the pinned assembly's (`placement.py --state`). Do not
edit.
-/

namespace ProverAsm.Witness.X64.Consts

@[expose] public section

{body}
end

end ProverAsm.Witness.X64.Consts
"""


def main() -> int:
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        sys.exit("usage: constants-lean.py [--check]")
    with open(CONTRACTS, encoding="utf-8") as f:
        consts = {c["label"]: c["bytes"] for c in json.load(f).get("constants", [])}
    missing = [lab for lab in LABELS if lab not in consts]
    if missing:
        sys.exit(f"constants-lean.py: no `constants` entry in {CONTRACTS} for {', '.join(missing)}")
    text = render(consts)
    old = open(OUT, encoding="utf-8").read() if os.path.exists(OUT) else None
    if old == text:
        return 0
    if args:
        sys.exit(f"constants-lean.py: {os.path.relpath(OUT)} is stale (run rustc_prover/ingest/constants-lean.py)")
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
