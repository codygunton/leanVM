#!/usr/bin/env python3
"""The list of the real-run rows, from their files.

Usage: rows-gen.py [--check]

Writes `ProverX64V3Clmul/Runtime/RealRun/Rows.lean` (git ignores it, so that no branch changes it): the import of each file in `Rows/` that has a row, and each `def NAME : Row` or `List Row` of these
files. `cli/RealRun.lean` reads the list. `--check` writes nothing and fails, with the rows by name, if the file is not what the script writes.
"""
import glob
import os
import re
import sys

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "ProverX64V3Clmul", "Runtime", "RealRun", "Rows.lean")
ROWS = OUT[:-len(".lean")]


def text():
    l = []
    for f in sorted(glob.glob(ROWS + '/*.lean')):
        l += [(os.path.basename(f)[:-5], d if not many else '*' + d) for d, many in re.findall(r'^def ([^\s:]+) : (List )?Row\b', open(f).read(), re.M)]
    l.sort(key=lambda x: x[0] != 'Host'); mods = dict.fromkeys(m for m, _ in l); nl = chr(10)
    return f"""module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
{nl.join('public import ProverX64V3Clmul.Runtime.RealRun.Rows.' + (m if re.fullmatch('[A-Za-z_][A-Za-z0-9_]*', m) else f'«{m}»') for m in mods)}

/-!
# The rows of the real-run check

Written by `scripts/rows-gen.py` from the files in `Rows/`: each `def NAME : Row` or `List Row`. A row with the local stop names of `Kit.lean` (`entry`, `site`, `callee`) gets the record's. Git ignores this file.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- **The rows.** -/
def rows : List Row := ([
{(',' + nl).join('  Rows.' + d for _, d in l if d[0] != '*')}]{''.join(' ++' + nl + '  Rows.' + d[1:] for _, d in l if d[0] == '*')}).map Rows.Row.named

/-- Each definition of rows, and its rows (`cli/CheckHash.lean`). -/
def rowDefs : List (String × List Row) := [
{(',' + nl).join(f'  ("ProverX64V3Clmul.Runtime.RealRun.Rows.{d.lstrip("*")}", ' + (f'Rows.{d[1:]}' if d[0] == '*' else f'[Rows.{d}]') + ')' for _, d in l)}]

end

end ProverX64V3Clmul.Runtime.RealRun
"""


def write():
    """Writes the list if it is another one than the files give; says whether it did."""
    new = text()
    if os.path.exists(OUT) and open(OUT).read() == new:
        return False
    with open(OUT + ".new", "w") as f:
        f.write(new)
    os.replace(OUT + ".new", OUT)
    return True


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit("usage: rows-gen.py [--check]")
    if not sys.argv[1:]:
        print("rows-gen.py: " + ("written" if write() else "up to date"))
    else:
        names = lambda t: set(re.findall(r'^  \("ProverX64V3Clmul\.Runtime\.RealRun\.Rows\.([^"]+)"', t, re.M))
        new, old = text(), open(OUT).read() if os.path.exists(OUT) else ""
        if new != old:
            sys.exit("rows-gen.py --check: Rows.lean is stale (run rows-gen.py); not in it: " + (", ".join(sorted(names(new) - names(old))) or "-")
                     + "; in it without a file: " + (", ".join(sorted(names(old) - names(new))) or "-"))
