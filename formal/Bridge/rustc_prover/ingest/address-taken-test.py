#!/usr/bin/env python3
"""Mutation tests of `address-taken.py` on the pinned assembly.

Usage: address-taken-test.py ASM

Each case changes one input (the assembly, `prover-names.txt` or `address-taken.txt`) and expects the
error that names the changed function; the inputs as they are have none. The cases:

* an ingested function that is called only by address, left out of `prover-names.txt`;
* in the assembly, a new address: in an operand, through the GOT, in a data object, and in an object that only an object
  names;
* a function of the class `stop` whose address a run without a stop takes, before a return and before a loop;
* a line of `address-taken.txt` of each class left out, twice, with a class that is not the function's, without its
  reason, with a definition that is not there, and for a function whose address no ingested code takes.
"""

import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("address_taken", os.path.join(HERE, "address-taken.py"))
at = importlib.util.module_from_spec(spec)
spec.loader.exec_module(at)

WINDOWS = "_RNvNtCs2L9M1WNSt1a_8verifier6keccak19output_word_windows"
WEIGHTS = "_RNvNtCs2L9M1WNSt1a_8verifier6keccak10weights_of"
UNDEFINED = "not_in_the_assembly"
# An object that an ingested function names on a path without a stop, whose first word names the second object.
OUTER, INNER = "test_outer", "test_inner"


def main() -> None:
    with open(sys.argv[1], encoding="utf-8") as f:
        lines = f.read().split("\n")
    names = {l[0] for l in at.read_list(at.NAMES) if l[2].split()[1] == "1"}
    callees = {l[0] for l in at.read_list(at.CALLEES)}
    listed, stops, defined = at.read_list(at.LISTED), at.read_stops(), at.definitions()
    base = at.Asm(lines)
    found = at.taken(base, names, stops)
    cases = 0

    def expect(what: str, errors: list[str], sym: str | None, text: str = "") -> None:
        nonlocal cases
        cases += 1
        named = [e for e in errors if e.startswith(f"{sym}: ") and text in e]
        if errors if sym is None else not named:
            sys.exit(f"FAIL: {what}: " + ("\n  ".join(errors[:5]) or "accepted"))

    def asm(new: list[str], at_line: int) -> list[str]:
        """The errors with the lines `new` before line `at_line` of the assembly."""
        changed = at.Asm(lines[:at_line - 1] + new + lines[at_line - 1:])
        return at.check(at.taken(changed, names, stops), listed, callees, defined, changed.code)

    def text(new: list[list[str]]) -> list[str]:
        return at.check(found, new, callees, defined, base.code)

    expect("the inputs as they are", text(listed), None)
    expect("a function called only by address, not ingested",
           at.check(at.taken(base, names - {WINDOWS}, stops), listed, callees, defined, base.code), WINDOWS, "neither")

    # A function that is not ingested and whose address no ingested code takes.
    other = min(base.code.keys() - names - found.keys())
    first = base.code[WEIGHTS][1].line
    data = [f"\t.section\t.data.rel.ro.{OUTER},\"aw\",@progbits", f"{OUTER}:", "\t.quad\t{}", f"\t.size\t{OUTER}, 8",
            f"{INNER}:", "\t.quad\t8", "\t.quad\t{}", f"\t.size\t{INNER}, 16",
            f"\t.section\t.text.{WEIGHTS},\"ax\",@progbits"]
    lea = "\tleaq\t{}(%rip), %rax"
    expect("an address in an operand", asm([lea.format(other)], first), other, "neither")
    got = f"\tmovq\t{UNDEFINED}@GOTPCREL(%rip), %rax"
    expect("an address through the GOT", asm([got], first), UNDEFINED, "neither")
    fill = [iter((other, "0")), iter((INNER, other))]
    for what, words in zip(("in a data object", "in an object that an object names"), fill):
        new = [l.format(next(words)) if "{}" in l else l for l in data]
        expect(f"an address {what}", asm([lea.format(OUTER), *new], first), other, "neither")
    stop = next(l[0] for l in listed if l[1] == "stop" and l[0] in base.code)
    expect("a `stop` function before a return", asm([lea.format(stop)], first), stop, "may reach it")
    loop = [".Ltest_loop:", lea.format(stop), "\tjmp\t.Ltest_loop"]
    expect("a `stop` function in a loop", asm(loop, first), stop, "may reach it")

    for cls in at.CLASSES:
        k = next((k for k, l in enumerate(listed) if l[1] == cls), None)
        if k is None:
            sys.exit(f"address-taken-test.py: no line of the class `{cls}`")
        line, rest = listed[k], listed[:k] + listed[k + 1:]
        expect(f"without a `{cls}` line", text(rest), line[0], "neither")
        expect(f"a `{cls}` line twice", text(listed + [line]), line[0], "twice")
        if cls == "stop":
            expect("`stop` as `never`", text(rest + [[line[0], "never", "a reason"]]), line[0], "does not reach it")
        else:
            expect(f"`{cls}` as `stop`", text(rest + [[line[0], "stop"]]), line[0], "may reach it")
            expect(f"a `{cls}` line without what follows", text(rest + [line[:2]]), line[0])
        if cls in at.NAMED:
            expect(f"`{cls}` with no definition", text(rest + [[line[0], cls, "NoSuchSpec a reason"]]), line[0],
                   "not a definition")
    expect("a class that is none", text(listed + [[other, "maybe", "a reason"]]), other, "no class")
    expect("a line that is not needed", text(listed + [[other, "never", "a reason"]]), other, "not taken")
    print(f"address-taken-test.py: {cases} cases")


if __name__ == "__main__":
    main()
