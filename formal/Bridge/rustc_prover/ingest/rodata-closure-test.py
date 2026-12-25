#!/usr/bin/env python3
"""Mutation tests of `rodata-closure.py --check` on the pinned assembly and the Lean's dump.

Usage: rodata-closure-test.py ASM DUMP
  DUMP: the output of `dump-tables` followed by that of `lake env lean --run cli/DumpJumpTables.lean` (as `rodata.sh`
  joins them)

Each case changes one input (the assembly, the dump or `rodata-contracts.json`), runs the check with
`--fail-on-missing` and expects its exit status and a phrase of its report. The cases:

* the base inputs pass;
* jump tables: a Lean target changed, a Lean target dropped, an extra, a missing, a foreign and a reordered assembly entry,
  a table twice in the assembly, a Lean target outside the table's function, a directive-index target that is not a
  label, a `.LJTI` label the Lean names with no table, the same in a source literal only, and the config's
  `jump_tables` missing, short of one, with an extra or a doubled label, or with `targets`;
* table lists: a Lean list with a label no contract states, a list the config names that the dump lacks, no dump;
* `vtables`: every slot of Wave 1's lists and `claimOnceVtableLabel`'s `call_mut` slot naming another function, a slot
  at another offset, a list or a definition the Lean lacks, a config entry of another form;
* `tableAlign`: a label stated above its alignment in the assembly, by its section's alignment and by its offset after
  other constants, and a label with no data; a lower `.p2align` in the assembly, through the whole check;
* table bytes: a byte changed on either side, a table short or long by a byte, no data under its label;
* `unstated_jump_tables`: a reached table not listed, one no contract reaches, one the Lean states, a label twice; a
  stated table whose `@jt` line is gone;
* `assumes`, on lane B's fixture (`rodata-closure-fixtures/lane-b-9fe3bfaa40.json`, its values read from 9fe3bfaa40 as
  its `derivation` says): `place_value` clean, and failing with a lane B list no contract names or with `.LCPI195_0`
  at 16; `segments::run` not clean, its 85 missing labels the 5 direct reads the fixture lists and 80 others; clean
  without `assumes` (85 missing); with its callees assumed but no entries for them (MISSING), exactly the 5 direct
  reads still missing and none of the 80; with entries not clean (OUT OF SCOPE), with clean entries that fail
  (FAILING); and the rule on synthetic results (covered, a cycle);
* `direct_reads_required` on segments::run (lane B's FixRunRo negative cases): passing with its 4 direct reads stated
  and `.331` unstated, while not clean (its row's clean column empty, the other rows unchanged, OUT OF SCOPE for an
  entry that assumes it); each direct read dropped in turn failing and naming it, with `assumes` too, and only
  reported without the field; the Location not unstated, or loaded, failing; a callee-only label also loaded by the
  entry failing unless stated; a direct read's alignment mismatch failing; `clean: true` still needing the closure;
  non-boolean `clean` or `direct_reads_required` rejected.
"""

import contextlib
import copy
import importlib.util
import io
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("rodata_closure", os.path.join(HERE, "rodata-closure.py"))
rc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rc)

with open(os.path.join(HERE, "rodata-contracts.json"), encoding="utf-8") as f:
    CFG = json.load(f)


def check(asm, cfg: dict, dump: list[str] | None) -> tuple[int, str]:
    """The check's exit status and report (stdout and stderr) on `asm` (an `Asm`), `cfg` and the dump's lines."""
    with tempfile.TemporaryDirectory() as d:
        cp = os.path.join(d, "contracts.json")
        with open(cp, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        out, err = io.StringIO(), io.StringIO()
        try:
            lean = rc.Lean(rc.DEFAULT_LEAN, [os.path.join(HERE, r) for c in cfg["contracts"] for r in c.get("lean", [])])
            if dump is not None:
                dp = os.path.join(d, "tables.tsv")
                with open(dp, "w", encoding="utf-8") as f:
                    f.write("\n".join(dump) + "\n")
                lean.load_dump(dp)
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = rc.mode_check(asm, lean, cp, None, False, True)
        except SystemExit as e:
            return 1, out.getvalue() + err.getvalue() + str(e)
        return code, out.getvalue() + err.getvalue()


def asm_with(lines: list[str], d: str):
    p = os.path.join(d, "mutated.s")
    with open(p, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return rc.Asm(p)


def jt_line(dump: list[str], label: str, src_part: str = "") -> int:
    return next(i for i, ln in enumerate(dump) if ln.startswith("@jt\t") and ln.split("\t")[2] == label
                and src_part in ln.split("\t")[1])


def set_targets(dump: list[str], label: str, f) -> list[str]:
    out = list(dump)
    i = jt_line(out, label)
    tag, src, lab, _, ts = out[i].split("\t")
    new = f(ts.split(" "))
    out[i] = "\t".join([tag, src, lab, str(len(new)), " ".join(new)])
    return out


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    asm_path, dump_path = sys.argv[1:]
    with open(asm_path, encoding="utf-8", errors="replace") as f:
        text = f.read().split("\n")
    with open(dump_path, encoding="utf-8") as f:
        dump = [ln for ln in f.read().split("\n") if ln]
    asm = rc.Asm(asm_path)
    results: list[tuple[str, bool, str]] = []

    def case(name: str, got: tuple[int, str], rc_want: int, phrase: str | None = None) -> str:
        code, rep = got
        ok = code == rc_want and (phrase is None or phrase in rep)
        why = "" if ok else " | " + " | ".join(
            ln.strip() for ln in rep.split("contracts expected clean are not:", 1)[-1].splitlines()[1:7])
        results.append((name, ok, f"rc {code}, want {rc_want}" + (f", phrase {phrase!r}" if phrase else "") + why))
        return rep

    def no_jt(label):
        c = copy.deepcopy(CFG)
        c["jump_tables"] = [t for t in c["jump_tables"] if t["label"] != label]
        return c

    case("base", check(asm, CFG, dump), 0)

    # Jump tables: the Lean's side (the dump).
    case("Lean: .LJTI11_0's last target to block 9",
         check(asm, CFG, set_targets(dump, ".LJTI11_0", lambda ts: ts[:-1] + [".LIsaRHintHashMap_9"])), 1,
         "different targets")
    case("Lean: .LJTI11_0 with 15 targets", check(asm, CFG, set_targets(dump, ".LJTI11_0", lambda ts: ts[:-1])), 1,
         "extra entries")
    case("Lean: a .LJTI12_0 target in another function",
         check(asm, CFG, set_targets(dump, ".LJTI12_0", lambda ts: [".LIsaRHintHashMap_2"] + ts[1:])), 1,
         "not blocks of function 12")
    case("Lean: a .LJTI20_0 directive-index target that is not a label",
         check(asm, CFG, set_targets(dump, ".LJTI20_0", lambda ts: ["?directive13"] + ts[1:])), 1,
         "not blocks of function 20")
    case("Lean: a .LJTI label named with no table",
         check(asm, CFG, dump + ["@jtlabel\t.LJTI77_0\tFixture.decl"]), 1,
         "`.LJTI77_0`: named by `Fixture.decl`")
    gone = [ln for ln in dump if not (ln.startswith("@jt\t") and ln.split("\t")[2] == ".LJTI506_0")]
    case("Lean: .LJTI506_0's hypothesis gone, its label still named", check(asm, CFG, gone), 1,
         "`.LJTI506_0`: named by")
    case("Lean drift: .LJTI506_0 no longer stated, the config still lists it", check(asm, CFG, gone), 1,
         "config `jump_tables` `.LJTI506_0`: no jump-table hypothesis")

    for lab, fn in ((".LJTI469_0", "LayoutOffsetCoords"), (".LJTI627_0", "RunClosure0")):
        case(f"Lean: {lab}'s first target to block 0",
             check(asm, CFG, set_targets(dump, lab, lambda ts: [f".L{fn}_0"] + ts[1:])), 1,
             "different targets: Lean [0 ")
        case(f"Lean: {lab}'s first two targets swapped",
             check(asm, CFG, set_targets(dump, lab, lambda ts: [ts[1], ts[0]] + ts[2:])), 1, "entries reordered")

    # Jump tables: the assembly's side.
    with tempfile.TemporaryDirectory() as d:
        i11 = text.index(".LJTI11_0:")
        i18 = text.index(".LJTI18_0:")
        mut = text[:i11 + 17] + ["\t.long\t.LBB11_11-.LJTI11_0"] + text[i11 + 17:]
        case("asm: a 17th .LJTI11_0 entry", check(asm_with(mut, d), CFG, dump), 1, "extra entries")
        mut = text[:i11 + 16] + text[i11 + 17:]
        case("asm: .LJTI11_0's last entry missing", check(asm_with(mut, d), CFG, dump), 1, "entries missing")
        mut = list(text)
        mut[i11 + 1] = "\t.long\t.LBB12_8-.LJTI11_0"
        case("asm: a .LJTI11_0 entry in another function", check(asm_with(mut, d), CFG, dump), 1,
             "different targets")
        mut = list(text)
        mut[i18 + 1], mut[i18 + 2] = mut[i18 + 2], mut[i18 + 1]
        case("asm: two .LJTI18_0 entries swapped", check(asm_with(mut, d), CFG, dump), 1, "entries reordered")
        for lab in (".LJTI469_0", ".LJTI627_0"):
            i = text.index(lab + ":")
            mut = list(text)
            mut[i + 1] = mut[i + 2]
            case(f"asm: {lab}'s first entry is its second arm's", check(asm_with(mut, d), CFG, dump), 1,
                 "different targets")
            mut = list(text)
            mut[i + 1], mut[i + 2] = mut[i + 2], mut[i + 1]
            case(f"asm: {lab}'s first two entries swapped", check(asm_with(mut, d), CFG, dump), 1, "entries reordered")
        mut = text + text[i18:i18 + 17]
        case("asm: .LJTI18_0 twice", check(asm_with(mut, d), CFG, dump), 1, "2 jump tables under the label")

    # Jump tables: the config's side.
    c = copy.deepcopy(CFG)
    del c["jump_tables"]
    case("config: no jump_tables key", check(asm, c, dump), 1, "with no config `jump_tables` entry")
    case("config: no .LJTI506_0 entry", check(asm, no_jt(".LJTI506_0"), dump), 1,
         "`.LJTI506_0`: a jump table the Lean states, with no config")
    c = copy.deepcopy(CFG)
    c["jump_tables"].append({"label": ".LJTI999_0", "note": "fixture"})
    case("config: an extra label", check(asm, c, dump), 1, "`.LJTI999_0`: no jump-table hypothesis")
    c = copy.deepcopy(CFG)
    c["jump_tables"].append(dict(c["jump_tables"][0]))
    case("config: a label twice", check(asm, c, dump), 1, "lists `.LJTI11_0` twice")
    c = copy.deepcopy(CFG)
    c["jump_tables"][0]["targets"] = [11] * 16
    case("config: targets in the config", check(asm, c, dump), 1, "has `targets`")

    # A `.LJTI` literal in a source the dump does not import.
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "Stray.lean"), "w", encoding="utf-8") as f:
            f.write('def strayJt : Label := ".LJTI77_0"\n')
        lean = rc.Lean(rc.DEFAULT_LEAN)
        dp = os.path.join(d, "tables.tsv")
        with open(dp, "w", encoding="utf-8") as f:
            f.write("\n".join(dump) + "\n")
        lean.load_dump(dp)
        names = rc.function_numbers(asm_path, os.path.join(HERE, "prover-names.txt"))
        _, bad = rc.check_jump_tables(asm, lean, CFG["jump_tables"], names, rc.source_jt_labels([d]))
        results.append(("source: a .LJTI literal no hypothesis of the dump states",
                        any("`.LJTI77_0`: named at" in b for b in bad), f"{len(bad)} failures"))

    # Table lists.
    stray = asm.data[".LCPI5_0"]
    case("Lean: a list label no contract states",
         check(asm, CFG, dump + [f"strayTables\t.LCPI5_0\t16\t{len(stray['bytes'])}\t{bytes(stray['bytes']).hex()}"]),
         1, "Lean list `strayTables`: labels no contract entry states (table-specific omission): .LCPI5_0")
    case("Lean drift: a list the config names is not in the dump",
         check(asm, CFG, [ln for ln in dump if not ln.startswith("oodTables\t")]), 1, "'oodTables' is not in the dump")
    case("no dump", check(asm, CFG, None), 1, "no dump of the Lean")

    # Table bytes, on `.LCPI1159_0` (16 bytes, `weightsOfTables`).
    lab = ".LCPI1159_0"
    row = next(i for i, ln in enumerate(dump) if ln.startswith(f"weightsOfTables\t{lab}\t"))
    name, _, al, n, hx = dump[row].split("\t")

    def with_bytes(b: bytes) -> list[str]:
        return dump[:row] + ["\t".join([name, lab, al, str(len(b)), b.hex()])] + dump[row + 1:]
    data = bytes.fromhex(hx)
    case("Lean: a table byte changed", check(asm, CFG, with_bytes(data[:-1] + bytes([data[-1] ^ 1]))), 1,
         "first difference at byte 15")
    case("Lean: a table one byte short", check(asm, CFG, with_bytes(data[:-1])), 1, "Lean 15 bytes")
    case("Lean: a table one byte long", check(asm, CFG, with_bytes(data + b"\0")), 1, "Lean 17 bytes")
    with tempfile.TemporaryDirectory() as d:
        i = text.index(lab + ":")
        for what, new in (("changed", ["\t.byte\t" + str(data[0] ^ 1), *(f"\t.byte\t{b}" for b in data[1:])]),
                          ("missing", [f"\t.byte\t{b}" for b in data[1:]])):
            end = next(k for k in range(i + 1, len(text)) if not text[k].startswith("\t."))
            case(f"asm: a table byte {what}", check(asm_with(text[:i + 1] + new + text[end:], d), CFG, dump), 1,
                 f"`weightsOfTables` `{lab}`: Lean 16 bytes")
        case("asm: no data under a table's label", check(asm_with(text[:i] + text[end:], d), CFG, dump), 1,
             f"`{lab}`: no data under the label in the assembly")

    # What `clean` does not cover: `unstated_jump_tables`.
    def with_unstated(f) -> dict:
        c = copy.deepcopy(CFG)
        c["unstated_jump_tables"]["labels"] = f(c["unstated_jump_tables"]["labels"])
        return c
    for lab in (".LJTI386_0", ".LJTI664_0"):
        case(f"config: {lab} not in `unstated_jump_tables`",
             check(asm, with_unstated(lambda ls: [x for x in ls if x != lab]), dump), 1,
             f"`{lab}`: a jump table read in")
    for lab, what in ((".LJTI627_0", "a table the Lean states"), (".LJTI484_0", "a table no contract reaches")):
        case(f"config: `unstated_jump_tables` lists {what}",
             check(asm, with_unstated(lambda ls: ls + [lab]), dump), 1,
             f"`unstated_jump_tables` `{lab}`: stated by the Lean, or reached by no contract")
    case("config: `unstated_jump_tables` lists a table twice",
         check(asm, with_unstated(lambda ls: ls + ls[:1]), dump), 1, "` twice")
    gone = [ln for ln in dump if ".LJTI627_0" not in ln]
    c = no_jt(".LJTI627_0")
    case("Lean: .LJTI627_0 no longer stated, `transform`'s vtable still reaches it", check(asm, c, gone), 1,
         "`.LJTI627_0`: a jump table read in")

    # The `vtables` slots and `tableAlign`.
    with tempfile.TemporaryDirectory() as d:
        vt = ".Lanon.1c3fde9392cb6b7d548c96c127253740.7"
        i = text.index(vt + ":")
        i += [k for k, ln in enumerate(text[i:i + 6]) if ln.startswith("\t.quad\t")][2]  # the words at 24, 32 and 40
        mut = list(text)
        mut[i] = "\t.quad\t" + rc.Lean(rc.DEFAULT_LEAN).vtable_list("proveLayerVtables")[1][1]
        case("asm: a dispatch vtable's call slot holds another trampoline", check(asm_with(mut, d), CFG, dump), 1,
             "vtable `proveLayerVtables`: Lean `")
        # Every slot of Wave 1's lists, `claimOnceVtableLabel`'s `call_mut` slot among them, holds another function.
        lean = rc.Lean(rc.DEFAULT_LEAN)
        claim = {"vtable": "claimOnceVtableLabel", "target": "claimOnceClosureLabel", "slot": "vtableCallMut"}
        wave1 = [s for e in ("transformVtables", "rowsVtables", "commitVtables", "mleEvalVtables", "fillEqVtables",
                             "grindVtables", claim) for s in lean.vtable_entry(e)]
        mut = list(text)
        for vt, slot, _ in wave1:  # the slot's own word: an `Fn` closure's vtable holds the function at 32 and at 40
            i = text.index(vt + ":")
            words = [k for k in range(i, i + 6) if text[k].startswith("\t.quad\t")]  # at 24, 32 and 40
            mut[words[(slot - 24) // 8]] = "\t.quad\t_RNvFixture"
        code, rep = check(asm_with(mut, d), CFG, dump)
        bad = [ln for ln in rep.splitlines() if ln.startswith("- **MISMATCH** vtable") and "`_RNvFixture`" in ln]
        named = {(vt, slot) for vt, slot, _ in wave1 for ln in bad if ln.endswith(f"at `{vt}` + {slot}")}
        results.append(("asm: each of Wave 1's 14 vtable slots holding another function fails",
                        code == 1 and len(wave1) == 14 and named == {(vt, slot) for vt, slot, _ in wave1},
                        f"rc {code}, {len(named)} of {len(wave1)} slots named"))

    def with_vtables(name: str, es: list) -> dict:
        c = copy.deepcopy(CFG)
        next(e for e in c["contracts"] if e["name"] == name)["vtables"] = es
        return c
    commit = "prove_execution (commit fragment)"
    wave = ["commitVtables", "transformVtables"]
    case("config: claimOnceVtableLabel at the `call` slot, 40, not 32",
         check(asm, with_vtables(commit, wave + [claim | {"slot": "vtableCall"}]), dump), 1,
         "vtable `claimOnceVtableLabel at vtableCall`: Lean `")
    case("config: a `vtables` slot that is a number, not a Lean definition",
         check(asm, with_vtables(commit, wave + [claim | {"slot": 32}]), dump), 1, "no Lean definition 32 for its `slot`")
    case("config: a `vtables` entry with no slot",
         check(asm, with_vtables(commit, wave + [{k: claim[k] for k in ("vtable", "target")}]), dump), 1,
         "not a list's name nor `vtable`, `target` and `slot`")
    case("config: a vtable list the Lean lacks", check(asm, with_vtables("prove_layer", ["strayVtables"]), dump), 1,
         "Lean vtable list 'strayVtables'")
    with tempfile.TemporaryDirectory() as d:
        i = text.index(".LCPI228_3:")
        k = max(k for k in range(i) if text[k].startswith("\t.p2align"))
        case("asm: .LCPI228_3's `.p2align` 3, not 4, fails the whole check",
             check(asm_with(text[:k] + ["\t.p2align\t3, 0x0"] + text[k + 1:], d), CFG, dump), 1,
             "`tableAlign` .LCPI228_3: stated 16, the assembly gives 8")
    for n, lab, want in ((32, ".LCPI228_3", "stated 32, the assembly gives 16"),
                         (64, ".LCPI1159_8", "stated 64, the assembly gives 32"),
                         (16, ".LCPI999_0", "no data under the label")):
        _, bad = rc.check_table_align(asm, {n: {lab}})
        results.append((f"tableAlign: {lab} at {n} fails", len(bad) == 1 and want in bad[0], f"{bad}"))

    # `assumes`, on lane B's fixture.
    with open(os.path.join(HERE, "rodata-closure-fixtures", "lane-b-9fe3bfaa40.json"), encoding="utf-8") as f:
        fx = json.load(f)
    lean0 = rc.Lean(rc.DEFAULT_LEAN)

    def lines_of(name: str, align: dict[str, int] = fx["lean_align"]) -> list[str]:
        """The dump's lines of lane B's list `name` as its dump-tables prints them: its Lean alignments, and the
        assembly's bytes (the cases test the closure and `assumes`, not the bytes)."""
        out = []
        for lab in fx["lean_lists"][name]:
            b = bytes(asm.data[lab]["bytes"])
            out.append(f"{name}\t{lab}\t{align.get(lab, 1)}\t{len(b)}\t{b.hex()}")
        return out
    pv_dump = dump + lines_of("placeValueTables")
    fdump = pv_dump + lines_of("runRoData")

    def missing_of(rep: str, name: str) -> set[str]:
        """The labels the report lists as missing from contract `name`'s lists."""
        block = section(rep, name).split("**missing from the lists: ", 1)[1].split("\n- ", 1)[0]
        return {ln.split("`")[1] for ln in block.splitlines() if ln.startswith("  - `")}

    def fixture(*entries) -> dict:
        c = copy.deepcopy(CFG)
        for e in entries:
            e = copy.deepcopy(e)
            e["entry"] = fx["lean_labels"][e.pop("entry_def")]
            e.pop("lean")
            c["contracts"].append(e)
            if e["name"] == "cpu::segments::run":
                c["unstated_jump_tables"]["labels"] += [
                    ".LJTI134_0", ".LJTI484_0", ".LJTI484_1", ".LJTI484_2", ".LJTI520_0", ".LJTI520_1"]
        return c

    run_e, pv_e = fx["contracts"]

    def section(rep: str, name: str) -> str:
        return rep.split(f"## {name}\n", 1)[1].split("\n## ", 1)[0]

    case("fixture: place_value clean", check(asm, fixture(pv_e), pv_dump), 0)
    case("fixture: a lane B list no contract names fails", check(asm, fixture(pv_e), fdump), 1,
         "Lean list `runRoData`: labels no contract entry states (table-specific omission): "
         ".LCPI485_0, .LCPI485_1, .LCPI485_2")
    case("fixture: place_value with .LCPI195_0 at 16, not 32, fails",
         check(asm, fixture(pv_e), dump + lines_of("placeValueTables", {".LCPI195_0": 16})), 1,
         "isa::keccak::place_value: 0 missing (), 1 alignment mismatches")
    rep = case("fixture: segments::run not clean", check(asm, fixture(run_e, pv_e), fdump), 0)
    own_missing = section(rep, "cpu::segments::run").split("**missing from the lists: ", 1)[1].split("**")[0]
    direct = set(fx["direct_reads"])
    without = missing_of(rep, "cpu::segments::run")
    callee_only = without - direct
    results.append(("fixture: without assumes, the 5 direct reads and 80 callee-only labels are missing",
                    direct <= without and len(without) == int(own_missing) == 85 and len(callee_only) == 80,
                    f"{len(without)} missing, {len(direct & without)} of the 5 direct, {len(callee_only)} others"))
    seg = asm.resolve(fx["lean_labels"]["segRunLabel"])
    stops = lean0.stops()
    callees = sorted(g for g in asm.calls[seg] if g not in stops and g in asm.reads
                     and asm.labels_of(asm.closure(g, False, stops)[0]))
    clean_run = dict(run_e, clean=True)
    case("fixture: segments::run clean, no assumes", check(asm, fixture(clean_run, pv_e), fdump), 1,
         "cpu::segments::run: " + own_missing + " missing")
    assumed = dict(clean_run, assumes=callees)
    rep = case("fixture: segments::run assumes its callees, no entries for them",
               check(asm, fixture(assumed, pv_e), fdump), 1, "MISSING: no whole-function contract entry")
    # Under `assumes` the callees' labels leave the contract; exactly the 5 direct reads stay missing.
    still = missing_of(rep, "cpu::segments::run")
    results.append(("fixture: under assumes exactly the 5 direct reads stay missing",
                    still == direct and all(lab in asm.reads[seg] for lab in still),
                    f"stay: {', '.join(sorted(still))}"))
    results.append(("fixture: under assumes none of the 80 callee-only labels stays missing",
                    len(callee_only) == 80 and not (callee_only & still), f"{len(callee_only & still)} stay"))

    def with_callees(clean: bool) -> dict:
        c = fixture(assumed, pv_e)
        c["contracts"] += [{"name": f"callee {g[:40]}", "entry": g, "tables": [], "clean": clean} for g in callees]
        return c

    case("fixture: assumed callees' entries not clean", check(asm, with_callees(False), fdump), 1, "OUT OF SCOPE")
    case("fixture: assumed callees' entries clean but failing", check(asm, with_callees(True), fdump), 1, "FAILING")

    # `direct_reads_required` on segments::run (lane B's FixRunRo negative cases, docs/ai/prover-fv/drafts/fix-9a59/
    # FixRunRo-negcases.md, sha256 3fdb7bcb…): its 4 stated direct reads as a list of the dump (lane B states them
    # with `labels`, the same stated set), `.331` an `unstated` panic Location, its 80 callee-only labels not required.
    loc = ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331"
    own4 = sorted(set(fx["direct_reads"]) - {loc})

    def own_list(labs: list[str]) -> list[str]:
        return [f"segRunOwn\t{lab}\t1\t{len(asm.data[lab]['bytes'])}\t{bytes(asm.data[lab]['bytes']).hex()}"
                for lab in labs]

    def direct_cfg(entry_over: dict | None = None, with_loc: bool = True) -> dict:
        e = dict(run_e, tables=["runRoData", "segRunOwn"], direct_reads_required=True)
        e.update(entry_over or {})
        c = fixture(e, pv_e)
        if with_loc:
            c["unstated"] = c.get("unstated", []) + [{"class": "panic Location", "note": "segments::run's, fixture",
                                                      "labels": [loc]}]
        return c

    ddump = fdump + own_list(own4)
    seg_sym = fx["lean_labels"]["segRunLabel"]
    rep = case("direct: segments::run, not clean, its direct reads stated: passes", check(asm, direct_cfg(), ddump), 0,
               "**direct reads required** (`direct_reads_required`, not closure: the entry stays not clean): "
               "0 direct reads not stated; 0 alignment mismatches")
    row = next(ln for ln in rep.splitlines() if ln.startswith("| cpu::segments::run |"))
    results.append(("direct: segments::run is not counted clean (its summary row's clean column is empty)",
                    row.endswith("|  |") and "| 80 |" in row, row))
    results.append(("direct: the `unstated` Location is a gap, not a failure", f"`unstated`): 1: `{loc}`" in rep, ""))
    base_rep = check(asm, CFG, dump)[1]
    rows = lambda r: [ln for ln in r.splitlines() if ln.startswith("| ") and not ln.startswith("| cpu::segments::run")
                      and not ln.startswith("| isa::keccak::place_value")]
    results.append(("direct: the other entries' summary rows are unchanged", rows(base_rep) == rows(rep),
                    f"{len(rows(base_rep))} rows"))
    # The report of the direct reads is in the sections of the entries with the field, and in no other.
    has = {e["name"] for e in CFG["contracts"] if "direct reads required" in section(base_rep, e["name"])}
    want = {e["name"] for e in CFG["contracts"] if e.get("direct_reads_required")}
    n_direct = base_rep.count("direct reads required")
    results.append(("direct: only the entries with the field report direct reads", has == want and n_direct == len(want),
                    f"{n_direct} reports, in {', '.join(sorted(has)) or 'none'}"))
    for lab in own4:
        kind = "load" if lab == ".Lanon.607ba1a7bd7acfc380732952602b524f.15" else "lea"
        phrase = f"cpu::segments::run: `{lab}` ({kind}), a direct read of `{seg_sym}`, not stated"
        case(f"direct: {lab} dropped fails, naming it", check(asm, direct_cfg(), fdump + own_list(
            [x for x in own4 if x != lab])), 1, phrase)
        case(f"direct: {lab} dropped fails under assumes too", check(asm, direct_cfg({"assumes": callees}), fdump +
             own_list([x for x in own4 if x != lab])), 1, phrase)
        case(f"direct: {lab} dropped without direct_reads_required is only reported",
             check(asm, fixture(dict(run_e, tables=["runRoData", "segRunOwn"]), pv_e) | {"unstated": direct_cfg()[
                 "unstated"]}, fdump + own_list([x for x in own4 if x != lab])), 0, "**missing from the lists: 81**")
    case("direct: the Location not in `unstated` fails", check(asm, direct_cfg(with_loc=False), ddump), 1,
         f"cpu::segments::run: `{loc}` (lea), a direct read of `{seg_sym}`, not stated")
    case("direct: with assumes, its direct reads stated: passes", check(asm, direct_cfg({"assumes": callees}), ddump), 0)
    # The 4 stated through `labels` and `lean` (Lean `Label` definitions, as lane B states them), not a dump list.
    with tempfile.TemporaryDirectory() as defs:
        names = {lab: f"segOwn{i}Label" for i, lab in enumerate(own4)}
        with open(os.path.join(defs, "Own.lean"), "w", encoding="utf-8") as f:
            f.write("".join(f'def {n} : Label := "{lab}"\n' for lab, n in names.items()))
        def by_labels(labs: list[str]) -> dict:
            c = direct_cfg({"tables": ["runRoData"], "labels": [names[lab] for lab in labs]})
            next(e for e in c["contracts"] if e["name"] == "cpu::segments::run")["lean"] = [defs]
            return c
        case("direct: the 4 stated through labels and lean: passes", check(asm, by_labels(own4), fdump), 0)
        for dropped in own4:
            kind = "+".join(sorted(asm.reads[seg][dropped][0]))
            case(f"direct: {dropped} dropped from labels fails, naming it",
                 check(asm, by_labels([lab for lab in own4 if lab != dropped]), fdump), 1,
                 f"cpu::segments::run: `{dropped}` ({kind}), a direct read of `{seg_sym}`, not stated")
    # Lane B's Part A case 5, literally (FixRunRo-negcases.md, "Fixture inputs"): its own Lean root, definitions,
    # assembly with LOC_OP = movq and config, clean true. No dump: --fail-on-missing also reports that, and the case
    # asserts the stale-`unstated` line.
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "root", "Runtime"))
        os.makedirs(os.path.join(d, "defs"))
        files = {"root/Tables.lean": 'def tableAlign (l : Label) : Nat :=\n  if l ∈ [".LCPI0_0"] then 16 else 1\n',
                 "root/Runtime/Basic.lean": 'def stopEntries : List Label := [\n    "abort"]\n',
                 "defs/Vt.lean": 'def fixtureVt : Label := ".Lanon.aa.1"\n',
                 "a5.s": "\t.text\n\t.type\t_RNvEntry,@function\n_RNvEntry:\n\tleaq\t.Lanon.aa.1(%rip), %rax\n"
                         "\tmovq\t%rax, 520(%rsp)\n\tmovq\t.Lanon.aa.2(%rip), %rcx\n\tmovq\t%rcx, 432(%rsp)\n\tretq\n"
                         "\t.section\t.data.rel.ro..Lanon.aa.1,\"aw\",@progbits\n\t.p2align\t3, 0x0\n.Lanon.aa.1:\n"
                         "\t.quad\t0\n\t.quad\t8\n\t.quad\t8\n\t.quad\t_RNvShim\n\t.size\t.Lanon.aa.1, 32\n"
                         "\t.section\t.data.rel.ro..Lanon.aa.2,\"aw\",@progbits\n\t.p2align\t3, 0x0\n.Lanon.aa.2:\n"
                         "\t.quad\t.Lanon.aa.3\n\t.asciz\t\"T\\000\\000\\000\\000\\000\\000\\000R\\002\\000\\000,\\000\\000\"\n"
                         "\t.size\t.Lanon.aa.2, 24\n"}
        for p, body in files.items():
            with open(os.path.join(d, p), "w", encoding="utf-8") as f:
                f.write(body)
        cfg = {"contracts": [{"name": "entry", "entry": "_RNvEntry", "tables": [], "labels": ["fixtureVt"],
                              "lean": [os.path.join(d, "defs")], "clean": True}],
               "unstated": [{"class": "panic Location", "note": "spilled, address only", "labels": [".Lanon.aa.2"]}]}
        cp = os.path.join(d, "a5.json")
        with open(cp, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = rc.mode_check(rc.Asm(os.path.join(d, "a5.s")),
                                 rc.Lean(os.path.join(d, "root"), [os.path.join(d, "defs")]), cp, None, False, True)
        want = ("`unstated` labels no contract reads unstated, address only and not as a panic's operand (drop them): "
                ".Lanon.aa.2")
        results.append(("lane B A5: the Location loaded (movq), clean true: exit 1, stale unstated",
                        code == 1 and want in err.getvalue(), f"rc {code}"))
    i_loc = text.index("\tleaq\t.Lanon.fa7bb112913a791c48da4d7d7df50f96.331(%rip), %rax")
    x = sorted(lab for lab in callee_only if lab in asm.data)[0]
    with tempfile.TemporaryDirectory() as d:
        mut = list(text)
        mut[i_loc] = mut[i_loc].replace("leaq", "movq")
        masm = asm_with(mut, d)
        rep = case("direct: the Location loaded (movq at 194644) fails, stale unstated",
                   check(masm, direct_cfg(), ddump), 1, "`unstated` labels no contract reads unstated, address only and "
                   f"not as a panic's operand (drop them): {loc}")
        results.append(("direct: the loaded Location is also a direct read not stated",
                        f"cpu::segments::run: `{loc}` (lea+load), a direct read of `{seg_sym}`, not stated" in rep, ""))
        case("direct: the Location loaded fails on a clean-false entry without the field too",
             check(masm, fixture(dict(run_e, tables=["runRoData", "segRunOwn"]), pv_e) | {"unstated": direct_cfg()[
                 "unstated"]}, ddump), 1, f"not as a panic's operand (drop them): {loc}")
        mut = text[:i_loc + 1] + [f"\tmovq\t{x}(%rip), %rcx"] + text[i_loc + 1:]
        masm = asm_with(mut, d)
        case(f"direct: a callee-only label {x} also loaded by segments::run fails",
             check(masm, direct_cfg({"assumes": callees}), ddump), 1,
             f"cpu::segments::run: `{x}` (load), a direct read of `{seg_sym}`, not stated")
        xd = asm.data[x]
        case(f"direct: that mixed label stated passes", check(masm, direct_cfg({"assumes": callees}), ddump + [
             f"segRunOwn\t{x}\t{xd['align']}\t{len(xd['bytes'])}\t{bytes(xd['bytes']).hex()}"]), 0)
        mut = text[:i_loc + 1] + ["\tvmovaps\t.LCPI485_0(%rip), %ymm1"] + text[i_loc + 1:]
        case("direct: a direct read needing 32 of .LCPI485_0 (stated 16) fails",
             check(asm_with(mut, d), direct_cfg(), ddump), 1,
             f"cpu::segments::run: `.LCPI485_0`, a direct read of `{seg_sym}`, needs 32, stated 16")
    case("direct: clean true with direct_reads_required still needs the closure",
         check(asm, direct_cfg({"clean": True}), ddump), 1, "cpu::segments::run: 80 missing")
    for key, val in (("clean", "direct"), ("clean", 1), ("direct_reads_required", "yes"), ("direct_reads_required", 1)):
        case(f"direct: `{key}`: {val!r} is rejected", check(asm, direct_cfg({key: val}), ddump), 1,
             f"`{key}` is {val!r}, not true or false")
    c = direct_cfg()
    c["contracts"].append({"name": "assumer", "entry_match": "13MerkleBuilder3new", "tables": ["keccakFTables"],
                           "assumes": [seg_sym], "clean": True})
    case("direct: an entry assuming segments::run finds it OUT OF SCOPE (not clean)", check(asm, c, ddump), 1,
         "assumed callee _RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run: OUT OF SCOPE")

    # The rule on synthetic results.
    def res(entry, clean=True, missing=(), assumed=()):
        return dict(entry=entry, clean=clean, missing=list(missing), mism=[], assumed=list(assumed), whole=True)
    _, bad = rc.check_assumes([({"name": "a"}, res("A", assumed=["B"])), ({"name": "b"}, res("B"))])
    results.append(("assumes: a clean passing callee entry covers", not bad, f"{bad}"))
    _, bad = rc.check_assumes([({"name": "a"}, res("A", assumed=["B"])), ({"name": "b"}, res("B", assumed=["A"]))])
    results.append(("assumes: a cycle fails", len(bad) == 2 and all("FAILING" in b for b in bad), f"{bad}"))

    width = max(len(n) for n, _, _ in results)
    for name, ok, detail in results:
        print(f"{'PASS' if ok else 'FAIL'}  {name:<{width}}  {detail}")
    failed = sum(not ok for _, ok, _ in results)
    print(f"{len(results) - failed}/{len(results)} cases pass; segments::run assumes {len(callees)} callees, "
          f"{own_missing} labels missing without them")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
