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
* the jump tables of the image's list `proverRelro`: a target changed, one missing, a table listed twice or not at all,
  a table no proof states and `unstated_jump_tables` does not list (an entry dropped, the key missing, a proof's
  hypothesis gone, a label named elsewhere but not in the list), and an entry whose table a proof states, that is not in
  the list, is listed twice, names another function, has no owner, lacks a field or names other files than the sources;
* table lists: a Lean list with a label no contract states, a list the config names that the dump lacks, no dump;
* `tableAlign` against the assembly: a label's `.p2align` lowered, dropped or with a bound on its padding, bytes under
  another label before it, an unknown directive before it, a smaller entry size in its mergeable section, a label the
  assembly lacks, an alignment above the assembly's for a label at the start and one in the middle of its section, a
  dump that differs from the source, and a source that is not lists of literals; and its readers: a listed label and a
  constant of the config whose reader needs more than `tableAlign` gives, and a listed label no reader needs, reported;
* `vtables`: a `call` slot of the assembly's vtable naming another function, a list the Lean lacks;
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


def check(asm, cfg: dict, dump: list[str] | None, tables: str | None = None) -> tuple[int, str]:
    """The check's exit status and report (stdout and stderr) on `asm` (an `Asm`), `cfg` and the dump's lines, with
    `tables` as the source of `Statement/Tables.lean` when given."""
    with tempfile.TemporaryDirectory() as d:
        cp = os.path.join(d, "contracts.json")
        with open(cp, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        out, err = io.StringIO(), io.StringIO()
        try:
            lean = rc.Lean(rc.DEFAULT_LEAN, [os.path.join(HERE, r) for c in cfg["contracts"] for r in c.get("lean", [])])
            if tables is not None:
                tp = os.path.join(d, "Tables.lean")
                with open(tp, "w", encoding="utf-8") as f:
                    f.write(tables)
                lean._table_align(tp)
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


def set_targets(dump: list[str], label: str, f, kind: str = "@jt") -> list[str]:
    out = list(dump)
    i = next(i for i, ln in enumerate(out) if ln.split("\t")[0] == kind and ln.split("\t")[2] == label)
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

    rep = rep_base = case("base", check(asm, CFG, dump), 0)

    # The jump tables: exactly the 23 the Lean states (lane A's 14, lane B's walks' 5, the setups' 4), each once in the
    # dump, and the 5 of lane B's walks equal to the assembly's entries in order; the image's list is those and
    # the unstated.
    jts = [ln.split("\t")[2] for ln in dump if ln.startswith("@jt\t")]
    walk_jts = {".LJTI484_0": ("ProverX64V3Clmul.Execute.WalkMem.JtAt", 16),
                ".LJTI484_1": ("ProverX64V3Clmul.Execute.WalkMem.JtAt", 4),
                ".LJTI484_2": ("ProverX64V3Clmul.Execute.WalkMem.JtAt", 6),
                ".LJTI520_0": ("ProverX64V3Clmul.Execute.SegRun.SegJtAt", 16),
                ".LJTI520_1": ("ProverX64V3Clmul.Execute.SegRun.SegJtAt", 6)}
    want_jts = {".LJTI11_0", ".LJTI12_0", ".LJTI18_0", ".LJTI18_1", ".LJTI20_0", ".LJTI32_0", ".LJTI188_0",
                ".LJTI188_1", ".LJTI506_0", ".LJTI1183_0", ".LJTI191_0", ".LJTI383_0", ".LJTI469_0", ".LJTI627_0",
                ".LJTI977_0", ".LJTI1108_0", ".LJTI1119_0", ".LJTI1119_1"} | set(walk_jts)
    results.append(("dump: exactly the 23 jump tables, each once", len(jts) == 23 and set(jts) == want_jts,
                    f"{len(jts)} @jt lines, {len(set(jts))} labels"))
    results.append(("config: exactly the 23 jump tables, each once",
                    sorted(t["label"] for t in CFG["jump_tables"]) == sorted(want_jts), ""))
    relro_jts = [ln.split("\t")[2] for ln in dump if ln.startswith("@jtrelro\t")]
    unstated_jts = [t["label"] for t in CFG["unstated_jump_tables"]]
    results.append(("dump: `proverRelro`'s jump tables are the stated and the unstated ones, each once",
                    sorted(relro_jts) == sorted([*want_jts, *unstated_jts]),
                    f"{len(relro_jts)} @jtrelro lines, {len(unstated_jts)} unstated"))
    for lab, (src, n) in walk_jts.items():
        results.append((f"base: {lab} ({src}) equal to the assembly's {n} entries",
                        f"- `{lab}` ({src}): {n} targets equal" in rep, ""))

    # segments::run as lane B states it (rodata-contracts.json: its `labels` and `lean`, `direct_reads_required`,
    # not clean): each of its 4 direct reads dropped from `labels` fails, naming it; without the field it is only
    # reported; its `Location` loaded fails twice.
    run_sym = "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run"
    real_own = {"segWorkerVt": (".Lanon.fa7bb112913a791c48da4d7d7df50f96.13", "lea"),
                "fixVt": (".Lanon.fa7bb112913a791c48da4d7d7df50f96.21", "lea"),
                "cntVt": (".Lanon.fa7bb112913a791c48da4d7d7df50f96.22", "lea"),
                "emptyTableLabel": (".Lanon.607ba1a7bd7acfc380732952602b524f.15", "load")}

    def real_run(drop: str | None = None, flag: bool = True) -> dict:
        c = copy.deepcopy(CFG)
        e = next(e for e in c["contracts"] if e["name"] == "cpu::segments::run")
        if drop:
            e["labels"].remove(drop)
        if not flag:
            del e["direct_reads_required"]
        return c

    results.append(("real: segments::run has direct_reads_required true and clean false",
                    next(e for e in CFG["contracts"] if e["name"] == "cpu::segments::run").get("clean") is False
                    and next(e for e in CFG["contracts"] if e["name"] == "cpu::segments::run")
                    .get("direct_reads_required") is True, ""))
    for name, (lab, kind) in real_own.items():
        case(f"real: {name} dropped from segments::run's labels fails, naming {lab}",
             check(asm, real_run(name), dump), 1,
             f"cpu::segments::run: `{lab}` ({kind}), a direct read of `{run_sym}`, not stated")
    rep = case("real: segWorkerVt dropped without direct_reads_required is only reported",
               check(asm, real_run("segWorkerVt", flag=False), dump), 0, "**missing from the lists: 81**")
    results.append(("real: unmarked, no direct-read diagnostic", "a direct read of" not in rep, ""))
    with tempfile.TemporaryDirectory() as d:
        mut = list(text)
        i = mut.index("\tleaq\t.Lanon.fa7bb112913a791c48da4d7d7df50f96.331(%rip), %rax")
        mut[i] = mut[i].replace("leaq", "movq")
        rep = case("real: the Location loaded (movq at 194644) fails, a direct read",
                   check(asm_with(mut, d), CFG, dump), 1,
                   f"cpu::segments::run: `.Lanon.fa7bb112913a791c48da4d7d7df50f96.331` (lea+load), a direct read of "
                   f"`{run_sym}`, not stated")
        results.append(("real: the Location loaded is also a stale `unstated`",
                        "`unstated` labels no contract reads unstated, address only and not as a panic's operand "
                        "(drop them): .Lanon.fa7bb112913a791c48da4d7d7df50f96.331" in rep, ""))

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
    case("Lean: .LJTI484_2's directive index of entry 0 changed (WalkMem.JtAt)",
         check(asm, CFG, set_targets(dump, ".LJTI484_2", lambda ts: [ts[2]] + ts[1:])), 1,
         "`.LJTI484_2` (ProverX64V3Clmul.Execute.WalkMem.JtAt): different targets, first difference at entry 0")
    case("Lean: .LJTI520_0's targets 0 and 1 swapped (SegRun.SegJtAt)",
         check(asm, CFG, set_targets(dump, ".LJTI520_0", lambda ts: [ts[1], ts[0]] + ts[2:])), 1,
         "`.LJTI520_0` (ProverX64V3Clmul.Execute.SegRun.SegJtAt): entries reordered, first difference at entry 0")
    case("Lean: .LJTI484_0 stated twice", check(asm, CFG, dump + [dump[jt_line(dump, ".LJTI484_0")]]), 1,
         "`.LJTI484_0`: stated by 2 jump-table hypotheses of the dump, not one")
    gone = [ln for ln in dump if not (ln.startswith("@jt\t") and ln.split("\t")[2] == ".LJTI506_0")]
    case("Lean: .LJTI506_0's hypothesis gone, its label still named", check(asm, CFG, gone), 1,
         "`.LJTI506_0`: a jump table of `proverRelro`, but no jump-table hypothesis")
    case("Lean drift: .LJTI506_0 no longer stated, the config still lists it", check(asm, CFG, gone), 1,
         "config `jump_tables` `.LJTI506_0`: no jump-table hypothesis")

    # Jump tables: the image's list.
    def unstated(f) -> dict:
        c = copy.deepcopy(CFG)
        f(c["unstated_jump_tables"])
        return c

    def without(label: str, kinds: tuple[str, ...]) -> list[str]:
        return [ln for ln in dump if not (ln.split("\t")[0] in kinds and label in ln.split("\t")[1:3])]

    neither = "`.LJTI66_0`: a jump table of `proverRelro`, but no jump-table hypothesis"
    entry = "config `unstated_jump_tables` `.LJTI66_0`: "
    case("list: .LJTI66_0's target 0 changed (no proof states it)",
         check(asm, CFG, set_targets(dump, ".LJTI66_0", lambda ts: [ts[1]] + ts[1:], "@jtrelro")), 1,
         "`.LJTI66_0` (proverRelro): different targets, first difference at entry 0")
    case("list: .LJTI1183_0's last target missing",
         check(asm, CFG, set_targets(dump, ".LJTI1183_0", lambda ts: ts[:-1], "@jtrelro")), 1,
         "`.LJTI1183_0` (proverRelro): extra entries")
    case("list: .LJTI11_0's target changed, the proofs' right",
         check(asm, CFG, set_targets(dump, ".LJTI11_0", lambda ts: ts[:-1] + [".LIsaRHintHashMap_9"], "@jtrelro")), 1,
         "`.LJTI11_0` (proverRelro): different targets")
    case("list: .LJTI1119_0's targets right, the proofs' changed",
         check(asm, CFG, set_targets(dump, ".LJTI1119_0", lambda ts: [ts[1]] + ts[1:])), 1, "different targets")
    case("list: .LJTI66_0 twice",
         check(asm, CFG, dump + [ln for ln in dump if ln.startswith("@jtrelro\tproverRelro\t.LJTI66_0\t")]), 1,
         "`.LJTI66_0`: 2 entries of `proverRelro`, not one")
    case("list: no jump table", check(asm, CFG, [ln for ln in dump if not ln.startswith("@jtrelro\t")]), 1,
         "no jump table of `proverRelro` in the dump")
    case("list: .LJTI11_0 not in it", check(asm, CFG, without(".LJTI11_0", ("@jtrelro",))), 1,
         "`.LJTI11_0`: a jump table the proofs state, not in `proverRelro`")
    case("list: .LJTI66_0 not in it", check(asm, CFG, without(".LJTI66_0", ("@jtrelro", "@jtlabel"))), 1,
         entry + "not a jump table of `proverRelro`")
    c = unstated(lambda ts: ts.pop(next(i for i, t in enumerate(ts) if t["label"] == ".LJTI66_0")))
    case("unstated: .LJTI66_0's entry dropped", check(asm, c, dump), 1, neither)
    c = copy.deepcopy(CFG)
    del c["unstated_jump_tables"]
    case("unstated: no key", check(asm, c, dump), 1, neither)
    case("unstated: .LJTI1119_0's hypothesis gone, and its config entry",
         check(asm, no_jt(".LJTI1119_0"), without(".LJTI1119_0", ("@jt",))), 1,
         "`.LJTI1119_0`: a jump table of `proverRelro`, but no jump-table hypothesis")
    line = next(ln for ln in dump if ln.startswith("@jtrelro\tproverRelro\t.LJTI66_0\t"))
    case("unstated: a proof states .LJTI66_0",
         check(asm, CFG, dump + [line.replace("@jtrelro\tproverRelro", "@jt\tFixture")]), 1,
         entry + "a jump-table hypothesis of the dump states its targets")
    i66 = unstated_jts.index(".LJTI66_0")
    ts66 = CFG["unstated_jump_tables"][i66]
    case("unstated: .LJTI66_0 twice", check(asm, unstated(lambda ts: ts.append(dict(ts[i66]))), dump), 1,
         "config `unstated_jump_tables` lists `.LJTI66_0` 2 times")
    for name, new, phrase in [
            ("another function", {"function": "FmtPadIntegral"}, "not a table of the function `FmtPadIntegral`"),
            ("no owner", {"owner": " "}, "no owner"),
            ("a file that does not name it", {"named_in": ["Fixture.lean"]}, "`named_in` is ['Fixture.lean']"),
            ("an unknown field", {"targets": [1]}, "its fields are not")]:
        case(f"unstated: .LJTI66_0, {name}", check(asm, unstated(lambda ts: ts[i66].update(new)), dump), 1,
             entry + phrase)
    # No unstated table is named by a Lean file, so a stated one stands in: unstated, with `named_in` empty.
    c = no_jt(".LJTI627_0")
    c["unstated_jump_tables"].append({**ts66, "label": ".LJTI627_0", "function": "RunClosure0"})
    case("unstated: .LJTI627_0, a Lean file that names it not listed",
         check(asm, c, without(".LJTI627_0", ("@jt",))), 1,
         "config `unstated_jump_tables` `.LJTI627_0`: `named_in` is [], the files that name it are")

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
        _, bad = rc.check_jump_tables(asm, lean, CFG["jump_tables"], CFG["unstated_jump_tables"], names,
                                      rc.source_jt_labels([d]))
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
    warn = "warning: ProverX64V3Clmul/Execute/WalkMem/Contract.lean:12:4: unused variable `x`"
    case("dump: a stray line (a Lean warning) fails", check(asm, CFG, dump + [warn]), 1,
         f"dump line {len(dump) + 1}: {warn}: not a dump record")

    # `tableAlign` against the assembly: `.LCPI195_0` starts a run of its section, `.LCPI228_22` is in the middle of one.
    with open(os.path.join(rc.DEFAULT_LEAN, "Tables.lean"), encoding="utf-8") as f:
        tables = f.read()
    listed = set().union(*rc.Lean(rc.DEFAULT_LEAN).align.values())
    results.append(("tableAlign: every listed label is checked",
                    f"{len(listed)} labels, 0 failures." in rep_base and len(listed) > 0, f"{len(listed)} labels"))
    with tempfile.TemporaryDirectory() as d:
        i195, i22 = text.index(".LCPI195_0:"), text.index(".LCPI228_22:")
        assert text[i195 - 2:i195] == ['\t.section\t.rodata.cst32,"aM",@progbits,32', "\t.p2align\t5, 0x0"]
        head, tail = text[:i195 - 1], text[i195:]
        for name, mut, lab, want, got in [
                (".p2align 4", head + ["\t.p2align\t4, 0x0"] + tail, ".LCPI195_0", 32, 16),
                ("no .p2align", head + tail, ".LCPI195_0", 32, 1),
                (".p2align with a bound", head + ["\t.p2align\t5, 0x0, 8"] + tail, ".LCPI195_0", 32, 1),
                ("16 bytes under another label before it",
                 text[:i195] + [".Lother:", "\t.quad\t.Lother", "\t.zero\t8"] + tail, ".LCPI195_0", 32, 16),
                ("an unknown directive before it", text[:i195] + ["\t.uleb128\t300"] + tail, ".LCPI195_0", 32, 1),
                ("entry size 16", text[:i195 - 2] + ['\t.section\t.rodata.cst32,"aM",@progbits,16'] + text[i195 - 1:],
                 ".LCPI195_0", 32, 16),
                ("8 bytes more in the run before it", text[:i22] + ["\t.zero\t8"] + text[i22:], ".LCPI228_22", 32, 8)]:
            case(f"asm: {lab}, {name}", check(asm_with(mut, d), CFG, dump), 1,
                 f"`tableAlign` `{lab}`: {want}, the assembly gives {got} (section")
        case("asm: .LCPI334_0 gone", check(asm_with([".LCPI334_9:" if ln == ".LCPI334_0:" else ln for ln in text], d),
                                           CFG, dump), 1, "`tableAlign` `.LCPI334_0`: no data under the label")
    for lab, al in [(".LCPI1155_1", 16), (".LCPI1159_1", 16), (".LCPI228_3", 16)]:
        moved = tables.replace(f'"{lab}", ', "", 1).replace(
            'if l ∈ [', f'if l ∈ ["{lab}", ', 1)
        case(f"Lean: {lab} at 32", check(asm, CFG, dump, moved), 1,
             f"`tableAlign` `{lab}`: 32, the assembly gives {al} (section")
    head = "def tableAlign (l : Label) : Nat :=\n  "
    assert head + "if l ∈ [" in tables
    case("Lean: .LCPI1159_8 at 64", check(asm, CFG, dump, tables.replace('".LCPI1159_8", ', "", 1).replace(
        head, head + 'if l ∈ [".LCPI1159_8"] then 64 else ', 1)), 1,
         "`tableAlign` `.LCPI1159_8`: 64, the assembly gives 32 (section")
    case("Lean: .LCPI999_0 listed, no data in the assembly",
         check(asm, CFG, dump, tables.replace("if l ∈ [", 'if l ∈ [".LCPI999_0", ', 1)), 1,
         "`tableAlign` `.LCPI999_0`: no data under the label")
    case("Lean: the dump's alignment of .LCPI195_0 is not the source's",
         check(asm, CFG, [ln.replace("\t.LCPI195_0\t32\t", "\t.LCPI195_0\t16\t") for ln in dump]), 1,
         "`tableAlign` `.LCPI195_0`: 16 in the dump, 32 in the source")
    lower = tables.replace('".LCPI1159_8", ', "", 1).replace('".LCPI1159_4",', '".LCPI1159_4", ".LCPI1159_8",', 1)
    case("Lean: .LCPI1159_8 at 16, its reader a ymm vmovdqa", check(asm, CFG, dump, lower), 1,
         "`tableAlign` `.LCPI1159_8`: 16, an instruction that reads it needs 32")
    unlisted = tables.replace('".LCPI1159_8", ', "", 1)
    case("Lean: .LCPI1159_8 not listed, in a dumped list (`weightsOfTables`)", check(asm, CFG, dump, unlisted), 1,
         "`tableAlign` `.LCPI1159_8`: 32 in the dump, 1 in the source")
    c = copy.deepcopy(CFG)
    c.setdefault("constants", []).append({"label": ".LCPI1159_8"})
    case("Lean: .LCPI1159_8 not listed, a constant of the config", check(asm, c, dump, unlisted), 1,
         "`tableAlign` `.LCPI1159_8`: 1, an instruction that reads it needs 32")
    loose = tables.replace('".LCPI1159_4",', '".LCPI1159_4", ".LCPI1159_5",', 1)
    results.append(("tableAlign: a listed label no reader needs is reported", "`.LCPI1159_5`" in check(
        asm, CFG, dump, loose)[1].split("No instruction needs the alignment listed for: ", 1)[1].split("\n", 1)[0], ""))
    case("Lean: a list tableAlign names is not read", check(asm, CFG, dump, tables.replace(
        "def tableAlign (l : Label) : Nat :=", "def tableAlign (l : Label) : Nat :=\n  if l ∈ more then 32 else", 1)), 1,
        "`tableAlign` is not a chain of")

    # The vtable lists' `call` slots.
    with tempfile.TemporaryDirectory() as d:
        vt = ".Lanon.1c3fde9392cb6b7d548c96c127253740.7"
        i = text.index(vt + ":")
        i += [k for k, ln in enumerate(text[i:i + 6]) if ln.startswith("\t.quad\t")][2]  # the words at 24, 32 and 40
        mut = list(text)
        mut[i] = "\t.quad\t" + rc.Lean(rc.DEFAULT_LEAN).vtable_list("proveLayerVtables")[1][1]
        case("asm: a dispatch vtable's call slot holds another trampoline", check(asm_with(mut, d), CFG, dump), 1,
             "vtable `proveLayerVtables`: Lean `")
    c = copy.deepcopy(CFG)
    next(e for e in c["contracts"] if e["name"] == "prove_layer")["vtables"] = ["strayVtables"]
    case("config: a vtable list the Lean lacks", check(asm, c, dump), 1, "Lean vtable list 'strayVtables'")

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
    # Lane A's cases on lane B's fixture: the config and the dump without lane B's entries, lists and Location group.
    loc = ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331"
    lane_b = {"cpu::segments::run", "isa::keccak::place_value"}
    base_cfg = copy.deepcopy(CFG)
    base_cfg["contracts"] = [e for e in base_cfg["contracts"] if e["name"] not in lane_b]
    base_cfg["unstated"] = [g for g in base_cfg["unstated"] if loc not in g["labels"]]
    dump_a = [ln for ln in dump if not ln.startswith(("runRoData\t", "placeValueTables\t"))]
    pv_dump = dump_a + lines_of("placeValueTables")
    fdump = pv_dump + lines_of("runRoData")

    def missing_of(rep: str, name: str) -> set[str]:
        """The labels the report lists as missing from contract `name`'s lists."""
        block = section(rep, name).split("**missing from the lists: ", 1)[1].split("\n- ", 1)[0]
        return {ln.split("`")[1] for ln in block.splitlines() if ln.startswith("  - `")}

    def fixture(*entries) -> dict:
        c = copy.deepcopy(base_cfg)
        for e in entries:
            e = copy.deepcopy(e)
            e["entry"] = fx["lean_labels"][e.pop("entry_def")]
            e.pop("lean")
            c["contracts"].append(e)
        return c

    run_e, pv_e = fx["contracts"]

    def section(rep: str, name: str) -> str:
        return rep.split(f"## {name}\n", 1)[1].split("\n## ", 1)[0]

    case("fixture: place_value clean", check(asm, fixture(pv_e), pv_dump), 0)
    case("fixture: a lane B list no contract names fails", check(asm, fixture(pv_e), fdump), 1,
         "Lean list `runRoData`: labels no contract entry states (table-specific omission): "
         ".LCPI485_0, .LCPI485_1, .LCPI485_2")
    case("fixture: place_value with .LCPI195_0 at 16, not 32, fails",
         check(asm, fixture(pv_e), dump_a + lines_of("placeValueTables", {".LCPI195_0": 16})), 1,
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
    base_rep = check(asm, base_cfg, dump_a)[1]
    rows = lambda r: [ln for ln in r.splitlines() if ln.startswith("| ") and not ln.startswith("| cpu::segments::run")
                      and not ln.startswith("| isa::keccak::place_value")]
    results.append(("direct: the other entries' summary rows are unchanged", rows(base_rep) == rows(rep)
                    and "## cpu::segments::run\n" not in base_rep, f"{len(rows(base_rep))} rows"))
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
             f"segRunOwn\t{x}\t{lean0.table_align(x)}\t{len(xd['bytes'])}\t{bytes(xd['bytes']).hex()}"]), 0)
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
