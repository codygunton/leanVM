#!/usr/bin/env python3
"""Every control-flow edge of the pool's code between places in different phases, against `Gen.Ev`'s arms
(the pool's invariant, `Inv/EDGES.md`).

Run from `formal/Proofs/lean_prover_asm` (after a build of the imported modules):

    python3 scripts/phase-edges.py            # the table, markdown, on stdout

`PHASES` is the x86 `Cls.ph` at each directive of the workers' loop `W`, `drain` `D` and one site's dispatch `E`
(`execute_once`, the shape all 71 dispatches share): a phase, or alternatives `a|b` that the state's registers pick
(after a load of a pool word), `none` (a place no phase stands on: a claim, an excluded path, a landing pad), `pre`
(thread 0 before `S0` or after `out`: not in the invariant). In `drain`, `leave` is `exit` for a worker and `close` for
thread 0 (`Cls.wk`, read off `drain`'s return address). A callee outside the regions is read at the phase of its
return place (`Cls.ph` at a call's target reads the return address), so a call is an edge to the next directive; a
call that does not return is an edge to a stop entry, read the same way.

For each edge and each pair of phases it can join, the script looks for the arm of `Gen.Ev` (`Inv/Gen/Site.lean`) that
allows it, checking the instruction the arm needs (a load of the generation, a locked step on the entry word, ...).
A pair that cannot happen is listed in `INFEASIBLE` with the fact that rules it out. The script exits 1 on a pair
with no arm and no such fact (an EDGE WITHOUT AN ARM: `Classified.ev` is false there), and lists every arm no edge
uses.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("load_classes", os.path.join(HERE, "load-classes.py"))
lc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lc)


def rng(a, b, ph):
    return {i: ph for i in range(a, b + 1)}


PHASES = {
    "W": {
        **rng(0, 51, "start"), **rng(52, 53, "idle|gated"), **rng(54, 64, "idle"), **rng(64, 65, "idle|gated"),
        **rng(66, 91, "idle"), **rng(92, 93, "none"), **rng(94, 103, "idle"), **rng(104, 105, "idle|gated"),
        106: "gated", **rng(107, 146, "none"),
        **rng(147, 179, "idle"), **rng(180, 187, "none"), **rng(188, 191, "idle"), **rng(192, 193, "idle|gated"),
        **rng(194, 201, "gated"), 202: "gated|take", **rng(203, 204, "take"), 205: "exit", **rng(206, 207, "idle"),
        **rng(208, 209, "idle|gated"), 210: "gated", **rng(211, 239, "none"), **rng(240, 251, "start"),
        **rng(252, 281, "none"), **rng(282, 283, "idle|start"), **rng(284, 285, "none"),
    },
    "D": {
        **rng(0, 20, "take"), **rng(21, 23, "take|leave"), **rng(24, 48, "take"), **rng(49, 56, "got"),
        **rng(57, 57, "take"), **rng(58, 59, "take|leave"), **rng(60, 84, "take"), **rng(85, 92, "got"),
        93: "take", **rng(94, 95, "take|leave"), **rng(96, 104, "leave"), **rng(105, 211, "none"),
    },
    "E": {
        **rng(231, 285, "pre"), 286: "st0", 287: "st1", 288: "st2", 289: "bump", **rng(290, 296, "wake"),
        **rng(297, 299, "take"), **rng(300, 307, "close"), 308: "close|wait", **rng(309, 311, "wait"),
        **rng(312, 313, "wait|out"), **rng(314, 317, "wait"), **rng(318, 319, "wait|out"), 320: "out",
        **rng(321, 417, "pre"), **rng(418, 447, "wake"), **rng(448, 450, "pre"),
    },
}

# Callees that do not return (a stop entry, or a panic's path to one).
NORET = r"panic|abort|expect_failed|exhausted|4fail|handle_error|Unwind_Resume|resume_unwind|PanicGuard"

# (region, from, to) → {(p, p') or "*": the fact that rules the pair out}.
GHOST = "the start ghost (item 2: the start's relational slot)"
INFEASIBLE = {
    ("W", 16, 252): {"*": GHOST + ": `WORKER_ID` < the array's length"},
    ("W", 28, 282): {("start", "idle"): GHOST + ": R15 is the TLS block, not `rsp + 32`"},
    ("W", 84, 282): {("idle", "start"): "idle's facts: R15 = `rsp + 32` (set at 47, not written after)"},
    ("W", 71, 214): {"*": "`PlaceFact .idleCF`: CF set (`[rsp+8]` < RSI, the array's length: `LoopOk`, `.idleL` at 70)"},
    ("W", 97, 218): {"*": "`PlaceFact .idleCF`: CF set (`[rsp+8]` < RSI, the array's length: `LoopOk`, `.idleL` at 96)"},
    ("W", 82, 107): {"*": "idle's facts: `CURRENT` = the worker's record + 16, above 2 (private; `LoopOk`, the start "
                          "ghost sets it, HANDOFF 4f)"},
    ("W", 91, 92): {"*": "idle's facts: ZF clear at 90-91 (the `Arc` count's `lock dec` at 89 leaves it ≥ 1: the "
                         "count is ≥ 2 from the `lock inc` at 83, `CntFact`), so `drop_slow` (92-93) is at no phase"},
    ("D", 10, 105): {"*": "take's facts: the job pointer `p+512` is not null (read-only, `RoAg`)"},
    ("D", 16, 110): {"*": "`TOPOLOGY`'s `Once` word reads complete (read-only, `RoAg`)"},
    ("D", 27, 113): {"*": "`TOPOLOGY`'s count is not 0 (read-only, `RoAg`)"},
    ("E", 292, 560): {"*": "the array's length `p+584` is not 0 (read-only, `RoAg`)"},
}

# After a compare of the loaded value, a branch picks one alternative: (region, directive) → (taken, fallthrough).
PICK = {
    ("W", 53): ("gated", "idle"), ("W", 65): ("gated", "idle"), ("W", 105): ("idle", "gated"),
    ("W", 193): ("idle", "gated"), ("W", 209): ("idle", "gated"), ("W", 202): ("gated", "take"),
    ("D", 23): ("leave", "take"), ("D", 59): ("leave", "take"), ("D", 95): ("take", "leave"),
    ("E", 308): ("close", "wait"), ("E", 313): ("out", "wait"), ("E", 319): ("wait", "out"),
}

GEN = r"\(mov r\w+:64 \[r1[45]\+0\]\)"
ARMS = [
    # (name, from, to, instruction regex or None)
    ("start stays", "start", "start", None),
    ("start→idle (load of the generation)", "start", "idle", GEN),
    ("start→gated (load of the generation)", "start", "gated", GEN),
    ("idle stays", "idle", "idle", None),
    ("idle→gated (load of the generation)", "idle", "gated", GEN),
    ("gated stays", "gated", "gated", None),
    ("gated→idle", "gated", "idle", None),
    ("gated→take (locked step on the entry word)", "gated", "take", r"\(lock \(LockOp\.cmpxchg rcx:64\) \[r14\+256\]\)"),
    ("take stays", "take", "take", None),
    ("take→got (the counter's xadd)", "take", "got", r"\(lock \(LockOp\.xadd rsi:64\) \[rbx\+128\]\)"),
    ("take→exit/close (a load of the counter)", "take", "leave", r"\(mov r\w+:64 \[rbx\+128\]\)"),
    ("got stays", "got", "got", None),
    ("got→claim (the call)", "got", "none", r"\(call \(RelRegOrMem\.reg r13:64\)\)"),
    ("got→exit/close (a ticket past the tasks)", "got", "leave", None),
    ("exit stays / leave stays", "leave", "leave", None),
    ("exit stays", "exit", "exit", None),
    ("close stays", "close", "close", None),
    ("exit→idle (locked step on exited)", "exit", "idle", r"\(lock \(LockOp\.inc\) \[r14\+384\]\)"),
    ("st0→st1 (store to the counter)", "st0", "st1", r"\(mov \[r15\+128\] \$0"),
    ("st1→st2 (store to exited)", "st1", "st2", r"\(mov \[r15\+384\] \$0"),
    ("st2→bump (store to the entry word)", "st2", "bump", r"\(mov \[r15\+256\] \$0"),
    ("bump→wake (locked step on the generation)", "bump", "wake", r"\(lock \(LockOp\.inc\) \[r15\+0\]\)"),
    ("wake stays", "wake", "wake", None),
    ("wake→take", "wake", "take", None),
    ("close→wait (locked step on the entry word)", "close", "wait", r"\(lock \(LockOp\.cmpxchg rdx:64\) \[r15\+256\]\)"),
    ("wait stays", "wait", "wait", None),
    ("wait→out (load of exited)", "wait", "out", r"\(mov rcx:64 \[r15\+384\]\)"),
]


def transparent(d):
    return d.startswith("label ") or d.startswith("align ")


def edges(name, ds):
    """(from, to, how) for every instruction of the region; `to` is (region, directive), `STOP`, or `RET`."""
    idx = {i: d for i, d in ds}
    labels = {}
    for i, d in ds:
        m = re.match(r'label "([^"]+)"', d)
        if m:
            labels[m.group(1)] = i
    out = []
    for i, d in ds:
        if transparent(d) or i not in PHASES[name]:
            continue
        nxt = (name, i + 1)
        tgt = re.search(r'"(\.L[^"]+)"|<(\.L[^>]+)>', d)
        t = tgt and (tgt.group(1) or tgt.group(2))
        # a data label (`.Lanon.<hash>.<n>`, no `_`) is no jump target: only jumps read `tl`
        tl = (name, labels[t]) if t in labels else (name, int(t.rsplit("_", 1)[1]) if t and "_" in t else None)
        if "(jmp <" in d:
            out.append((i, tl if t in labels else ("?", t), "jmp"))
        elif "(jcc " in d:
            out.append((i, tl if t in labels else (name, int(t.rsplit("_", 1)[1])), "taken"))
            out.append((i, nxt, "fall"))
        elif "(call " in d:
            if name == "D" and "(call (RelRegOrMem.reg r13:64))" in d:
                out.append((i, ("CLAIM", i + 1), "call of the claim (back at `take`: `Claims.done`)"))
            elif "parallel5drain" in d:
                out.append((i, ("D", 1), "call drain"))
                out.append((i, ("RETTO", i + 1), "drain returns"))
            elif re.search(NORET, d):
                out.append((i, nxt, "call (no return: a stop, read at its return place)"))
            else:
                out.append((i, nxt, "call (returns)"))
        elif "(ret)" in d:
            out.append((i, "RET", "ret"))
        elif "(ud2)" in d:
            pass
        else:
            out.append((i, nxt, "next"))
    return out, idx


def resolve(name, j, idx):
    """The first instruction at or after directive `j` (labels and alignment are no step)."""
    while j in idx and transparent(idx[j]):
        j += 1
    return j


def alts(ph):
    return ph.split("|")


def arm_for(p, q, d):
    for a, f, t, rx in ARMS:
        if (f, t) == (p, q) and (rx is None or re.search(rx, d)):
            return a
    return None


def main():
    regions = lc.dump()
    rows, holes, used = [], 0, set()
    for name in ("W", "D", "E"):
        ds = [(i, d) for i, d in regions[name]]
        es, idx = edges(name, ds)
        for i, to, how in es:
            if to == "RET":
                targets = [("W", 205, "exit"), ("E", 300, "close")]
                src = [("leave", "exit"), ("leave", "close")]
                for (rg, j, ph), (p, pp) in zip(targets, src):
                    q = PHASES[rg][resolve(rg, j, dict(regions[rg]))]
                    ok = q == pp
                    rows.append((name, i, f"{rg} {j}", how, f"{p}→{q}", "stays" if ok else "**NO ARM**"))
                    holes += not ok
                continue
            if to[0] == "RETTO":
                continue
            rg, j = to
            if rg == "?" or j is None:
                continue
            src = PHASES[name][i]
            if all(p in ("none", "pre", "out") for p in alts(src)):
                continue  # no obligation from a place no phase stands on, nor from `out` (`Ev .out` is `True`)
            if rg == "CLAIM":
                a = arm_for(src, "none", idx[i])
                used.add(a)
                rows.append((name, i, "claim", how, f"{src}→none", a or "**NO ARM**"))
                holes += a is None
                continue
            pidx = dict(regions[rg])
            j0, j = j, resolve(rg, j, pidx)
            dst = PHASES[rg].get(j)
            if (name, i, j0) in INFEASIBLE:
                j = j0
            if dst is None:
                if rg == name and (name, i, j) in INFEASIBLE:
                    rows.append((name, i, f"{rg} {j}", how, f"{src}→(outside)", "infeasible: " + INFEASIBLE[(name, i, j)]["*"]))
                else:
                    rows.append((name, i, f"{rg} {j}", how, f"{src}→(outside the regions)", "**NO ARM**"))
                    holes += 1
                continue
            d = idx[i]
            pick = PICK.get((name, i))
            for p in alts(src):
                for q in alts(dst):
                    if p in ("none", "pre", "out"):
                        continue  # no obligation from a place no phase stands on, nor from `out`
                    if src == dst and "|" in src and how == "next" and p != q:
                        continue  # the registers that pick the alternative are not written between the two places
                    if pick and len(alts(dst)) > 1 or pick and how in ("taken", "fall", "jmp"):
                        want = pick[0] if how == "taken" else pick[1]
                        if q != want and len(alts(dst)) > 1:
                            continue  # the branch picks the other alternative
                        if p != want and len(alts(src)) > 1:
                            continue
                    inf = INFEASIBLE.get((name, i, j), {})
                    why = inf.get("*") or inf.get((p, q))
                    if why:
                        rows.append((name, i, f"{rg} {j}", how, f"{p}→{q}", "infeasible: " + why))
                        continue
                    if p == q:
                        continue  # a stay: each stay arm asks only what the step writes
                    a = arm_for(p, q, d)
                    if rg == "D" and q == "leave" and p == "got":
                        a = arm_for(p, q, d)
                    if a:
                        used.add(a)
                        rows.append((name, i, f"{rg} {j}", how, f"{p}→{q}", a))
                    else:
                        holes += 1
                        rows.append((name, i, f"{rg} {j}", how, f"{p}→{q}", "**NO ARM**"))
    print("| region | directive | to | how | phases | arm |")
    print("| --- | --- | --- | --- | --- | --- |")
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")
    unused = [a for a, f, t, _ in ARMS if f != t and a not in used and "stays" not in a]
    print(f"\n{holes} edge(s) without an arm.")
    print("\nArms no edge uses: " + (", ".join(unused) if unused else "none") + ".")
    sys.exit(1 if holes else 0)


if __name__ == "__main__":
    main()
