#!/bin/sh
# Which functions of the C library does the pinned prover call?
#
# The thread model names the C library's functions that the pin calls in three groups (`Design/X64.lean`):
# - C: those with their own clause of `LibContracts` (`memcpy`, `memmove`, `memset`, `bcmp`, `__tls_get_addr`,
#   `__errno_location`, the futex's `syscall(202, ...)`, a worker's start's pthread and `atexit` calls, the
#   allocator, `pthread_create` as `Spawn`) and the stop entries `abort` and `_Unwind_Resume`;
# - A: the other functions called on a path without a panic, each a row of `otherRows` (`OtherCalls`);
# - B: those reached only behind a panic, a backtrace, a thread's end or an abort, with no clause.
# This scan lists every external function symbol of the pinned assembly (one named with `@PLT` or `@GOTPCREL` and
# defined nowhere in the file) with its number of references, and every call of `syscall` (directly, through its GOT
# slot, or through a register that every path into the call loads with its GOT slot) by its number: the constant that
# every path into the call puts in `%edi`. It checks them against `lib-calls-expected.txt`, next to this script, one
# line per symbol (`group`, name, references) and per syscall number (`group`, `syscall N`, call sites), and checks
# that the A lines are `otherRows` of `Design/X64.lean` (names, and for `syscall` the number) and that no B function
# is an entry the contracts name (`libEntries`, `startLabels`; `syscall`'s other numbers have no clause), and that
# every entry the contracts name (`libEntries`, with `startLabels`, `otherRows` and `glibcAlloc` of `LibApart.lean`)
# is an external function symbol of the pin, so that `TextOk.entries` is not vacuous of a name the pin lacks.
# A text check of the assembly, not a proof. Exit 0 when the findings are the list; 1 when they differ (a call of a
# new function, a function no longer called, a new syscall number, or `otherRows` changed without the list), printing
# each difference, which needs the groups reviewed against `Design/X64.lean` (LIB_SCAN_WRITE=1 writes the symbol
# lines, each in the group the list gives it, a new one in group `?`); 2 when a `syscall` call's number is not one
# constant or a file is missing. LIB_SCAN_ASM names another assembly file (for a mutation test).
set -eu
asm=${LIB_SCAN_ASM:-$(dirname "$0")/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
expected=$(dirname "$0")/lib-calls-expected.txt
x64=$(dirname "$0")/../ProverX64V3Clmul/Runtime/Threads/Design/X64.lean
[ -f "$asm" ] || { echo "lib-calls-scan: no $asm" >&2; exit 2; }
[ -f "$x64" ] || { echo "lib-calls-scan: no $x64" >&2; exit 2; }
libapart=$(dirname "$x64")/../LibApart.lean
[ -f "$libapart" ] || { echo "lib-calls-scan: no $libapart" >&2; exit 2; }
exec python3 - "$asm" "$expected" "$x64" "$libapart" << 'EOF'
import os, re, sys
from collections import Counter

def die(msg):
    print("lib-calls-scan: " + msg, file=sys.stderr)
    sys.exit(2)

path, exp_path, x64_path, libapart_path = sys.argv[1:5]
lines = open(path, encoding="utf-8", errors="replace").read().split("\n")

def parse(i):
    s = re.sub(r"\s+#.*$", "", lines[i].strip())
    parts = s.split(None, 1)
    if parts[0] == "lock" and len(parts) > 1:
        sub = parts[1].split(None, 1)
        return "lock " + sub[0], (sub[1] if len(sub) > 1 else "")
    return parts[0], (parts[1] if len(parts) > 1 else "")

def is_ins(i):
    s = lines[i].strip()
    return bool(s) and not s.startswith((".", "#")) and not re.match(r"^[\w.$]+:", s)

# Labels, functions, jump-table targets, landing pads, jumps.
defs, funcs, jt_targets, landing = set(), set(), set(), set()
for ln in lines:
    m = re.match(r"^([A-Za-z_.$][\w.$]*):", ln)
    if m:
        defs.add(m.group(1))
    m = re.match(r"\s*\.type\s+([^,\s]+),@function", ln)
    if m:
        funcs.add(m.group(1))
    m = re.match(r"\s*\.long\s+(\.L\w+)-\.LJTI\w+$", ln)
    if m:
        jt_targets.add(m.group(1))
    m = re.match(r"\s*\.uleb128\s+(\.L\w+)-\.Lfunc_begin\d+$", ln)
    if m:
        landing.add(m.group(1))
jumps_to = {}
for i in range(len(lines)):
    if is_ins(i):
        mnem, ops = parse(i)
        if mnem.startswith("j") and ops.startswith(".L"):
            jumps_to.setdefault(ops.strip(), []).append(i)

REG64 = {}
for r in ["ax", "bx", "cx", "dx", "si", "di", "bp", "sp"]:
    for n in ["r" + r, "e" + r, r, r[0] + "l" if r[1] == "x" else r + "l"]:
        REG64[n] = "r" + r
for k in range(8, 16):
    for suf in ["", "d", "w", "b"]:
        REG64["r%d%s" % (k, suf)] = "r%d" % k
IMPLICIT = {"cpuid": {"rax", "rbx", "rcx", "rdx"}, "mulq": {"rax", "rdx"}, "cqto": {"rdx"}, "cltq": {"rax"},
            "cqo": {"rdx"}, "divq": {"rax", "rdx"}, "idivq": {"rax", "rdx"}, "rdtsc": {"rax", "rdx"},
            "divl": {"rax", "rdx"}, "idivl": {"rax", "rdx"}, "mull": {"rax", "rdx"}, "cltd": {"rdx"}}
CALLER_SAVED = {"rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"}

def dest_reg(mnem, ops):
    """64-bit registers an instruction writes (approximately: the last operand, implicit writes, calls)."""
    mnem = mnem.removeprefix("lock ")
    out = set(IMPLICIT.get(mnem, ()))
    if mnem.startswith("call"):
        out |= CALLER_SAVED
    if mnem.startswith(("cmp", "test", "push", "j", "ret", "call", "bt")) and not mnem.startswith(("btr", "bts", "btc")):
        return out
    m = re.search(r"%(\w+)\s*$", ops)
    if m and m.group(1) in REG64:
        out.add(REG64[m.group(1)])
    if mnem.startswith(("xchg", "xadd", "cmpxchg")):
        for r in re.findall(r"%(\w+)", ops):
            if r in REG64:
                out.add(REG64[r])
        if mnem.startswith("cmpxchg"):
            out.add("rax")
    return out

def reg_vals(i, reg, depth=0, visited=None):
    """The values reg holds just before line i, as a set of ("imm", N) and ("sym", S), over every path into i
    within a few blocks back; None when some path gives another value or leaves the function (as
    `between-calls-scan.sh`)."""
    visited = set() if visited is None else visited
    j = i - 1
    while j >= 0:
        if re.match(r"^[\w.$]+:", lines[j]):
            labs, k = [], j
            while k >= 0 and (re.match(r"^[\w.$]+:", lines[k]) or not lines[k].strip() or lines[k].strip().startswith((".", "#"))):
                if re.match(r"^[\w.$]+:", lines[k]):
                    labs.append(lines[k].split(":")[0])
                k -= 1
            if depth > 8 or any(l in funcs or l in jt_targets or l in landing for l in labs):
                return None
            if (j, reg) in visited:
                return set()
            visited.add((j, reg))
            preds = [p for l in labs for p in jumps_to.get(l, [])]
            if k >= 0 and parse(k)[0] not in ("jmp", "jmpq", "retq", "ret", "ud2"):
                preds.append(k + 1)
            out = set()
            for p in preds:
                v = reg_vals(p, reg, depth + 1, visited)
                if v is None:
                    return None
                out |= v
            return out
        if is_ins(j):
            mnem, ops = parse(j)
            if mnem.startswith("ret"):
                return None
            if reg in dest_reg(mnem, ops):
                if mnem.startswith("call"):
                    return None
                m = re.match(r"(?:([\w.$]+)@GOTPCREL|([\w.$]+))\(%rip\), %(\w+)$", ops)
                if mnem in ("movq", "leaq") and m and (mnem == "movq") == bool(m.group(1)) and REG64.get(m.group(3)) == reg:
                    return {("sym", m.group(1) or m.group(2))}
                m = re.match(r"\$(-?\d+), %(\w+)$", ops)
                if mnem in ("movl", "movq") and m and REG64.get(m.group(2)) == reg:
                    return {("imm", int(m.group(1)))}
                m = re.match(r"%(\w+), %(\w+)$", ops)
                if mnem in ("movl", "movq") and m and m.group(1) in REG64 and REG64.get(m.group(2)) == reg:
                    return reg_vals(j, REG64[m.group(1)], depth, visited)
                return None
        j -= 1
    return None

def one(vals, kind):
    return next(iter(vals))[1] if vals and len(vals) == 1 and next(iter(vals))[0] == kind else None

# The external function symbols and their references.
refs = Counter()
for i in range(len(lines)):
    if not is_ins(i):
        continue
    for m in re.finditer(r"([A-Za-z_.$][\w.$]*)@(?:PLT|GOTPCREL)", lines[i]):
        if m.group(1) not in defs:
            refs[m.group(1)] += 1

# The calls of `syscall`, by number.
sys_sites, unknown = Counter(), []
for i in range(len(lines)):
    if not is_ins(i):
        continue
    mnem, ops = parse(i)
    if not (mnem.startswith("call") or mnem in ("jmp", "jmpq")):
        continue
    tgt = ops.strip()
    if re.match(r"\*?syscall(@PLT|@GOTPCREL\(%rip\))?$", tgt):
        pass
    else:
        r = re.match(r"\*%(\w+)$", tgt)
        if not (r and REG64.get(r.group(1)) and one(reg_vals(i, REG64[r.group(1)]), "sym") == "syscall"):
            continue
    n = one(reg_vals(i, "rdi"), "imm")
    if n is None:
        unknown.append(i + 1)
    else:
        sys_sites[n] += 1
if unknown:
    die("a syscall call whose number is not one constant, at asm %s" % ",".join(map(str, unknown)))

found = {name: refs[name] for name in refs if name != "syscall"}
found.update({"syscall %d" % n: c for n, c in sys_sites.items()})

# `otherRows`, `libEntries` and `startLabels` of the thread model.
x64 = open(x64_path, encoding="utf-8").read()
m = re.search(r"^def otherRows : List OtherRow :=\n(.*?)\]\n", x64, re.S | re.M)
if not m:
    die("no otherRows in %s" % x64_path)
rows = set()
for name, num in re.findall(r"⟨\"([\w.$]+)\", (none|some \d+),", m.group(1)):
    rows.add(name if num == "none" else "%s %s" % (name, num.split()[1]))
entries = set()
for d in ("libEntries", "startLabels"):
    m = re.search(r"^def %s : List Label :=\n(.*?)\n\n" % d, x64, re.S | re.M)
    if not m:
        die("no %s in %s" % (d, x64_path))
    entries |= set(re.findall(r"\"([\w.$]+)\"", m.group(1)))
m = re.search(r"^def glibcAlloc : AllocEntries := ⟨(.*?)⟩", open(libapart_path, encoding="utf-8").read(), re.M)
if not m:
    die("no glibcAlloc in %s" % libapart_path)
named = entries | set(re.findall(r"\"([\w.$]+)\"", m.group(1))) | {n.split()[0] for n in rows}

if not os.path.isfile(exp_path) and "LIB_SCAN_WRITE" not in os.environ:
    die("no %s" % exp_path)
listed = {}
if os.path.isfile(exp_path):
    for ln in open(exp_path, encoding="utf-8").read().split("\n"):
        if not ln or ln.startswith("#"):
            continue
        g, name, c = ln.split("\t")
        listed[name] = (g, int(c))

if "LIB_SCAN_WRITE" in os.environ:
    order = {"C": 0, "A": 1, "B": 2, "?": 3}
    out = sorted(((listed.get(n, ("?", 0))[0], n, c) for n, c in found.items()), key=lambda x: (order[x[0]], x[1]))
    with open(exp_path, "w", encoding="utf-8") as f:
        f.write("# lib-calls-scan.sh's findings in the pin: each external function symbol with its references, and each\n"
                "# number of `syscall` with its call sites, in its group of `Design/X64.lean` (C: a clause of its own or a\n"
                "# stop entry; A: a row of `otherRows`; B: only behind a panic, a backtrace, a thread's end or an abort).\n"
                "# Written by LIB_SCAN_WRITE=1 lib-calls-scan.sh; give each new line (`?`) its group.\n")
        f.writelines("%s\t%s\t%d\n" % x for x in out)
    print("lib-calls-scan: wrote %d lines to %s" % (len(out), exp_path))
    sys.exit(0)

bad = []
for n in sorted(set(found) | set(listed)):
    if n not in listed:
        bad.append("added\t%s\t%d" % (n, found[n]))
    elif n not in found:
        bad.append("removed\t%s\t%s" % (listed[n][0], n))
    elif found[n] != listed[n][1]:
        bad.append("count\t%s\t%s: %d in the pin, %d listed" % (listed[n][0], n, found[n], listed[n][1]))
    elif listed[n][0] not in ("A", "B", "C"):
        bad.append("group\t%s\t%s: no group" % (listed[n][0], n))
groupA = {n for n, (g, _) in listed.items() if g == "A"}
for n in sorted(groupA - rows):
    bad.append("otherRows\t%s: in group A, no row of otherRows" % n)
for n in sorted(rows - groupA):
    bad.append("otherRows\t%s: a row of otherRows, not in group A" % n)
for n in sorted(n for n, (g, _) in listed.items() if g == "B" and n in entries):
    bad.append("entries\t%s: in group B, but an entry the contracts name" % n)
for n in sorted(named - set(refs)):
    bad.append("imports\t%s: an entry the contracts name, no external function symbol of the pin" % n)
for x in bad:
    print(x)
name = path.rsplit("/", 1)[-1]
if bad:
    print("lib-calls-scan: %d differences against %s, in %s" % (len(bad), exp_path.rsplit("/", 1)[-1], name),
          file=sys.stderr)
    sys.exit(1)
print("lib-calls-scan: the %d external function symbols and %d syscall numbers of %s are those of %s; group A is "
      "otherRows (%d rows); the %d entries the contracts name are symbols of the pin"
      % (len(found) - len(sys_sites), len(sys_sites), name, exp_path.rsplit("/", 1)[-1], len(rows), len(named)))
EOF
