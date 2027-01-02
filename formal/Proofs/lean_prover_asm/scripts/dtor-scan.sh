#!/bin/sh
# Which functions of the prover can have a claim that registers the destructor of a thread-local?
#
# The C library ends the process in `__cxa_thread_atexit_impl` if it has no memory for the record (`LibAbort`). `Cut.stageOf`
# has that end only for a callee of `Cut.dtorFns` (`ProverAsm/Contract/Prove/Cut.lean`). This scan reads the same list from the
# pinned assembly: every function from which the code that calls `__cxa_thread_atexit_impl`, or std's `register` that calls it, is reached.
#
# - An edge goes from a function to each symbol that its instructions name: a call, a jump, an address taken, a GOT slot;
#   and from a data object to each symbol that it names (a job's vtable names the job). So a job that a function can publish is
#   reached from it. This over-approximates: a name is an edge, called or not. A call through a register or a vtable that comes
#   from an argument is an edge of the code that takes the address, not of the code that calls it.
# - Left out of the list: the jobs themselves (closures that call `register`), which a function calls directly where there is one task.
# - Not followed: the pool's setup, which has that end by another name (`PoolInitEnd.dtor`, `PoolInitEnd.start`): the closure of
#   `OnceLock<&Pool>::initialize` and the start of a new thread. Each must be there, or the scan fails.
#
# So `prove_balance`, `prove_products_with`, `table_sumcheck::prove`, `prove_layer` and `leanvm_prover_execute` are not on the list, as any of them would be if it
# named such a job. Exit 0 when the two lists agree (with the functions above `pcs::open`, which are no callee of a stage), 1 when not, 2
# when the assembly has not the shape that the scan reads. A text check, not a proof. DTOR_SCAN_ASM names another assembly file (for a
# mutation test), DTOR_SCAN_LIST=1 prints a way from each function to the call.
set -eu
here=$(dirname "$0")
asm=${DTOR_SCAN_ASM:-$here/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
[ -f "$asm" ] || { echo "dtor-scan: no $asm" >&2; exit 2; }
exec python3 - "$asm" "$here/../ProverAsm/Contract/Prove/Cut.lean" "$here/../../../Bridge/ProverAsm/Statement/Commit/X64.lean" << 'EOF'
import os, re, sys
from collections import deque

TARGET = "__cxa_thread_atexit_impl"
SETUP = [re.compile(p) for p in (r"^_RNCINvMs0_.*15call_once_force.*4PoolE10initialize", r"28___rust_begin_short_backtrace.*15spawn_unchecked.*4pool")]
ABOVE = {"_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution", "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5prove", "leanvm_prover_prove"}
NOT = ["4leaf13prove_balance", "3gkr19prove_products_with", "14table_sumcheck5prove", "6prover11prove_layer", "leanvm_prover_execute"]

def die(msg):
    print("dtor-scan: " + msg, file=sys.stderr)
    sys.exit(2)

funcs, refs, cur = set(), {}, None
sym = re.compile(r"[A-Za-z_.$][\w.$]*")
inside = re.compile(r"^\.L(BB|tmp|func|JTI|CPI|cst|ttbase|exception|Lexception|info_string|debug)")
for ln in open(sys.argv[1], encoding="utf-8", errors="replace"):
    m = re.match(r"\s*\.type\s+([^,\s]+),@function", ln)
    if m:
        funcs.add(m.group(1))
        continue
    m = re.match(r'"?([A-Za-z_.$][\w.$]*)"?:', ln)
    if m:
        if m.group(1).startswith((".Linfo_string", ".Ldebug")):
            cur = None
        elif not inside.match(m.group(1)):
            cur = m.group(1)
            refs.setdefault(cur, set())
        continue
    m = re.match(r"\s*\.set\s+([^,\s]+),\s*(\S+)", ln)
    if m:
        refs.setdefault(m.group(1), set()).add(m.group(2))
        continue
    if cur is None or cur.startswith("GCC_except_table"):
        continue
    t = ln.split("#")[0].strip()
    if not t or (t.startswith(".") and not t.startswith((".quad", ".long"))):
        continue
    refs[cur].update(sym.findall(t.split(None, 1)[1]) if " " in t or "\t" in t else ())

by = {}
for f, s in refs.items():
    for t in s:
        by.setdefault(t, set()).add(f)
if not by.get(TARGET):
    die("nothing names " + TARGET)
for n in NOT:
    if not any(f.endswith(n) for f in funcs):
        die("no function " + n)

way, skipped, todo = {TARGET: None}, set(), deque([TARGET])
while todo:
    x = todo.popleft()
    for c in sorted(by.get(x, ())):
        hit = [i for i, p in enumerate(SETUP) if p.search(c)]
        if hit:
            skipped.update(hit)
        elif c not in way:
            way[c] = x
            todo.append(c)
if len(skipped) != len(SETUP):
    die("the pool's setup is not where the scan looks for it")

# The functions that a stage can have as a callee: those that are called by their name.
text = open(sys.argv[2], encoding="utf-8").read()
m = re.search(r"def dtorFns : List Label :=\s*\[(.*?)\]", text, re.S)
if not m:
    die("no dtorFns in Cut.lean")
bridge, lean = open(sys.argv[3], encoding="utf-8").read(), set()
for item in (i.strip() for i in m.group(1).split(",")):
    if not item.startswith('"'):
        d = re.search(r"def %s : Label :=\s*(\"[^\"]*\")" % re.escape(item), bridge)
        if not d:
            die("no label " + item)
        item = d.group(1)
    lean.add(item.strip('"'))

called = set()
for ln in open(sys.argv[1], encoding="utf-8", errors="replace"):
    m = re.match(r"\s*(?:callq?|jmpq?)\s+\*?\"?([A-Za-z_$][\w.$]*)", ln)
    if m:
        called.add(m.group(1))
register = {f for f in way if f.endswith("11destructors10linux_like8register")}
found = {f for f in way if f in funcs and f in called} | (set(way) & ABOVE)
jobs = {f for f in found if any(r in refs[f] for r in register)}
if any(not f.startswith("_RNC") for f in jobs):
    die("a function that is no closure registers a destructor itself: " + " ".join(sorted(f for f in jobs if not f.startswith("_RNC"))))
found -= register | jobs
if os.environ.get("DTOR_SCAN_LIST"):
    for f in sorted(found):
        x = f
        while x:
            print(("" if x == f else "    ") + x)
            x = way[x]
want = lean | ABOVE
for f in sorted(found - want):
    print("dtor-scan: not in dtorFns, but it reaches the registration: " + f)
for f in sorted(want - found):
    print("dtor-scan: in the list, but it does not reach the registration: " + f)
bad = [n for n in NOT if any(f.endswith(n) for f in way)]
for n in bad:
    print("dtor-scan: reaches the registration: " + n)
if found != want or bad:
    sys.exit(1)
print("dtor-scan: %d functions reach the registration of a destructor outside the pool's setup, those of dtorFns and %d above them" % (len(found), len(ABOVE)))
EOF
