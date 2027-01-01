#!/bin/sh
# Which calls can thread 0 make in its plain code between two dispatches?
#
# between_jobs (`Threads/BetweenRun.lean`) covers thread 0 from the end of one dispatch (drain's return) to the
# next opening, and leaves out four kinds of step: `pthread_setspecific` and `pthread_key_delete` (they need the key
# live; `LibIn` has no `LiveKeys` clause), the futex syscall and `pthread_create` (no `StepMine` step). This scan
# lists every call of those in the pinned assembly that thread 0 can reach in that stretch:
# - the functions: every function reachable from `leanvm_prover_prove` by direct calls and tail jumps, or whose
#   address the reached code takes (`leaq f(%rip)`, or a data object it names whose words name f, a vtable, say:
#   the targets of its indirect calls), not entering `parallel::drain` (a dispatch's drain), the job bodies (the
#   `dyn Fn` vtable each site writes to `Pool.job` just before it opens, whose functions only drain calls), nor
#   the pool's setup (`OnceLock<&parallel::Pool>::initialize`, the slow path of `pool()`, which spawns the
#   workers). A job body that a site calls directly, `for_each_chunk`'s `f(0, n_tasks)` when there is one task or
#   one thread, is plain code of thread 0 and is reached;
# - in each function that calls `parallel::drain` (a dispatch site, `for_each_chunk` inlined) only its
#   instructions reachable, within the function, from its entry, from the return of each drain call and from its
#   landing pads, without passing an opening (`movq $0, 256(%R)`, the store to `Pool.entry` that opens a dispatch,
#   with `lock incq (%R)`, the `generation` bump, within three instructions); an opening must precede every drain
#   call, the scan checks it;
# - in every other reached function all its instructions.
# A call is a target call when it calls `pthread_setspecific`, `pthread_key_delete`, `pthread_create`, `syscall`
# (its number: the constant every path into the call puts in `%edi`, 202 = futex), or a function of std's futex
# modules (a name with `futex`: `Mutex::lock_contended`, `Once::call`, `RwLock::read_contended`, ...), by a call
# or a tail jump. A call or jump through a register counts as one of the symbol whose GOT slot or address every
# path into it loads into that register, or (a call) that every write of the register in the function but its
# epilogue's `pop` loads (a hoisted `syscall@GOTPCREL`, say); any other indirect call or jump (through a vtable, a
# closure, a function pointer) is listed as unknown, with its line.
# A text check of the assembly, not a proof: it over-approximates (every branch taken, contended lock paths
# included), but an indirect call whose target's address the reached code does not take (one taken in a job
# body, say) is not followed, only listed.
# The pin has such calls, each on a std slow path that between_jobs' docstring excludes, group by group. So this is a
# gate on the list: `between-calls-expected.txt`, next to this script, holds the findings of the pin, one line per
# target call (`call`, its kind, its function, its asm line) and per unknown call (`unknown`, the instruction, its
# function, its asm line). Exit 0 when the findings are that list; 1 when they differ, printing each finding added
# (with how the scan reached its function) or removed: a new call between a drain and an opening, or a repin, which
# needs the list reviewed against the docstring's groups and rewritten (BETWEEN_SCAN_WRITE=1 writes it); 2 when the
# assembly has not the shape it reads (a drain call without an opening before it, an opening without its job
# vtable). BETWEEN_SCAN_ASM names another assembly file (for a mutation test); BETWEEN_SCAN_LIST=1 also prints every
# finding and every reached function.
set -eu
asm=${BETWEEN_SCAN_ASM:-$(dirname "$0")/../../../Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s}
expected=$(dirname "$0")/between-calls-expected.txt
[ -f "$asm" ] || { echo "between-calls-scan: no $asm" >&2; exit 2; }
exec python3 - "$asm" "$expected" << 'EOF'
import os, re, sys
from collections import Counter, deque

ENTRY = "leanvm_prover_prove"
DRAIN = "_RNvCsbEINLP2WzYj_8parallel5drain"
SETUP = re.compile(r"8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initialize")
TARGET_EXT = {"pthread_setspecific", "pthread_key_delete", "pthread_create", "syscall"}

def die(msg):
    print("between-calls-scan: " + msg, file=sys.stderr)
    sys.exit(2)

path = sys.argv[1]
lines = open(path, encoding="utf-8", errors="replace").read().split("\n")

funcs = set()
for ln in lines:
    m = re.match(r"\s*\.type\s+([^,\s]+),@function", ln)
    if m:
        funcs.add(m.group(1))
if ENTRY not in funcs or DRAIN not in funcs:
    die("no %s or no %s" % (ENTRY, DRAIN))

# Functions: their instruction lines (0-based indices); labels; jump tables; landing pads.
fn_of = {}            # function name -> list of instruction indices
label_at = {}         # label -> index of the next instruction
owner = [None] * len(lines)
jt = {}               # .LJTI label -> target labels
data_refs = {}        # data label (outside functions) -> symbols its .quad words name
cur_data = None
landing = []          # landing pad labels
pending = []
cur = None
cur_jt = None
in_cst = False
cst = []
for i, ln in enumerate(lines):
    s = ln.strip()
    m = re.match(r"^([A-Za-z_.$][\w.$]*):", ln)
    if m:
        lab = m.group(1)
        if lab in funcs:
            cur = lab
            fn_of[cur] = []
        elif re.match(r"\.Lfunc_end\d+$", lab):
            for p in pending:
                label_at.setdefault(p, None)
            pending = []
            cur = None
        cur_jt = lab if lab.startswith(".LJTI") else None
        if cur_jt:
            jt[cur_jt] = []
        cur_data = lab if cur is None and lab not in funcs and not cur_jt else None
        if cur_data:
            data_refs.setdefault(cur_data, set())
        if re.match(r"\.Lcst_begin\d+$", lab):
            in_cst, cst = True, []
        elif re.match(r"\.Lcst_end\d+$", lab):
            if len(cst) % 4:
                die("call-site table before line %d not in groups of four" % (i + 1))
            for k in range(2, len(cst), 4):
                mm = re.match(r"\.uleb128\s+(\.L\w+)-\.Lfunc_begin\d+$", cst[k])
                if mm:
                    landing.append(mm.group(1))
                elif cst[k] != ".byte\t0" and not re.match(r"\.byte\s+0$", cst[k]):
                    die("call-site table entry not understood at line %d: %s" % (i + 1, cst[k]))
            in_cst = False
        if cur is not None:
            pending.append(lab)
        continue
    if in_cst and (s.startswith(".uleb128") or s.startswith(".byte")):
        cst.append(s)
        continue
    if cur_data and s.startswith(".quad"):
        data_refs[cur_data].update(re.findall(r"[A-Za-z_.$][\w.$]*", s[5:]))
        continue
    if cur_jt and s.startswith(".long"):
        mm = re.match(r"\.long\s+(\.L\w+)-" + re.escape(cur_jt) + r"$", s)
        if mm:
            jt[cur_jt].append(mm.group(1))
        continue
    if cur is None or not s or s.startswith(".") or s.startswith("#"):
        continue
    fn_of[cur].append(i)
    owner[i] = cur
    for p in pending:
        label_at[p] = i
    pending = []

def parse(i):
    s = lines[i].strip()
    s = re.sub(r"\s+#.*$", "", s)
    parts = s.split(None, 1)
    if parts[0] == "lock" and len(parts) > 1:
        sub = parts[1].split(None, 1)
        return "lock " + sub[0], (sub[1] if len(sub) > 1 else "")
    return parts[0], (parts[1] if len(parts) > 1 else "")

REG64 = {}
for r in ["ax", "bx", "cx", "dx", "si", "di", "bp", "sp"]:
    for n in ["r" + r, "e" + r, r, r[0] + "l" if r[1] == "x" else r + "l"]:
        REG64[n] = "r" + r
for k in range(8, 16):
    for suf in ["", "d", "w", "b"]:
        REG64["r%d%s" % (k, suf)] = "r%d" % k
IMPLICIT = {"cpuid": {"rax", "rbx", "rcx", "rdx"}, "mulq": {"rax", "rdx"}, "mulxq": set(), "cqto": {"rdx"},
            "cltq": {"rax"}, "cqo": {"rdx"}, "divq": {"rax", "rdx"}, "idivq": {"rax", "rdx"}, "rdtsc": {"rax", "rdx"},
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

drain_calls = {}      # function -> list of instruction indices calling DRAIN
openings = {}         # function -> list of opening instruction indices
job_vtables = set()   # the `dyn Fn` vtables a site writes to `Pool.job` (offset 520) before it opens
for f, ins in fn_of.items():
    for k, i in enumerate(ins):
        mnem, ops = parse(i)
        if mnem == "callq" and ops == DRAIN:
            drain_calls.setdefault(f, []).append(i)
        m = re.match(r"\$0, 256\((%\w+)\)$", ops)
        if mnem == "movq" and m and any(parse(j) == ("lock incq", "(%s)" % m.group(1)) for j in ins[k + 1:k + 4]):
            openings.setdefault(f, []).append(i)
            vt = None
            for b in range(k - 1, max(k - 13, -1), -1):
                st = re.match(r"(%\w+), 520\(" + re.escape(m.group(1)) + r"\)$", parse(ins[b])[1])
                if parse(ins[b])[0] == "movq" and st:
                    for c in range(b - 1, max(b - 7, -1), -1):
                        lea = re.match(r"([\w.$]+)\(%rip\), " + re.escape(st.group(1)) + "$", parse(ins[c])[1])
                        if parse(ins[c])[0] == "leaq" and lea:
                            vt = lea.group(1)
                            break
                    break
            if vt is None or vt not in data_refs:
                die("%s: no job vtable written before the opening at asm %d" % (f, i + 1))
            job_vtables.add(vt)

def is_jt_jump(f, i):
    """`jmpq *%X` after `movslq (%B,%I,4), %X` and `addq %B, %X`: a jump through one of f's jump tables."""
    k = posmap[f][i]
    if k < 2 or not fn_jts[f]:
        return False
    m = re.match(r"\*(%\w+)$", parse(i)[1])
    a, b = parse(fn_of[f][k - 2]), parse(fn_of[f][k - 1])
    return bool(m and a[0] == "movslq" and re.match(r"\((%\w+),%\w+,4\), " + m.group(1) + "$", a[1])
                and b[0] == "addq" and b[1] == re.match(r"\((%\w+)", a[1]).group(1) + ", " + m.group(1))

def successors(f, k, ins, jts):
    """Intra-function successors (positions in ins) of instruction ins[k]."""
    i = ins[k]
    mnem, ops = parse(i)
    nxt = [k + 1] if k + 1 < len(ins) else []
    pos = posmap[f]
    if mnem in ("retq", "ret", "ud2", "int3"):
        return []
    if mnem.startswith("j"):
        tgt = ops.strip()
        uncond = mnem in ("jmp", "jmpq")
        if tgt.startswith("*"):
            return [pos[label_at[t]] for t in jts if label_at.get(t) in pos] if is_jt_jump(f, i) else []
        targets = []
        if tgt in label_at and label_at[tgt] in pos:
            targets.append(pos[label_at[tgt]])
        return targets if uncond else targets + nxt
    return nxt

posmap = {f: {i: k for k, i in enumerate(ins)} for f, ins in fn_of.items()}
fn_jts = {}
for f, ins in fn_of.items():
    fn_jts[f] = [t for i in ins for t in re.findall(r"(\.LJTI\w+)\(%rip\)", lines[i]) for t in jt.get(t, [])]
lp_of = {}
for lab in landing:
    i = label_at.get(lab)
    if i is None or owner[i] is None:
        die("landing pad %s outside a function" % lab)
    lp_of.setdefault(owner[i], []).append(i)

def region(f):
    """Instruction indices of f in thread 0's plain code between dispatches."""
    ins = fn_of[f]
    if f not in drain_calls:
        return ins
    if len(openings.get(f, [])) != len(drain_calls[f]):
        die("%s: %d drain calls, %d openings" % (f, len(drain_calls[f]), len(openings.get(f, []))))
    pos = posmap[f]
    stop = {pos[i] for i in openings[f]}
    roots = [0] + [pos[i] + 1 for i in drain_calls[f]] + [pos[i] for i in lp_of.get(f, [])]
    seen = set(roots)
    q = deque(roots)
    while q:
        k = q.popleft()
        if k in stop:
            continue
        for n in successors(f, k, ins, fn_jts[f]):
            if n not in seen:
                seen.add(n)
                q.append(n)
    for i in drain_calls[f]:
        if pos[i] in seen:
            die("%s: drain call at asm %d reachable without an opening" % (f, i + 1))
    return [ins[k] for k in sorted(seen)]

def hoisted(f, reg):
    """The symbol every write of reg in f loads (GOT slot or address), or None."""
    sym = None
    for i in fn_of[f]:
        mnem, ops = parse(i)
        if mnem.startswith("pop"):
            continue
        if reg not in dest_reg(mnem, ops):
            continue
        m = re.match(r"(?:movq\s+([\w.$]+)@GOTPCREL|leaq\s+([\w.$]+))\(%rip\),\s*%(\w+)$", mnem + "\t" + ops)
        if not m or REG64.get(m.group(3)) != reg:
            return None
        s = m.group(1) or m.group(2)
        if sym not in (None, s):
            return None
        sym = s
    return sym

jt_targets = {t for ts in jt.values() for t in ts}
landing_set = set(landing)
jumps_to = {}         # label -> lines of the jumps to it
for ins in fn_of.values():
    for i in ins:
        mnem, ops = parse(i)
        if mnem.startswith("j") and ops.startswith(".L"):
            jumps_to.setdefault(ops.strip(), []).append(i)

def reg_vals(i, reg, depth=0, visited=None):
    """The values reg holds just before line i, as a set of ("imm", N) and ("sym", S), over every path into i
    within a few blocks back; None when some path gives another value or leaves the function."""
    visited = set() if visited is None else visited
    j = i - 1
    while j >= 0:
        if re.match(r"^[\w.$]+:", lines[j]):
            # The block starts here. A jump at line p comes in with the state before p; the fall-through from
            # the instruction k above with the state after k. A block met again adds nothing: a path around a
            # loop that writes reg meets the write first.
            labs, k = [], j
            while k >= 0 and (re.match(r"^[\w.$]+:", lines[k]) or not lines[k].strip() or lines[k].strip().startswith((".", "#"))):
                if re.match(r"^[\w.$]+:", lines[k]):
                    labs.append(lines[k].split(":")[0])
                k -= 1
            if depth > 8 or any(l in funcs or l in jt_targets or l in landing_set for l in labs):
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
        s = lines[j].strip()
        if s and not s.startswith((".", "#")):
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

def syscall_no(i):
    """The syscall number a `syscall` call at line i passes, when every path into it sets %edi to one constant."""
    return one(reg_vals(i, "rdi"), "imm")

def addressed(sym, out, seen_data):
    """The functions sym names: itself, or those its data object names, transitively."""
    if sym in fn_of:
        out.add(sym)
    elif sym in data_refs and sym not in seen_data and sym not in job_vtables:
        seen_data.add(sym)
        for s in sorted(data_refs[sym]):
            addressed(s, out, seen_data)

regions = {}
def scan(follow_addresses):
    hits, unknown, seen, seen_data = [], [], {ENTRY: None}, set()
    q = deque([ENTRY])
    def reach(g):
        if g == DRAIN or SETUP.search(g) or g not in fn_of or g in seen:
            return
        seen[g] = (f, i + 1)
        q.append(g)
    while q:
        f = q.popleft()
        if f not in regions:
            regions[f] = region(f)
        for i in regions[f]:
            mnem, ops = parse(i)
            if not (mnem.startswith("call") or mnem.startswith("j")):
                if follow_addresses:
                    for s in re.findall(r"([A-Za-z_.$][\w.$]*)(?:@GOTPCREL)?(?:[+-]\d+)?\(%rip\)", ops):
                        targets = set()
                        addressed(s, targets, seen_data)
                        for g in sorted(targets):
                            reach(g)
                continue
            scan_call(f, i, mnem, ops, hits, unknown, reach)
    return hits, unknown, seen

def chain(seen, f):
    """How the scan reached f: the asm lines of the calls or taken addresses from the entry."""
    out = []
    while seen[f]:
        f, ln = seen[f]
        out.append(str(ln))
    return " <- ".join(out)

def scan_call(f, i, mnem, ops, hits, unknown, reach):
    """Record the call or jump at line i of f: a target call, an unknown one, or a function reached."""
    tgt = ops.strip()
    if mnem.startswith("j") and tgt.startswith(".L"):
        return
    sym = None
    if tgt.startswith("*"):
        m = re.match(r"\*([\w.$]+)@GOTPCREL\(%rip\)$", tgt)
        r = re.match(r"\*%(\w+)$", tgt)
        if m:
            sym = m.group(1)
        elif r and REG64.get(r.group(1)) and not is_jt_jump(f, i):
            sym = one(reg_vals(i, REG64[r.group(1)]), "sym") or (mnem.startswith("call") and hoisted(f, REG64[r.group(1)])) or None
        elif mnem in ("jmpq", "jmp") and is_jt_jump(f, i):
            return         # a jump table of f, followed in region()
        if sym is None:
            unknown.append((f, i + 1, lines[i].strip()))
            return
    else:
        sym = re.sub(r"@PLT$", "", tgt)
    if sym in TARGET_EXT:
        kind = sym
        if sym == "syscall":
            n = syscall_no(i)
            kind = "syscall %s" % ("futex (202)" if n == 202 else n if n is not None else "number unknown")
        hits.append((kind, f, i + 1))
    elif "futex" in sym:
        hits.append(("futex helper " + sym, f, i + 1))
    reach(sym)

_, _, direct = scan(False)
hits, unknown, seen = scan(True)
sites = set(drain_calls) & set(seen)
name = path.rsplit("/", 1)[-1]
print("between-calls-scan: %d functions reached from %s (%d by direct calls alone, the rest through a taken address), "
      "%d of them dispatch sites with %d drain calls; %d job vtables not followed"
      % (len(seen), ENTRY, len(direct), len(sites), sum(len(drain_calls[f]) for f in sites), len(job_vtables)))
for f in sorted(set(drain_calls) - set(seen)):
    print("not reached: a function with drain calls at asm %s: %s" % (",".join(str(i + 1) for i in drain_calls[f]), f))
tag = lambda f: "" if f in direct else " (address-taken)"
found, how = [], {}
for kind, f, ln in sorted(hits, key=lambda h: h[2]):
    found.append("call\t%s\t%s%s\tasm %d" % (kind, f, tag(f), ln))
    how[found[-1]] = chain(seen, f) or "-"
for f, ln, text in sorted(unknown, key=lambda u: u[1]):
    found.append("unknown\t%s\t%s%s\tasm %d" % (text, f, tag(f), ln))
    how[found[-1]] = chain(seen, f) or "-"
if "BETWEEN_SCAN_LIST" in os.environ:
    for x in found:
        print("%s\treached by asm %s" % (x, how[x]))
    for f in sorted(seen):
        print("reached\t%s\t%s" % (f, chain(seen, f)))
exp_path = sys.argv[2]
if "BETWEEN_SCAN_WRITE" in os.environ:
    with open(exp_path, "w") as out:
        out.write("# between-calls-scan.sh's findings in the pin: the calls thread 0 can make between a drain's end and the next\n"
                  "# opening that between_jobs (Threads/BetweenRun.lean) excludes, by group in its docstring, and the indirect\n"
                  "# calls it does not resolve. Written by BETWEEN_SCAN_WRITE=1 between-calls-scan.sh; review each added line\n"
                  "# against those groups.\n")
        out.writelines(x + "\n" for x in found)
    print("between-calls-scan: wrote %d findings to %s" % (len(found), exp_path))
    sys.exit(0)
if not os.path.isfile(exp_path):
    print("between-calls-scan: no %s" % exp_path, file=sys.stderr)
    sys.exit(2)
expected = [x for x in open(exp_path).read().split("\n") if x and not x.startswith("#")]
have, want = set(found), set(expected)
added = [x for x in found if x not in want]
removed = [x for x in expected if x not in have]
for x in added:
    print("added\t%s\treached by asm %s" % (x, how[x]))
for x in removed:
    print("removed\t%s" % x)
# The same difference, asm lines ignored: an instruction added or removed shifts every later line, so the lines above
# show each later finding removed and added again; these show what changed.
key = lambda x: x.rsplit("\tasm ", 1)[0]
count = Counter(map(key, found))
count.subtract(Counter(map(key, expected)))
for k, n in sorted(count.items()):
    if n:
        print("%s\t%s (asm lines ignored)" % ("more %d" % n if n > 0 else "fewer %d" % -n, k))
if added or removed:
    print("between-calls-scan: %d findings added, %d removed against %s, in %s (%d target calls, %d unknown indirect "
          "calls in thread 0's plain code between dispatches)" % (len(added), len(removed), exp_path.rsplit("/", 1)[-1],
                                                                   name, len(hits), len(unknown)), file=sys.stderr)
    sys.exit(1)
print("between-calls-scan: the %d target calls and %d unknown indirect calls in thread 0's plain code between "
      "dispatches, in %s, are those of %s" % (len(hits), len(unknown), name, exp_path.rsplit("/", 1)[-1]))
EOF
