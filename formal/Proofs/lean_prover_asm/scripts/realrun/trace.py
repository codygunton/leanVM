"""A program under ptrace, all its threads: stops at hardware breakpoints, registers, memory. x86-64 Linux, standard library only.

A stop at an address is `int3` in place of the first byte of its instruction (`Points`). While a state is read, all threads are stopped and every byte is the program's own again."""
import ctypes, mmap, os, signal, struct

CONT, SINGLESTEP, GETREGS, SETREGS, PEEKUSER, POKEUSER, GETREGSET = 7, 9, 12, 13, 3, 6, 0x4204
SEIZE, INTERRUPT = 0x4206, 0x4207
OPTIONS = 0x100000 | 1 << 3 | 1 << 4   # EXITKILL, TRACECLONE, TRACEEXEC
EV_CLONE, EV_EXEC, EV_STOP, WALL, DEBUGREG, RF = 3, 4, 128, 0x40000000, 848, 1 << 16
REGS = 'r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax rip cs eflags rsp ss fs_base gs_base ds es fs gs'.split()
GPR = 'rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15'.split()
libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]; libc.ptrace.restype = ctypes.c_long

def die(m): raise SystemExit(f'record: {m}')

def ptrace(req, pid, addr=0, data=0):
    ctypes.set_errno(0); r = libc.ptrace(req, pid, addr, data); e = ctypes.get_errno()
    if r == -1 and e: raise OSError(e, f'ptrace {req:#x}: {os.strerror(e)}')
    return r & (2**64 - 1)

def cpuid(leaf, sub):
    """EAX and EBX, by a few bytes of code in a page of our own."""
    code = bytes.fromhex('534989d089f889f10fa241890041895804' + '5bc3')
    page = mmap.mmap(-1, 4096, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC); page.write(code); out = (ctypes.c_uint32 * 2)()
    ctypes.CFUNCTYPE(None, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p)(ctypes.addressof(ctypes.c_char.from_buffer(page)))(leaf, sub, ctypes.addressof(out))
    return out[0], out[1]

def vectors(tid):
    """MXCSR and ZMM0 to ZMM31. The places of the parts in the saved state differ between processors: `cpuid` gives them."""
    buf = ctypes.create_string_buffer(16384); iov = (ctypes.c_uint64 * 2)(ctypes.addressof(buf), len(buf)); ptrace(GETREGSET, tid, 0x202, ctypes.addressof(iov))
    b = buf.raw[:iov[1]]; have = struct.unpack_from('<Q', b, 512)[0]
    def part(i, n, k):
        """The `k`th piece of `n` bytes of the part `i`; zero if the processor says that the part is in its first state."""
        if not have >> i & 1: return bytes(n)
        o = 160 if i == 1 else cpuid(13, i)[1]; return b[o + n * k:o + n * k + n]
    low = [part(1, 16, i) + part(2, 16, i) + part(6, 32, i) for i in range(16)]
    return struct.unpack_from('<I', b, 24)[0], [int.from_bytes(x, 'little') for x in low + [part(7, 64, i) for i in range(16)]]

def maps_of(pid):
    o = []
    for l in open(f'/proc/{pid}/maps'):
        w = l.split(None, 5); a, b = (int(x, 16) for x in w[0].split('-'))
        o.append(dict(start=a, end=b, perms=w[1], off=int(w[2], 16), file=(w[3], int(w[4])), name=w[5].rstrip('\n') if len(w) > 5 else ''))
    return o

def file_id(path):
    s = os.stat(path); return f'{os.major(s.st_dev):02x}:{os.minor(s.st_dev):02x}', s.st_ino

class Tracee:
    """`argv` with an EMPTY environment on `cpus` processors, stopped at its first instruction."""
    def __init__(s, argv, cpus, aslr=False):
        s.pid = os.fork()
        if s.pid == 0:
            try:
                os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:cpus])
                if not aslr: libc.personality(0x40000)
                nul = os.open('/dev/null', os.O_RDWR); os.dup2(nul, 0); os.dup2(nul, 1); os.kill(os.getpid(), signal.SIGSTOP); os.execve(argv[0], argv, {})
            finally: os._exit(127)
        os.waitpid(s.pid, os.WUNTRACED); ptrace(SEIZE, s.pid, 0, OPTIONS); os.kill(s.pid, signal.SIGCONT)
        s.stopped, s.queue, s.slots, s.mem = {}, [], [0, 0, 0, 0], None; s.alone = set()   # alone: if not empty, only these threads go on
        while True:
            tid, st = os.waitpid(s.pid, WALL)
            if not os.WIFSTOPPED(st): die('the program did not start')
            if st >> 16 == EV_EXEC: break
            ptrace(CONT, tid, 0, 0 if st >> 16 or os.WSTOPSIG(st) in (signal.SIGCONT, signal.SIGSTOP) else os.WSTOPSIG(st))
        s.stopped[s.pid] = 0; s.known = {s.pid}; s.mem = open(f'/proc/{s.pid}/mem', 'r+b', 0)
        own = file_id(argv[0]); s.base = min(m['start'] for m in maps_of(s.pid) if m['file'] == own)

    def regs(s, tid):
        b = ctypes.create_string_buffer(27 * 8); ptrace(GETREGS, tid, 0, ctypes.addressof(b)); return dict(zip(REGS, struct.unpack('<27Q', b.raw)))
    def set_regs(s, tid, r):
        b = ctypes.create_string_buffer(struct.pack('<27Q', *(r[k] for k in REGS))); ptrace(SETREGS, tid, 0, ctypes.addressof(b))
    def read(s, a, n): return os.pread(s.mem.fileno(), n, a)
    def write(s, a, b): os.pwrite(s.mem.fileno(), b, a)
    def word(s, a): return int.from_bytes(s.read(a, 8), 'little')

    def debug(s, tid, i, a):
        """The debug register `i` of a stopped thread stops it before the instruction at `a`; 0: never."""
        d7 = ptrace(PEEKUSER, tid, DEBUGREG + 56) & ~(3 << 2 * i | 15 << 16 + 4 * i); ptrace(POKEUSER, tid, DEBUGREG + 56, d7)
        if a: ptrace(POKEUSER, tid, DEBUGREG + 8 * i, a); ptrace(POKEUSER, tid, DEBUGREG + 56, d7 | 1 << 2 * i)
    def watch(s, i, a):
        """The same in all threads, those to come too. All known threads must be stopped."""
        s.slots[i] = a
        for t in list(s.stopped): s.debug(t, i, a)

    def resume(s):
        """Every stopped thread goes on, but those with an event that waits in the queue, and those that `alone` leaves out."""
        held = {t for t, _ in s.queue} | (s.known - s.alone if s.alone else set())
        for t in [t for t in s.stopped if t not in held]:
            sig = s.stopped.pop(t)
            try: ptrace(CONT, t, 0, sig)
            except ProcessLookupError: s.known.discard(t)

    def halt(s):
        """Stops all threads. What else happened to one of them meanwhile waits in the queue."""
        while run := [t for t in s.known if t not in s.stopped]:
            for t in run:
                try: ptrace(INTERRUPT, t)
                except ProcessLookupError: pass
                try: _, st = os.waitpid(t, WALL)
                except ChildProcessError: s.known.discard(t); continue
                s.arrive(t, st)
        for t in [t for t, c in s.queue if c == 'int3']:   # it has not run the instruction: it comes to it again
            r = s.regs(t); r['rip'] -= 1; s.set_regs(t, r)
        s.queue = [e for e in s.queue if e[1] != 'int3']

    def arrive(s, t, st):
        """Files the state of a thread that `waitpid` gave."""
        if not os.WIFSTOPPED(st):
            s.known.discard(t); s.stopped.pop(t, None)
            if t == s.pid: s.queue.append((t, None))
            return
        ev, sig = st >> 16, os.WSTOPSIG(st); s.stopped[t] = 0
        if t not in s.known:
            s.known.add(t)
            for i, a in enumerate(s.slots):
                if a: s.debug(t, i, a)
        try:
            if ev == EV_CLONE:
                n = ctypes.c_uint64(); ptrace(0x4201, t, 0, ctypes.addressof(n))
                if n.value not in s.known: _, st2 = os.waitpid(n.value, WALL); s.arrive(n.value, st2)
            elif ev: pass
            elif sig == signal.SIGTRAP: s.queue.append((t, s.cause(t)))
            else: s.stopped[t] = sig
        except ProcessLookupError: s.stopped.pop(t, None)   # the program ends and killed the stopped thread: `waitpid` gives its end

    def cause(s, t):
        """The debug register that stopped the thread, or `int3`."""
        d6 = ptrace(PEEKUSER, t, DEBUGREG + 48); ptrace(POKEUSER, t, DEBUGREG + 48, 0)
        return next((i for i in range(4) if d6 >> i & 1), 'int3')

    def event(s):
        """The next arrival: the thread and the debug register or `int3`; `None` for the end of the program. The thread is stopped, others may run."""
        while not s.queue:
            s.resume(); t, st = os.waitpid(-1, WALL); s.arrive(t, st)
        return s.queue.pop(0)

    def step(s, t):
        ptrace(SINGLESTEP, t); _, st = os.waitpid(t, WALL)
        if not os.WIFSTOPPED(st) or os.WSTOPSIG(st) != signal.SIGTRAP: die('a single step failed')
        ptrace(POKEUSER, t, DEBUGREG + 48, 0)

    def kill(s):
        try: os.kill(s.pid, signal.SIGKILL)
        except ProcessLookupError: return
        while True:
            try: os.waitpid(-1, WALL)
            except ChildProcessError: return

class Points:
    """`int3` at some addresses. `arrive` brings the thread back to the instruction, with all threads stopped, and `go` runs that one instruction."""
    def __init__(p, tr): p.tr, p.old = tr, {}
    def add(p, a):
        if a not in p.old: p.old[a] = p.tr.read(a, 1); p.tr.write(a, b'\xcc')
    def remove(p, a): p.tr.write(a, p.old.pop(a))
    def hide(p):
        for a, b in p.old.items(): p.tr.write(a, b)
    def show(p):
        for a in p.old: p.tr.write(a, b'\xcc')
    def arrive(p, t):
        r = p.tr.regs(t); a = r['rip'] - 1
        if a not in p.old: die(f'an int3 at {a:#x}, which is not ours')
        p.tr.halt(); r['rip'] = a; p.tr.set_regs(t, r); return a, r
    def go(p, t, a):
        if a in p.old: p.tr.write(a, p.old[a]); p.tr.step(t); p.tr.write(a, b'\xcc')

class Heap:
    """The blocks that the C library gave to the code from `lo` to `hi`: each call of the allocator from there is seen at its entry and at its return. The two frequent functions have
    a debug register in all threads and the return has one of its thread, which costs no stop of the others; the rest are `Points`."""
    HOW = 'each call of malloc, calloc, realloc, posix_memalign and free of the C library that returns to the code of the program, from the call of the entry on'
    FAST = ['malloc', 'free']
    def __init__(h, tr, pts, at, lo, hi):
        h.tr, h.fn, h.lo, h.hi, h.live, h.calls, h.odd, h.taken = tr, at, lo, hi, {}, {}, [], {}; h.at = {a: n for n, a in at.items() if n not in h.FAST}
        for i, n in enumerate(h.FAST): tr.watch(i, at[n])
        for a in h.at: pts.add(a)
    def event(h, t, i):
        """The debug register `i` of the thread `t`."""
        if i == 2: h.back(t)
        else: h.entry(t, h.FAST[i], h.tr.regs(t))
    def settle(h):
        """All threads are stopped: a call that has just returned has given its block."""
        for t, c in h.tr.queue:
            if c == 2: h.back(t)
        h.tr.queue = [e for e in h.tr.queue if e[1] != 2]
    def entry(h, t, name, r):
        ret = h.tr.word(r['rsp'])
        if not h.lo <= ret < h.hi: return
        if name in ('free', 'realloc') and r['rdi']:
            n = h.live.pop(r['rdi'], None)
            if n is not None: h.taken[t] = (h.fn[name], r['rdi'], n)
            elif h.taken.get(t, (0, 0))[1] != r['rdi']: h.odd.append((name, r['rdi'], ret))   # a stop at the entry gives one arrival twice
        if name != 'free': h.calls[t] = (name, r['rdi'], r['rsi'], r['rdx'], ret, r['rsp'] + 8); h.tr.debug(t, 2, ret)
    def blocks(h):
        """The live blocks, all threads stopped. A block is live until the first instruction of the call that takes it back has run. A thread may be at the entry of its next
        such call, not seen yet: then RDI is another block, and what it gave back before is no longer live."""
        at = {t: h.tr.regs(t) for t in h.taken if t in h.tr.stopped}
        return {p: n for t, (a, p, n) in h.taken.items() if t in at and (at[t]['rip'], at[t]['rdi']) == (a, p)} | h.live
    def back(h, t):
        """The return of the call of `t`, if it is that."""
        if t not in h.calls: return
        name, a, b, c, ret, rsp = h.calls[t]; r = h.tr.regs(t)
        if (r['rip'], r['rsp']) != (ret, rsp): return
        del h.calls[t]; h.tr.debug(t, 2, 0); p, n = r['rax'], a
        if name == 'calloc': n = a * b
        if name == 'realloc': n = b
        if name == 'posix_memalign': p, n = (h.tr.word(a) if r['rax'] & 0xffffffff == 0 else 0), c
        if p: h.live[p] = n
