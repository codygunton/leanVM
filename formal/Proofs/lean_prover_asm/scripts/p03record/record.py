#!/usr/bin/env python3
"""record.py --elf FILE --entry SYMBOL --out DIR [--stdin FILE] [--prover {prove,execute}] [-- ARG...]: a process at the first instruction of SYMBOL.

Runs FILE with the arguments ARG, stops the main thread before the first instruction of SYMBOL runs for the first time, and reads: the registers with
the FS base, all mappings, the bytes of the image's segments, the thread's block and the word at RSP. Then it ends the process. x86-64 Linux, a
position-independent executable that binds at once; standard library only. The stop is a hardware breakpoint, so no byte of the process is changed.
The program runs with an empty environment and without address randomisation, so a second recording on the same machine is the same.

In DIR: `maps.txt`, `regs.json`, `image.bin` (the image's memory from its base), `block.bin`, `recording.json` (all numbers of the Lean `Rec`), and with
`--prover` the module `Recording.lean`: the recording as a literal, the eleven tests of `ProverAsm.P03.RecOk`, each evaluated by the kernel, and `P03C`
from them. DIR is output, never committed.

What the script itself compares, since no literal repeats it: that the mapped file is FILE (device and inode), and that the code of each library in
memory is its file's. It stops with an error if one differs. All else it only copies: the tests are Lean's."""
import argparse, ctypes, hashlib, json, os, signal, struct, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
from image import Image, die

TRACEME, PEEKUSER, POKEUSER, CONT, GETREGS, SETOPTIONS = 0, 3, 6, 7, 12, 0x4200
EXITKILL, DEBUGREG, WALL = 0x100000, 848, 0x40000000   # offsetof(struct user, u_debugreg) on x86-64
REGS = 'r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax rip cs eflags rsp ss fs_base gs_base ds es fs gs'.split()
libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]; libc.ptrace.restype = ctypes.c_long
NO_RANDOMIZE = 0x40000

def ptrace(req, pid, addr=0, data=0):
    ctypes.set_errno(0); r = libc.ptrace(req, pid, addr, data)
    if r == -1 and ctypes.get_errno(): die(f'ptrace {req}: {os.strerror(ctypes.get_errno())}')
    return r & (2**64 - 1)

def read_maps(pid):
    o = []
    for l in open(f'/proc/{pid}/maps'):
        w = l.split(None, 5); a, b = (int(x, 16) for x in w[0].split('-'))
        o.append(dict(start=a, end=b, perm=w[1], off=int(w[2], 16), dev=w[3], ino=int(w[4]), path=w[5].rstrip('\n') if len(w) > 5 else ''))
    return o

def file_id(path):
    s = os.stat(path); return f'{os.major(s.st_dev):02x}:{os.minor(s.st_dev):02x}', s.st_ino

def base_of(maps, ident, img):
    """The load base: the mapping of a segment's first page, less the segment's address."""
    own = [m for m in maps if (m['dev'], m['ino']) == ident]
    got = {m['start'] - p['va'] // 4096 * 4096 for p in img.loads for m in own if m['off'] == p['off'] // 4096 * 4096 and m['start'] % 4096 == 0
           and m['end'] - m['start'] >= min(4096, p['filesz'])}
    ok = [b for b in got if all(any(m['start'] <= b + p['va'] < m['end'] and m['off'] + b + p['va'] - m['start'] == p['off'] for m in own) for p in img.loads)]
    if len(ok) != 1: die(f'{len(ok)} load bases for {ident}')
    return ok[0]

def stop_at(argv, elf, img, entry, stdin):
    """Starts the program and returns its process id at the first instruction at `entry`."""
    pid = os.fork()
    if pid == 0:
        try:
            if stdin: os.dup2(os.open(stdin, os.O_RDONLY), 0)
            if libc.personality(ctypes.c_ulong(NO_RANDOMIZE)) == -1: os._exit(126)
            ptrace(TRACEME, 0); os.execve(elf, argv, {})
        finally: os._exit(127)
    _, st = os.waitpid(pid, WALL)
    if not os.WIFSTOPPED(st): die('the program did not start')
    ptrace(SETOPTIONS, pid, 0, EXITKILL)
    base = base_of(read_maps(pid), file_id(elf), img); at = base + entry
    ptrace(POKEUSER, pid, DEBUGREG, at); ptrace(POKEUSER, pid, DEBUGREG + 7 * 8, 1)
    sig = 0
    while True:
        ptrace(CONT, pid, 0, sig); _, st = os.waitpid(pid, WALL)
        if not os.WIFSTOPPED(st): die('the program ended before the entry was called')
        sig = os.WSTOPSIG(st)
        if sig == signal.SIGTRAP and ptrace(PEEKUSER, pid, DEBUGREG + 6 * 8) & 1:
            if regs_of(pid)['rip'] != at: die('the breakpoint is not at the entry')
            return pid, base

def regs_of(pid):
    b = ctypes.create_string_buffer(27 * 8); ptrace(GETREGS, pid, 0, ctypes.addressof(b)); return dict(zip(REGS, struct.unpack('<27Q', b.raw)))

def record(argv, elf, img, entry, stdin):
    pid, base = stop_at(argv, elf, img, entry, stdin)
    try:
        regs, maps, threads = regs_of(pid), read_maps(pid), len(os.listdir(f'/proc/{pid}/task'))
        with open(f'/proc/{pid}/mem', 'rb', 0) as m:
            def mem(a, n):
                m.seek(a); b = m.read(n)
                if len(b) != n: die(f'{n} bytes at {a:#x} can not be read')
                return b
            top = max(p['va'] + p['memsz'] for p in img.loads); image = bytearray((top + 7) // 8 * 8)
            for p in img.loads:
                a, z = p['va'] // 8 * 8, (p['va'] + p['memsz'] + 7) // 8 * 8; image[a:z] = mem(base + a, z - a)
            ids = {file_id(elf): 1}
            for x in maps:
                if x['ino']: ids.setdefault((x['dev'], x['ino']), len(ids) + 1)
            libs = libraries(maps, file_id(elf), ids, img, mem)
            size = img.tls_size
            return dict(threads=threads, base=base, maps=maps, ids=ids, regs=regs, image=bytes(image), libs=libs, below=size,
                block=mem(regs['fs_base'] - size, size + 8), ret=int.from_bytes(mem(regs['rsp'], 8), 'little'))
    finally:
        os.kill(pid, signal.SIGKILL); os.waitpid(pid, WALL)

def libraries(maps, own, ids, img, mem):
    """Each other ELF file with mapped code, the loader first. The code in memory must be the file's."""
    o = []
    for ident in dict.fromkeys((m['dev'], m['ino']) for m in maps if m['ino'] and 'x' in m['perm']):
        if ident == own: continue
        path = next(m['path'] for m in maps if (m['dev'], m['ino']) == ident)
        if not os.path.exists(path) or file_id(path) != ident: die(f'the file of the mapping {path} is not there')
        lib = Image(open(path, 'rb').read(), False); b = base_of(maps, ident, lib); ex = [p for p in lib.loads if p['flags'] & 1]
        for p in ex:
            if mem(b + p['va'], p['filesz']) != lib.raw[p['off']:p['off'] + p['filesz']]: die(f'the code of {path} in memory is not that of the file')
        o.append(dict(path=path, sha256=hashlib.sha256(lib.raw).hexdigest(), backing=ids[ident], base=b, exec=[(p['va'], p['filesz']) for p in ex]))
    o.sort(key=lambda l: os.path.realpath(l['path']) != os.path.realpath(img.interp)); return o

def numbers(raw, img):
    """The numbers of the Lean `Rec`. A word: an address of the image that has 8 bytes other than the file's, or a slot of an import."""
    im, words, binds = raw['image'], {}, {}
    for p in img.loads:
        for k in range(p['va'] // 8 * 8, p['va'] + p['memsz'], 8):
            if im[k:k + 8] != img.start[k:k + 8]: words[k] = int.from_bytes(im[k:k + 8], 'little')
    for name, at in img.slots:
        v = words[at] = int.from_bytes(im[at:at + 8], 'little')
        if v == 0: continue
        hit = [(i, v - l['base']) for i, l in enumerate(raw['libs']) for a, n in l['exec'] if a <= v - l['base'] < a + n]
        if len(hit) != 1: die(f'the slot of {name} holds {v:#x}, which is not in the code of one library')
        if binds.setdefault(name, hit[0]) != hit[0]: die(f'two slots of {name} differ')
    g = raw['regs']
    return dict(threads=raw['threads'], base=raw['base'], backing=1, maps=[[m['start'], m['end'] - m['start'], raw['ids'].get((m['dev'], m['ino']), 0) if m['ino'] else 0,
        m['off'], m['perm'][0] == 'r', m['perm'][1] == 'w', m['perm'][2] == 'x', m['perm'][3] == 's'] for m in raw['maps']], words=sorted(words.items()),
        libs=[[l['backing'], l['base'], l['exec']] for l in raw['libs']], binds=[[n, *b] for n, b in binds.items()], fs=g['fs_base'], below=raw['below'],
        block=raw['block'].hex(), pc=g['rip'], rsp=g['rsp'], ret=raw['ret'], df=bool(g['eflags'] >> 10 & 1))

if __name__ == '__main__':
    from literal import prover_module
    ap = argparse.ArgumentParser(); ap.add_argument('--elf', required=True); ap.add_argument('--entry', required=True); ap.add_argument('--out', required=True)
    ap.add_argument('--stdin'); ap.add_argument('--prover', choices=['prove', 'execute']); ap.add_argument('args', nargs='*')
    a = ap.parse_args(); elf = os.path.realpath(a.elf); img = Image(open(elf, 'rb').read(), True)
    os.makedirs(a.out, exist_ok=True); raw = record([a.elf, *a.args], elf, img, img.symbol(a.entry), a.stdin)
    def put(f, x): open(f'{a.out}/{f}', 'wb' if isinstance(x, bytes) else 'w').write(x)
    put('maps.txt', ''.join(f'{m["start"]:x}-{m["end"]:x} {m["perm"]} {m["off"]:x} {m["dev"]} {m["ino"]} {m["path"]}\n' for m in raw['maps']))
    put('regs.json', json.dumps({k: hex(v) for k, v in raw['regs'].items()}, indent=1)); put('image.bin', raw['image']); put('block.bin', raw['block'])
    n = numbers(raw, img)
    put('recording.json', json.dumps(dict(elf_sha256=hashlib.sha256(img.raw).hexdigest(), entry=a.entry, libraries=raw['libs'], numbers=n), indent=1))
    if a.prover: put('Recording.lean', prover_module(n, img, a.prover))
    print(f'{a.entry}: base {n["base"]:#x}, {len(n["maps"])} mappings, {len(n["words"])} words, {len(n["binds"])} imports, {n["threads"]} thread(s)')
