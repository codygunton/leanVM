"""A recording as Lean text: the literal of `ProverAsm.P03.Rec`, its tests, and the changed recordings that each test must refuse."""
import os, re, sys, textwrap
H = os.path.dirname(os.path.abspath(__file__)); sys.path.append(H + '/../p02cert'); sys.setrecursionlimit(10**5)
from layout import key

N = lambda n: f'(nat_lit {n})' if n < 2**64 else f'(nat_lit 0x{n:x})'
B = lambda b: 'true' if b else 'false'
ls = lambda xs: '[' + ', '.join(xs) + ']'
wrap = lambda s: '\n  '.join(textwrap.wrap(s, 150, break_long_words=False, break_on_hyphens=False))
hexb = lambda h: f'(hexB (nat_lit 0x{h or 0}) {len(h) // 2})'

def tree(words, name):
    """The search tree of the words, its subtrees of at most 255 nodes as definitions of their own."""
    o = []
    def sh(l):
        if not l: return 'WTree.tip'
        m = len(l) // 2; return f'(WTree.node {N(l[m][0])} {N(l[m][1])} {go(l[:m])} {go(l[m + 1:])})'
    def go(l):
        if 7 < len(l) <= 255: o.append(None); i = len(o) - 1; o[i] = f'\nnoncomputable def {name}_{i} : WTree :=\n  {wrap(plain(l))}\n'; return f'{name}_{i}'
        return sh(l)
    def plain(l):
        if not l: return 'WTree.tip'
        m = len(l) // 2; return f'(WTree.node {N(l[m][0])} {N(l[m][1])} {plain(l[:m])} {plain(l[m + 1:])})'
    t = go(words); return ''.join(o) + f'\nnoncomputable def {name} : WTree :=\n  {wrap(t)}\n'

def rec(n, name):
    v = lambda m: 'Vma.mk ' + ' '.join(map(N, m[:4])) + ' ' + ' '.join(map(B, m[4:]))
    return tree(n['words'], name + 'Words') + f'''
noncomputable def {name}Maps : List Vma :=
  {wrap(ls(map(v, n['maps'])))}

noncomputable def {name}Libs : List Lib :=
  {wrap(ls(f"Lib.mk {N(b)} {N(a)} {ls(f'({N(x)}, {N(z)})' for x, z in e)}" for b, a, e in n['libs']))}

noncomputable def {name}Binds : List Bind :=
  {wrap(ls(f"Bind.mk {N(key(s))} {N(i)} {N(t)}" for s, i, t in n['binds']))}

noncomputable def {name} : Rec where
  threads := {N(n['threads'])}
  base := {N(n['base'])}
  backing := {N(n['backing'])}
  maps := {name}Maps
  words := {name}Words
  libs := {name}Libs
  binds := {name}Binds
  fs := {N(n['fs'])}
  below := {N(n['below'])}
  block := {hexb(n['block'])}
  pc := {N(n['pc'])}
  rsp := {N(n['rsp'])}
  ret := {N(n['ret'])}
  df := {B(n['df'])}
'''

FIELDS = 'base maps words relas statics binds slots thread first call hole'.split()
def tests(c, r):
    """The statement of each test for the recording `r`; `c`: the names of the file's numbers, of the image, of the imports, and the numbers of the call."""
    S = f'(staticsAt (adrOf {c["lk"]}) {c["I"]})'
    return dict(base=f'baseOk {c["ph"]} {r} {c["top"]}', maps=f'mapsOk {c["C"]} {c["ph"]} {r}', words=f'wordsOk {c["C"]} {c["ph"]} {S} {r}', relas=f'relasOk {c["C"]} {c["ph"]} {S} {r}',
        statics=f'staticsOk {c["ph"]} {c["lk"]} {c["I"]}.statics {r}', binds=f'bindsOk {r}', slots=f'slotsOk {c["C"]} {c["ph"]} {c["lk"]} {c["names"]} {c["I"]}.weak {r}',
        thread=f'threadOk {c["lk"]} {c["I"]}.locals {r} {c["size"]} {c["top"]}', first=f'firstCallOk {c["C"]} {c["ph"]} (cellsIn (adrOf {c["lk"]}) {c["below"]} {c["I"]}) {r}',
        call=f'callOk {c["C"]} {c["ph"]} {r} {c["site"]} {c["at"]}', hole=f'holeOk {r}')

def accepted(c, name):
    t = tests(c, name)
    return ''.join(f'\ntheorem {name}_{k} : {wrap(t[k])} = true := by\n  decide +kernel\n' for k in FIELDS) + f'''
/-- **The recording passes the eleven tests.** -/
theorem {name}_ok : RecOk {c["C"]} {c["ph"]} {c["lk"]} {c["I"]} {c["names"]} {name} {c["at"]} {c["site"]} {c["size"]} {c["top"]} :=
  ⟨{', '.join(f'{name}_{k}' for k in FIELDS)}⟩

#guard_axioms {name}_ok
'''

def changes(n, img, r):
    """Changed recordings, each with the test that must refuse it: (name, what is changed, the test, the recording)."""
    code = next(p['va'] // 8 * 8 + 8 for p in img.loads if p['flags'] & 1); w = dict(n['words']); lo, hi = next((p['va'], p['va'] + p['memsz']) for p in img.ph if p['type'] == 0x6474e552)
    rela = next(o for o, y, t, a in img.relas if t == 8 and lo <= o and o + 8 <= hi // 4096 * 4096); slot = next(o for s, o in img.slots if w[o])
    put = lambda k, v: f'{{ {r} with words := WTree.node {N(k)} {N(v % 2**64)} {r}.words {r}.words }}'; maps = lambda f: f'{{ {r} with maps := {r}.maps.map fun m ↦ {f} }}'
    num = lambda f, v: f'{{ {r} with {f} := {N(v)} }}'
    return [('base_moved', 'The base is 8 higher.', 'base', num('base', n['base'] + 8)), ('base_page', 'The base is a page higher.', 'maps', num('base', n['base'] + 4096)),
        ('code_writable', 'The mappings with code are writable.', 'maps', maps('if m.exec then { m with write := true } else m')),
        ('relro_writable', 'All data mappings of the image are writable.', 'maps', maps(f'if m.exec then m else {{ m with write := true }}')),
        ('offset_moved', "The mappings are a page further in their files.", 'maps', maps('{ m with fileOffset := m.fileOffset + 4096 }')),
        ('code_changed', 'A word of the code is not the file\'s.', 'words', put(code, 0)), ('rela_changed', 'One relocated word is 8 higher.', 'relas', put(rela, w[rela] + 8)),
        ('rela_missing', 'No word is relocated.', 'relas', f'{{ {r} with words := WTree.tip }}'), ('statics_readonly', 'Nothing is writable.', 'statics', maps('{ m with write := false }')),
        ('bind_moved', 'The imports are bound outside of the code.', 'binds', f'{{ {r} with binds := {r}.binds.map fun b ↦ {{ b with target := 0 }} }}'),
        ('slot_changed', 'One slot holds another address.', 'slots', put(slot, w[slot] + 1)), ('slot_unbound', 'No import is bound.', 'slots', f'{{ {r} with binds := [] }}'),
        ('thread_moved', 'The thread pointer is 8 higher.', 'thread', num('fs', n['fs'] + 8)), ('thread_below', 'The block is below the image.', 'thread', num('fs', n['below'])),
        ('two_threads', 'The process has two threads.', 'first', num('threads', 2)),
        ('local_changed', 'Each byte of the thread\'s block is another.', 'first', f'{{ {r} with block := {r}.block.map fun b ↦ b ^^^ 1 }}'),
        ('pc_moved', 'The program counter is one instruction byte further.', 'call', num('pc', n['pc'] + 1)), ('ret_moved', 'The return address is one byte further.', 'call', num('ret', n['ret'] + 1)),
        ('stack_moved', 'The stack is not aligned.', 'call', num('rsp', n['rsp'] + 8)), ('flag_set', 'The direction flag is set.', 'call', f'{{ {r} with df := true }}'),
        ('hole_mapped', 'A mapping is in the hole.', 'hole', maps('{ m with address := m.address + 2 ^ 62 }'))]

def refused(c, n, img, name):
    o = ''
    for x, doc, test, r in changes(n, img, name): o += f'\n/-- {doc} -/\nnoncomputable def {x} : Rec :=\n  {wrap(r)}\n\ntheorem {x}_refused : {wrap(tests(c, x)[test])} = false := by\n  decide +kernel\n'
    return o

HEAD = '''
set_option linter.all false
set_option maxRecDepth 100000

namespace {ns}

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.P03
open ProverAsm.Contract.Prove.EntryImage
'''
def prover_names(n, img, entry):
    at = n['pc'] - n['base']; return dict(C='S.C', ph='S.ph', lk='Wave.L.lk', I='proveImageAll', names='loaderNames', at=f'(Cert.entryAt .{entry})', site=N(n['ret'] - n['base'] - 5), size=N(n['below']),
        below=N(n['below']), top=N((img.top + 4095) // 4096 * 4096))
def prover_module(n, img, entry, ns='ProverAsm.P03.Recorded', name='recording', doc='A recording of a process at the first instruction of an entry of the prover', controls=False):
    c = prover_names(n, img, entry)
    end = '' if controls else f'''
/-- **The recorded process has loaded the file**: `hs` is the premise that the process was as the recording says. -/
theorem loaded {{bs : ByteArray}} (hb : bs = img S.C.t S.C.n) {{lib : List (FlatSec Instr ConstExpr)}}
    (hX : (layOf Wave.L.fs Wave.L.ts).structuralOkExt (specOf Wave.L.fs Wave.L.ts) (Wave.L.Xs ++ lib) = true) {{run : EntryRun}} (hs : Shows {name} Cert.file run) :
    NativeRustc.Binary.Elf64.parse bs = .ok Cert.file ∧ P03C .{entry} Cert.file Wave.L.fs Wave.L.ts Wave.L.Xs lib hX run {c["site"]} {c["below"]} {c["size"]} {c["top"]} :=
  Cert.loaded hb hX {name}_ok hs

#guard_axioms loaded
'''
    return f'import ProverAsm.P03.Cert\nimport ProverAsm.Runtime.X64.HexList\n\n/-! Generated by scripts/p03record: {doc}. Never committed. -/\n' + HEAD.format(ns=ns) + rec(n, name) + accepted(c, name) + \
        (refused(c, n, img, name) if controls else '') + end + f'\nend {ns}\n'
