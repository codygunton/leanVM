#!/usr/bin/env python3
"""run.py COMMAND ...: the premises of theorems on real runs of the pinned prover (README.md).

new-row CONSTANT --id ID [--work IDS] [--stop SYM]   writes the file of a row, with a line for each premise, and puts it in the list of rows
complete [--rows A,B]     each premise of each row's theorem has exactly one check: else ERROR and exit status 1
gate                      complete for the rows of landed theorems, on the compiled modules alone, without a record: each build before a landing runs it
record [TRACE ...] [--own NAME | --shared]   runs the program for each trace (without a name: the three standard ones), with all stops that the rows ask for, in one run
check [TRACE ...] [--own NAME]   evaluates the rows; a line for each premise, tab-separated: row, trace, premise, `holds` | `FAILS` | `not checked` | `not reached` | `not recorded`, reason or
                          values, ghosts, time; then a line for each row. Both go to RECORDS too: results.tsv and rows.tsv. Exit status 1 if a premise fails
rows                      judges all rows in RECORDS/results.tsv anew, of all checkouts, and writes rows.tsv
forget ROW ...            takes rows that have another name now out of both files
premises CONSTANT ...     prints the premises, their keys and kinds
depends CONSTANT ... [--roots FILE]   the statements that rest on these constants (`cli/Depends.lean`), tab-separated: the statement, the constants that its text reaches, those that only its proof
                          reaches. The statements are the names in FILE, one in a line; without it the constants of all rows. Needs the compiled modules; about two minutes
draft FILE ...            compiles a draft of a statement outside the repository, so that `new-row` and `complete` find its constants
modules                   the modules that `complete` needs, as arguments of the build
index                     writes RealRun/Rows.lean, the list of the rows, from the files in Rows/ (`scripts/rows-gen.py`; git ignores it); each build and the commands that read rows do it too
test                      the tool's own test: known false premises must fail, and the true ones hold

--rows A,B: these rows alone (a row `test:...` is shown only if it is named). --own NAME: the records of RECORDS/w/NAME, of one worker, in the place of the shared ones, which only
`--shared` writes. A row whose statement is read from a file that has changed since `complete` is `stale text`.
RECORDS is $REALRUN_RECORDS, or ~/.cache/leanvm-realrun; it has guests/ (guests/guests.sh) and elf/ (the linked test programs)."""
import argparse, concurrent.futures, datetime, fcntl, glob, hashlib, json, os, re, subprocess, sys, tempfile, textwrap
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
import change

PKG = os.path.dirname(os.path.dirname(H)); FORMAL = os.path.dirname(os.path.dirname(PKG)); RR = PKG + '/ProverX64V3Clmul/Runtime/RealRun'
R = os.path.realpath(os.environ.get('REALRUN_RECORDS') or os.path.expanduser('~/.cache/leanvm-realrun')); EXE = PKG + '/.lake/build/bin/realrun'; DRAFTS = f'{R}/scratch/{hashlib.sha256(FORMAL.encode()).hexdigest()[:8]}'   # of this checkout
LAKE = next((p for p in (os.path.expanduser('~/.elan/bin/lake'),) if os.path.exists(p)), 'lake')
T = json.load(open(H + '/traces.json')); STANDARD = [n for n, t in T.items() if not t['what'].startswith('special')]
die = lambda m: sys.exit(f'run.py: {m}'); hidden = lambda row: row.startswith('test:') or row == 'host'

def lean(*a, ok=(0,)):
    """What the Lean program prints."""
    if not os.path.exists(EXE): die(f'{EXE} is not built (lake build realrun)')
    p = subprocess.run([EXE, *a], capture_output=True, text=True)
    if p.returncode not in ok: die(f'realrun {" ".join(a)}: exit {p.returncode}\n{p.stdout[-2000:]}{p.stderr[-2000:]}')
    return p.stdout

def fresh():
    """Writes the list of the rows, and refuses a program that is older than its sources: a build of the modules alone does not link it again."""
    index()
    p = subprocess.run([LAKE, 'build', '--no-build', 'realrun'], cwd=PKG, capture_output=True, text=True)
    if p.returncode: die(f'{EXE} is not of these sources (lake build realrun)\n{p.stdout[-600:]}{p.stderr[-600:]}')

# the premises of a constant

def places(const):
    """The sources that can declare the constant: (package folder, module), those with its whole name in their text first."""
    last = const.split('.')[-1]; o = []
    pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:public |protected |private |noncomputable |nonrec )*(?:theorem|def|abbrev|structure|lemma)\s+(?:[^\s:({\[]+\.)?' + re.escape(last) + r'(?=[\s:({\[])', re.M)
    files = subprocess.run(['grep', '-rlwF', '--include=*.lean', '--exclude-dir=.lake', last, FORMAL + '/Proofs/lean_prover_asm', FORMAL + '/Proofs/prover_end', FORMAL + '/Bridge', FORMAL + '/Proofs/elf', *([DRAFTS] if os.path.isdir(DRAFTS) else [])],
        capture_output=True, text=True).stdout.splitlines()
    for f in files:
        t = open(f).read()
        if not pat.search(t): continue
        full = any(re.search(r'^\s*namespace\s+' + re.escape(x) + r'\s*$', t, re.M) for x in ['.'.join(const.split('.')[:i]) for i in range(2 if const.count('.') > 1 else 1, const.count('.') + 1)])
        if f.startswith(DRAFTS): o.append((full, PKG, os.path.relpath(f, DRAFTS)[:-5]))
        elif f.startswith(FORMAL + '/Bridge/'): o.append((full, PKG, 'Bridge.' + os.path.relpath(f, FORMAL + '/Bridge')[:-5].replace('/', '.')))
        else: p = '/'.join(f.split('/')[:len(FORMAL.split('/')) + 2]); o.append((full, p if p.endswith('prover_end') else PKG, os.path.relpath(f, p)[:-5].replace('/', '.')))
    o = [x for x in o if x[0] or not any(y[0] for y in o)]; landed = [x for x in o if not os.path.exists(f'{DRAFTS}/{x[2]}.lean')]   # a landed statement goes before its draft
    return [(p, m) for _, p, m in landed or o]

sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
plain = lambda f: os.path.basename(f)[:-5].replace('.', '_').replace('-', '_')   # a draft's module
def text(const):
    """The file that the statement was read from, and its hash: what `stale` compares."""
    ps = places(const)
    if not ps: return {}
    p, m = ps[0]
    if os.path.exists(f'{DRAFTS}/{m}.lean'): return dict(file=f'draft:{m}', text=sha(f'{DRAFTS}/{m}.lean'))
    f = f'{FORMAL}/{m.replace(".", "/")}.lean' if m.startswith('Bridge.') else f'{p}/{m.replace(".", "/")}.lean'
    return dict(file=os.path.relpath(f, FORMAL), text=sha(f))

def stale(k):
    """Why the keys `k` (of keys.json) are not about the current statement: another draft in RECORDS/drafts, another file here, or a newer one on the main branch."""
    if 'text' not in k: return 'not compared with the current text: run.py complete'
    f = k['file']
    if f.startswith('draft:'):
        cur = [g for g in glob.glob(f'{R}/drafts/*.lean') if plain(g) == f[6:]]
        return '' if cur and sha(cur[0]) == k['text'] else f'stale text: the draft {f[6:]} is another one now: run.py draft, then complete'
    if not os.path.exists(f'{FORMAL}/{f}') or sha(f'{FORMAL}/{f}') != k['text']: return f'stale text: {f} is another one here: run.py complete'
    git = lambda *a: subprocess.run(['git', '-C', FORMAL, *a], capture_output=True, text=True); main = 'fork/prover-fv/main'; base = git('merge-base', 'HEAD', main).stdout.strip()
    return f'stale text: main has a newer {f}: merge it, then run.py complete' if base and git('diff', '--quiet', base, main, '--', f'./{f}').returncode == 1 else ''

SHORT = lambda t: re.sub(r'(?:[A-Za-z_]\w*\.)+(?=[A-Za-z_]\w*)', lambda m: '' if m[0][0].isupper() else m[0], t)
def lean_path():
    """The compiled modules of both packages, and the drafts."""
    return ':'.join(dict.fromkeys(':'.join(subprocess.run([LAKE, 'env', 'printenv', 'LEAN_PATH'], cwd=p, capture_output=True, text=True).stdout.strip() for p in (PKG, os.path.dirname(PKG) + '/prover_end')).split(':'))) + ':' + DRAFTS

def old_modules(mods, strict):
    """Those of the modules that are not compiled, or from another text than the source has now."""
    ok = lambda ms: not ms or subprocess.run([LAKE, 'build', '--no-build', *('+' + m for m in ms)], cwd=PKG, capture_output=True).returncode == 0
    if ok(mods): return set()
    if strict: die('a module of a theorem is not compiled from the text it has now: build lean_prover_asm first')
    with concurrent.futures.ThreadPoolExecutor(12) as ex: return {m for m, good in zip(mods, ex.map(lambda m: ok([m]), mods)) if not good}

def premises(consts, strict=False):
    """The answer of `cli/Premises.lean` for each constant; it needs the compiled module."""
    by = {}; o = {}
    for c in dict.fromkeys(consts):
        ps = places(c)
        if not ps: o[c] = dict(const=c, error='no source declares it'); continue
        by.setdefault(ps[0][0], []).append((c, [m for p, m in ps if p == ps[0][0]]))
    def ask(pkg, path, l):
        p = subprocess.run(['lean', '--run', PKG + '/cli/Premises.lean', *(f'{c}={",".join(ms)}' for c, ms in l)], cwd=pkg, capture_output=True, text=True,
            env=dict(os.environ, LEAN_PATH=path, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']))
        if p.returncode not in (0, 1) or 'error:' in p.stderr: die(f'cli/Premises.lean: {p.stdout[-1000:]}{p.stderr[-2000:]}')
        return [dict(json.loads(x), package=pkg) for x in p.stdout.splitlines() if x.startswith('{')]
    old = old_modules(sorted({m for p, l in by.items() if p == PKG for _, ms in l for m in ms[:1] if not os.path.exists(f'{DRAFTS}/{m}.lean')}), strict)
    for c, m in [(c, ms[0]) for p, l in by.items() if p == PKG for c, ms in l if ms[0] in old]: o[c] = dict(const=c, error=f'its module is not compiled here: build it first (+{m})')
    by = {p: [x for x in l if x[0] not in o] for p, l in by.items()}
    jobs = []; path = lean_path()
    for pkg, l in by.items():   # a process for each module, for the import takes the time
        mods = {}
        for c, ms in l: mods.setdefault(tuple(ms), []).append((c, ms))
        jobs += [(pkg, path, x) for x in mods.values()]
    with concurrent.futures.ThreadPoolExecutor(12) as ex:
        for l in ex.map(lambda x: ask(*x), jobs): o.update((j['const'], j) for j in l)
    for c, j in o.items():
        m = re.search(r'object file \S+ of module (\S+) does not exist', j.get('error', ''))
        if m: j['error'] = f'its module is not compiled here: build it first (+{m[1]})'
    return o

def depends(consts, roots):
    fs = []
    for p in lean_path().split(':'):
        s = f'{p}/../../../..'   # the package of the compiled modules; a file without its source is old
        if os.path.realpath(s).startswith(FORMAL): fs += ((os.path.relpath(f, p)[:-6].replace('/', '.'), f, s) for f in glob.glob(p + '/**/*.olean', recursive=True))
    fs = [f'{m}\t{f}' for m, f, s in fs if any(os.path.exists(f'{s}{u}/{m.replace(".", "/")}.lean') for u in ('', '/..'))]
    with tempfile.TemporaryDirectory() as t:
        if not roots: open(roots := t + '/roots', 'w').write('\n'.join({x['thm'] for x in row_keys([]).values()}))
        open(t + '/files', 'w').write('\n'.join(fs))
        return subprocess.run([os.path.expanduser('~/.elan/bin/lean'), '--run', PKG + '/cli/Depends.lean', t + '/files', roots, *consts], cwd=PKG).returncode

def compare(names, j):
    """The errors of a row, and what is odd; `names`: the premises of the row, each with its reason if no run decides it."""
    ps = {p['key']: p for p in j['premises']}; kids = {}; err, odd = [], []; seen = {}
    for p in ps.values():
        if p['parent']: kids.setdefault(p['parent'], []).append(p['key'])
    def up(k):
        while ps[k]['parent']: k = ps[k]['parent']; yield k
    def down(k): return [y for x in kids.get(k, []) for y in [x, *down(x)]]
    for name, why in names:
        if name.startswith('+ '): continue
        if name.endswith('*'):   # all premises below one part, not checked for one reason
            if not why or not any(k.startswith(name[:-1]) for k in ps): err.append(f'no key, or no reason: {name}')
            for k in ps:
                if k.startswith(name[:-1]) and not kids.get(k): seen[k] = why
            odd.append(f'{name}: {why}'); continue
        for k in name.split(' & '):
            if k not in ps: err.append(f'unknown key: {k}'); continue
            if k in seen: err.append(f'double: {k}')
            seen[k] = why
            if why == 'TODO': err.append(f'to do: {k}')
            elif why.startswith('by theorem '):
                if not places(why[11:]): err.append(f'{k}: no source declares {why[11:]}')
            elif why and any(ps[x]['kind'] == 'plain' for x in down(k)): err.append(f'not checked as a whole, but it has parts that a run can show: {k} ({", ".join(down(k))})')
            elif why and ps[k]['kind'] == 'plain': odd.append(f'{k}: {why}')
    for k, p in ps.items():
        above = [x for x in up(k) if x in seen]
        if k in seen and above: err.append(f'double: {k}, and {above[0]} has it already')
        if k in seen or above or any(x in seen for x in down(k)): continue
        if not p['parent'] or any(x in seen for x in down(p['parent'])): err.append(f'missing: {k}: {SHORT(p["text"])}')
    return err, odd

def row_keys(rows, out=None):
    o = {}
    for l in (lean('--keys', *rows) if out is None else out).splitlines():
        row, thm, work, stops, name, why, own, draft = l.split('\t'); o.setdefault(row, dict(thm=thm, work=work, stops=int(stops), names=[], traces=own.split(',') if own else [], draft=bool(draft)))['names'].append((name, why))
    return o

def judge(thm, names, j):
    """The state of a row's keys, its errors, and its premises of the kind `plain` that are not checked."""
    err, odd = ([f'{thm}: {j["error"]}'], []) if 'error' in j else compare(names, j); n = sum(not o.split(': ', 1)[1].startswith(('free: ', 'a statement on the model')) for o in odd)
    return f'{len(err)} errors' if err else f'{n} plain ones not checked' if n else 'ok', err, odd

def landed(x):
    """The error of a row whose theorem and mark do not fit: see `Row.draft`."""
    global DRAFTS
    keep, DRAFTS = DRAFTS, '/nonexistent'; last = x['thm'].split('.')[-1]; ps = places(x['thm']); DRAFTS = keep
    if x['draft']: return [f'{x["thm"]} is marked as a draft, but {ps[0][1]} has a {last}: name that one'] if ps else []
    return [] if ps else [f'{x["thm"]}: no module of this tree has it, and the row is not marked as a draft']

def gate():
    """What `complete` finds for the rows of landed theorems, read from the compiled modules alone: for a build before a landing. It writes nothing but the list of the rows."""
    global DRAFTS
    index(); DRAFTS = '/nonexistent'; p = subprocess.run([LAKE, 'env', 'lean', '--run', 'cli/RealRun.lean', '--keys'], cwd=PKG, capture_output=True, text=True)
    if p.returncode: die(f'cli/RealRun.lean: {p.stdout[-1000:]}{p.stderr[-2000:]}')
    rs = {r: x for r, x in row_keys([], p.stdout).items() if not hidden(r)}; js = premises([x['thm'] for x in rs.values() if not x['draft']], True); bad = 0
    for r, x in rs.items():
        err = landed(x) or ([] if x['draft'] else judge(x['thm'], x['names'], js[x['thm']])[1]); bad += bool(err)
        for e in err: print(f'error: row {r}: {e}')
    print(f'{len(rs)} rows, {sum(x["draft"] for x in rs.values())} of drafts, {bad} with errors'); return bad > 0

def complete(rows):
    rs = {r: x for r, x in row_keys(rows).items() if not hidden(r)}; js = premises([x['thm'] for x in rs.values()]); bad = 0; state = {}
    for r, x in rs.items():
        j = js[x['thm']]; s, err, odd = judge(x['thm'], x['names'], j); l = landed(x); err += l; s = f'{len(err)} errors' if l else s; bad += bool(err)
        if not re.search('is not compiled here|no source declares it', j.get('error', '')): state[r] = dict(state=s, **text(x['thm']))
        print(f'{r}: ' + (f'ok, {len(j["premises"])} keys of {x["thm"]}' if s == 'ok' else s))
        for e in err: print(f'  ERROR {e}')
        for e in odd: print(('  look: ' if re.search(': (free: |a statement on the model)', e) else '  OPEN ') + e)
    save_keys(state)
    return bad > 0

def save_keys(state):
    with locked('keys.json') as p:
        old = json.load(open(p)) if os.path.exists(p) else {}
        old.update({r: dict(s, time=now()) for r, s in state.items()}); json.dump(old, open(p, 'w'), indent=0)

def table(name): return [l.rstrip('\n').split('\t') for l in open(f'{R}/{name}')] if os.path.exists(f'{R}/{name}') else []

FREE = ('free: ', 'a statement on the model', 'a contract ')
OPEN = ('by theorem ', 'the check says true', 'the rest holds', 'holds of the masked state', 'holds of the view', 'open: ')   # the answers of a check that saw the record

def line(row, work, thm, ls, state, t, names=(), traces=()):   # the last field: check_hash
    """The line of rows.tsv. `names`: the row's premises, with the reason of each that no run decides; any other `not checked` was decided on the record, and its row is no pass. `traces`: the row's own."""
    if traces: ls = [l for l in ls if l[1] in traces]
    res = result(ls, traces); never = {n for n, why in names if why and not why.startswith('by theorem ') and not (n.startswith('+ ') and not why.startswith(FREE))}; late = [l for l in ls if l[3] == 'not checked' and not l[4].startswith('free: ') and (l[2] not in never if names else l[4].startswith(OPEN))]
    if state != 'ok' or late: res[0] = dict([('passed', 'partly'), ('nothing to run', 'not yet run')]).get(res[0], res[0])   # a missing or an open premise is no pass
    if state.startswith('stale text'): res[0] = 'stale text'
    return [row, work, thm, *res, str(len({l[2] for l in ls if l[3] == 'not checked'})), t, state, ','.join(sorted({l[4][11:].split('; ')[0] for l in ls if l[4].startswith('by theorem ')})), *next((l[7:10] for l in ls if len(l) > 9), [''] * 3)]

def own_traces(score): return [n for n in score.partition(' on ')[2].split(',') if n]   # of a row that this checkout does not have

def again():
    """All rows of results.tsv, of all checkouts, judged anew by this version."""
    ls = table('results.tsv'); rs = [r for r in table('rows.tsv') if any(l[0] == r[0] for l in ls)]; js = premises([r[2] for r in rs]); out = []; state = {}; here = row_keys([])
    for r in rs:
        mine = [l for l in ls if l[0] == r[0]]; names = list(dict.fromkeys((l[2], re.sub(r'^(by theorem [^;]*).*', r'\1', l[4]) if l[3] == 'not checked' else '') for l in mine if l[1] == mine[0][1])); s = judge(r[2], names, js[r[2]])[0]
        if 'is not compiled here' in js[r[2]].get('error', ''): s = 'not compiled here'
        k = dict(state=s, **text(r[2])); state[r[0]] = k; s = stale(k) or s; out.append(line(r[0], r[1], r[2], mine, s, r[8], here.get(r[0], {}).get('names', ()), here[r[0]]['traces'] if r[0] in here else own_traces(r[4]))); print(f'{r[0]}: {r[3]} -> {out[-1][3]}; keys: {s}')
    save_keys(state); merge('rows.tsv', out, 1)

def forget(ids):
    """Takes rows that have another name now out of the answers."""
    for name in ('results.tsv', 'rows.tsv'):
        with locked(name) as p:
            keep = [l for l in open(p) if l.split('\t')[0] not in ids]
            with tempfile.NamedTemporaryFile('w', dir=R, delete=False) as f: f.writelines(keep)
            os.replace(f.name, p)

# a new row

def new_row(const, id, work, stop):
    f = re.sub(r'\W', '_', id); path = f'{RR}/Rows/{f}.lean'; ident = 'row' + f[0].upper() + f[1:]
    if os.path.exists(path): die(f'{path} is there')
    j = premises([const])[const]
    if 'error' in j: die(f'{const}: {j["error"]}')
    kids = {}; o = []
    for p in j['premises']:
        if p['parent']: kids.setdefault(p['parent'], []).append(p)
    def note(p, ind): return textwrap.fill(f'`{p["key"]}` [{p["kind"]}]: {SHORT(p["text"])}', 172, initial_indent=f'{ind}-- ', subsequent_indent=f'{ind}--   ', break_long_words=False, break_on_hyphens=False)
    def line(p): return (f'      .notChecked "{p["key"]}" "a contract over all states"' if p['kind'] == 'contract' and not p['key'].endswith('step1') else
        f'      .notChecked "{p["key"]}" "a free predicate"' if p['kind'] == 'free' else f'      .todo "{p["key"]}"')
    leaves = lambda p: [y for x in kids[p['key']] for y in leaves(x)] if p['key'] in kids else [p]
    def write(p, lead=''):
        ks = kids.get(p['key'], [])
        if ks and any(k['kind'] != 'plain' for k in leaves(p)):   # some parts can never be checked: a line for each part
            for i, k in enumerate(ks): write(k, (lead + note(p, '      ') + '\n') if i == 0 else '')
        else: o.append(lead + note(p, '      ') + ''.join('\n' + note(k, '        ') for k in ks) + '\n' + line(p))
    for p in j['premises']:
        if not p['parent']: write(p)
    e = lambda s: s.replace('-/', '- /')
    stops = f'{{ id := "{stop}", sym := some "{stop}" }}' if stop else ''
    text = f"""module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# {id}

`{const}`. TODO: one sentence on what the theorem says and at which place of the run the row checks it.

The variables, and how each is read from the record (TODO):

{chr(10).join(e(textwrap.fill(f"- `{n} : {SHORT(t)}`: TODO", 176, subsequent_indent="  ", break_long_words=False)) for n, t in j["vars"]) or "- none"}

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

{chr(10).join(e(textwrap.fill(f"- {SHORT(t)}", 176, subsequent_indent="  ", break_long_words=False)) for t in j["claims"]) or "- the contract alone"}
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def {ident} : Row where
  id := "{id}"
  thm := "{const}"
  work := [{", ".join(f'"{w}"' for w in work)}]
  stops := [{stops}]
  premises := [
{(","+chr(10)).join(o)}]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
"""
    open(path, 'w').write(text); index(); print(f'{path}: {len(o)} lines to fill, {len(j["premises"])} keys')

def index():
    """Writes the list of the rows (`scripts/rows-gen.py`)."""
    subprocess.run([sys.executable, '-I', PKG + '/scripts/rows-gen.py'], check=True, stdout=subprocess.DEVNULL)

def draft(files):
    """`lean -o` for each file, in the order given and then what they need; nothing goes into the repository."""
    os.makedirs(DRAFTS, exist_ok=True); env = dict(os.environ, LEAN_PATH=lean_path(), PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    src = {os.path.basename(f)[:-5].replace('.', '_').replace('-', '_'): f for f in files}
    near = {os.path.basename(f)[:-5].replace('.', '_').replace('-', '_'): f for d in {os.path.dirname(os.path.abspath(f)) for f in files} for f in glob.glob(d + '/*.lean')}; done = {}; need = set(); path = env['LEAN_PATH'].split(':')
    there = lambda i: any(os.path.exists(f'{d}/{i.replace(".", "/")}.olean') for d in path)
    def go(m, f):
        if m in done: return done[m]
        done[m] = False; t = open(f).read()
        imps = re.findall(r'^(?:public )?(?:meta )?import (?:all )?(\S+)', t, re.M); bad = [i for i in imps if i in near and not go(i, near[i])]; late = [i for i in imps if i not in near and not there(i)]
        need.update('+' + i for i in late)
        if bad or late: print(f'{m}: ' + (f'its import {bad[0]} fails' if bad else f'{len(late)} imports are not compiled here')); return False
        open(f'{DRAFTS}/{m}.lean', 'w').write(t); p = subprocess.run(['lean', f'--root={DRAFTS}', '-o', f'{DRAFTS}/{m}.olean', '-i', f'{DRAFTS}/{m}.ilean', f'{DRAFTS}/{m}.lean'], cwd=PKG, env=env, capture_output=True, text=True)
        done[m] = p.returncode == 0; print(f'{m}: ' + ('ok' if done[m] else 'FAILS\n' + '\n'.join('  ' + l.split('/')[-1] for l in (p.stdout + p.stderr).splitlines() if re.search(r'error[:(]|must be', l))[:3000])); return done[m]
    ok = all([go(m, f) for m, f in src.items()])
    if need: print('build first (a module that is gone from this tree stops the build):', ' '.join(sorted(need)))
    return not ok

# records and answers

now = lambda: datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
class locked:
    """One writer at a time for the file of RECORDS."""
    def __init__(s, name): s.p = f'{R}/{name}'
    def __enter__(s): s.f = open(s.p + '.lock', 'w'); fcntl.flock(s.f, fcntl.LOCK_EX); return s.p
    def __exit__(s, *_): s.f.close()

def merge(name, new, width):
    """Puts the lines into the file, each in the place of the old one with the same first `width` fields."""
    with locked(name) as p:
        old = [l.rstrip('\n').split('\t') for l in open(p)] if os.path.exists(p) else []; rows = {l[0] for l in new}; traces = {(l[0], l[1]) for l in new}
        keep = [l for l in old if (l[0] not in rows if width == 1 else (l[0], l[1]) not in traces)]
        with tempfile.NamedTemporaryFile('w', dir=R, delete=False) as f: f.writelines('\t'.join(l) + '\n' for l in sorted(keep + new, key=lambda l: l[0]))
        os.replace(f.name, p)

def record(names, rows, folder):
    want = lean('--stops', *rows)
    if not want.strip(): die('these rows ask for no stop')
    for n in names:
        t = T[n]; g = f'{R}/guests/{t["guest"]}'; out = f'{folder}/{n}'
        if hashlib.sha256(open(g, 'rb').read()).hexdigest() != t['sha256']: die(f'{g} is not the guest of traces.json')
        with tempfile.TemporaryDirectory() as d, tempfile.NamedTemporaryFile('w', suffix='.jsonl') as q:
            q.write(want); q.flush(); print(f'== {n}: {t["what"]}', flush=True); os.makedirs(folder, mode=0o700, exist_ok=True)
            subprocess.run([sys.executable, H + '/record.py', '--elf', f'{R}/elf/{t["elf"]}', '--out', out + '.new', '--trace', n, '--heap', '--cpus', str(t['cpus']), '--request', q.name, '--',
                *({'GUEST': g, 'OUT': d}.get(x, x) for x in t['args'])], check=True)
            if os.path.exists(out): subprocess.run(['chmod', '-R', 'u+w', out], check=True)
            subprocess.run(['rm', '-rf', out], check=True); os.rename(out + '.new', out)
            if folder == R: subprocess.run(['chmod', '-R', 'a-w', out], check=True)   # the shared ones

PARALLEL = 8   # a record of `recursion` takes about 3 GB in each process
def lines(where, rows, only=None):
    """The answers of the rows (`only`: of these), each row in a process of its own: one row can take minutes."""
    all_ = [d for l in lean('--defs').splitlines() for d in l.split('\t')[1].split(',')]
    if rows and (gone := [r for r in rows[1].split(',') if r not in all_]): die(f'no such row: {", ".join(gone)} (after a merge: run.py index, then build)')
    ids = [d for d in all_ if (not rows or d in rows[1].split(',')) and (only is None or d in only)]
    with concurrent.futures.ThreadPoolExecutor(PARALLEL) as ex: return [l.split('\t') for o in ex.map(lambda i: lean('--check', where, '--rows', i, ok=(0, 1)), ids) for l in o.splitlines()]

class current:
    """The record in `folder` with the image for this checkout's function lists: the image is made from the program alone, so a list that got a function since the run makes no record old. For another program it is."""
    def __init__(s, folder, n):
        from record import image
        s.dir = None; s.folder = folder; elf = os.path.realpath(f'{R}/elf/{T[n]["elf"]}'); sha = hashlib.sha256(open(elf, 'rb').read()).hexdigest()
        if not os.path.exists(folder + '/record.json'): die(f'{folder}: no record')
        if f'"binary_sha256": "{sha}"' not in open(folder + '/record.json').read(): die(f'{folder}: stale record, of another program than {elf}: record again')
        s.image = image(elf)
    def __enter__(s):
        if open(s.image).read() == open(s.folder + '/image.json').read(): return s.folder
        s.dir = tempfile.TemporaryDirectory(dir=R)
        for f in os.listdir(s.folder): os.symlink(s.image if f == 'image.json' else f'{s.folder}/{f}', f'{s.dir.name}/{f}')
        return s.dir.name
    def __exit__(s, *_): s.dir and s.dir.cleanup()

def checked(folder, n, rows, only=None):
    with current(f'{folder}/{n}', n) as d: return lines(d, rows, only)

def plan(names, info, named):
    """The traces to check, each with its rows (`None`: all). A row that is not named is not checked on a trace that it is not judged on. Without names, a row with traces of its own is checked on these, and the others on the standard ones."""
    if names and named: return [(n, None) for n in names]
    if names: return [(n, [r for r, x in info.items() if n in x['traces'] or not x['traces']]) for n in names]
    own = {r: x['traces'] for r, x in info.items() if x['traces']}; rest = [r for r in info if r not in own]
    return ([(n, rest if own else None) for n in STANDARD] if rest else []) + [(n, [r for r in own if n in own[r]]) for n in dict.fromkeys(n for ns in own.values() for n in ns)]

def absent(n, only, info): return [[r, n, p, 'not recorded', f'no record of {n}', ''] for r in only for p in dict.fromkeys(p for p, _ in info[r]['names'])]

def result(ls, traces=()):
    """What rows.tsv says of a row, from its lines on the standard traces, or on its own: then the score names them (`1/1 on twice`)."""
    names = traces or STANDARD
    by = {n: {l[3] for l in ls if l[1] == n} for n in names}; bad = [n for n in names if 'FAILS' in by[n]]; late = [n for n in names if by[n] & {'not reached', 'not recorded'}]
    good = [n for n in names if 'holds' in by[n] and n not in bad + late]; every = set().union(*by.values())
    word = 'failed' if bad else 'not yet run' if any(l[4] == 'TODO' for l in ls) else 'nothing to run' if every == {'not checked'} else 'passed' if len(good) == len(names) else 'partly' if good else 'not yet run'
    return [word, f'{len(good)}/{len(names)}' + (f' on {",".join(traces)}' if traces else ''), ','.join(bad), ','.join(late)]

def hashes():
    """check_hash of each row (`cli/CheckHash.lean`), once for each build of the program."""
    store = PKG + '/.lake/build/check_hash.json'; mark = str(os.stat(EXE).st_mtime_ns)
    if os.path.exists(store) and (o := json.load(open(store)))['mark'] == mark: return o['rows']
    defs = [l.split('\t') for l in lean('--defs').splitlines()]; lib = PKG + '/.lake/build/lib/lean/ProverX64V3Clmul/Runtime/RealRun'
    with tempfile.NamedTemporaryFile('w') as f:
        f.write('\n'.join(sorted(glob.glob(lib + '/**/*.olean', recursive=True))) + '\n'); f.flush()
        p = subprocess.run([os.path.expanduser('~/.elan/bin/lean'), '--run', PKG + '/cli/CheckHash.lean', f.name, *(d for d, _ in defs)], cwd=PKG, capture_output=True, text=True)
    if p.returncode: die(f'cli/CheckHash.lean: {p.stdout[-1000:]}{p.stderr[-2000:]}')
    by = dict(l.split('\t') for l in p.stdout.splitlines()); o = {i: by[d] for d, ids in defs for i in ids.split(',')}; json.dump(dict(mark=mark, rows=o), open(store, 'w')); return o

def origin():
    """The commit of this checkout, `+` after it if the check's code has changes that are not committed; and the file of each row."""
    git = lambda *a: subprocess.run(['git', '-C', PKG, *a], capture_output=True, text=True).stdout.strip(); at = {}
    for f in glob.glob(RR + '/Rows/*.lean'): at.update((d, os.path.relpath(f, PKG)) for d in re.findall(r'^def ([^\s:]+) : (?:List )?Row\b', open(f).read(), re.M))
    return git('rev-parse', 'HEAD') + ('+' if git('status', '--porcelain', '--', 'ProverX64V3Clmul/Runtime/RealRun') else ''), {i: at.get(l.split('\t')[0].split('.')[-1], '') for l in lean('--defs').splitlines() for i in l.split('\t')[1].split(',')}

def check(names, rows, folder):
    t = now(); H_ = hashes(); commit, at = origin(); info = row_keys(rows); got = lambda n, only: absent(n, only, info) if only and n not in STANDARD and not os.path.exists(f'{folder}/{n}/record.json') else checked(folder, n, rows, only)
    all_ = [l + [t, H_.get(l[0], ''), commit, at.get(l[0], '')] for n, only in plan(names, info, bool(rows)) for l in got(n, only) if rows or not l[0].startswith('test:')]
    for l in all_: print('\t'.join(l[:6]))
    show = [l for l in all_ if not hidden(l[0])]; merge('results.tsv', show, 2)
    old = table('results.tsv'); keys = json.load(open(R + '/keys.json')) if os.path.exists(R + '/keys.json') else {}
    out = [line(row, info[row]['work'], info[row]['thm'], [l for l in old if l[0] == row], (stale(keys[row]) or keys[row]['state']) if row in keys else 'not compared: run.py complete', t, info[row]['names'], info[row]['traces']) for row in dict.fromkeys(l[0] for l in show)]
    merge('rows.tsv', out, 1); print()
    for o in out: print(f'{o[0]}: {o[3]} {o[4]}' + (f', FAILS in {o[5]}' if o[5] else '') + (f', not reached or not recorded in {o[6]}' if o[6] else '') + f'; not checkable by a run: {o[7]}; keys: {o[9]}')
    return any(l[3] == 'FAILS' and not l[0].startswith('test:') for l in all_)

def test():
    """Each case: a change of the shared record `keccak`, a row, and the premises that must fail after it; the same premises must hold before it."""
    from cases import CASES
    src = f'{R}/keccak'; bad = 0; before = {(l[0], l[2]): l for l in lines(src, [])}
    with tempfile.TemporaryDirectory(dir=R) as d:
        for what, f, row, ps, held in CASES:
            c = change.Record(src, d + '/r')
            if f: f(c); c.save()
            after = {l[2]: l for l in lines(d + '/r', ['--rows', row])}
            for p in ps:
                b, a = before.get((row, p)), after.get(p)
                ok = b is not None and a is not None and a[3] == 'FAILS' and b[3] == {True: 'holds', False: 'FAILS', None: 'not checked'}[held]; bad += not ok
                print(f'{"ok " if ok else "BAD"} {what}: {row}, {p}: {b and b[3]} before, {a and a[3]} after ({a and a[4]})')
    line_ = lambda n, v: ['R', n, 'h', v, '', '']
    for what, ls, own, want in [('a row on its own trace', [line_('twice', 'holds')], ['twice'], ['passed', '1/1 on twice']), ('its record is missing', [], ['twice'], ['not yet run', '0/1 on twice']),
            ('its stop is not recorded', [line_('twice', 'holds'), line_('twice', 'not recorded')], ['twice'], ['not yet run', '0/1 on twice']), ('another trace does not count for it', [line_(n, 'holds') for n in STANDARD], ['twice'], ['not yet run', '0/1 on twice']),
            ('a row without traces', [line_(n, 'holds') for n in STANDARD], [], ['passed', f'{len(STANDARD)}/{len(STANDARD)}'])]:
        r = line('R', 'R', 't', ls, 'ok', '', (), own)[3:5]; bad += r != want; print(f'{"ok " if r == want else "BAD"} the score, {what}: {" ".join(r)}')
    print('the tool refuses each false premise' if not bad else f'{bad} cases are wrong'); return bad > 0

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('do', choices='new-row complete gate record check rows forget premises depends draft modules index test'.split()); ap.add_argument('names', nargs='*')
    for x in ('rows', 'own', 'id', 'work', 'stop'): ap.add_argument('--' + x)
    ap.add_argument('--roots'); ap.add_argument('--shared', action='store_true'); a = ap.parse_args(); rows = ['--rows', a.rows] if a.rows else []
    if a.do in ('record', 'check', 'complete', 'test'): fresh()
    if a.do in ('record', 'check'):
        names = a.names or STANDARD; folder = f'{R}/w/{a.own}' if a.own else R
        if any(n not in T for n in names): die(f'the traces are {", ".join(T)}')
        if a.do == 'record' and bool(a.own) == a.shared: die('record --own NAME (or --shared, for the owner of the shared records)')
        if a.shared and rows: die('the shared records have the stops of all rows')
        sys.exit(record(names, rows, folder) if a.do == 'record' else check(a.names, rows, folder))
    if a.do == 'new-row': sys.exit(new_row(a.names[0], a.id or die('--id'), (a.work or a.id).split(','), a.stop) if len(a.names) == 1 else die('one constant'))
    if a.do == 'premises':
        for j in premises(a.names).values():
            print(j['const'], '' if 'error' not in j else 'ERROR ' + j['error'])
            for n, t in j.get('vars', []): print(f'  var {n} : {SHORT(t)}')
            for p in j.get('premises', []): print(f'  {"  " if p["parent"] else ""}{p["key"]} [{p["kind"]}] {SHORT(p["text"])}')
            for c in j.get('claims', []): print(f'  claim {SHORT(c)}')
        sys.exit()
    if a.do == 'depends': sys.exit(depends(a.names or die('a constant'), a.roots))
    if a.do == 'modules': print(' '.join(sorted({'+' + places(x['thm'])[0][1] for r, x in row_keys(rows).items() if not hidden(r) and places(x['thm'])}))); sys.exit()
    sys.exit(dict(complete=lambda: complete(rows), gate=gate, draft=lambda: draft(a.names), index=index, test=test, rows=again, forget=lambda: forget(a.names))[a.do]())
