#!/usr/bin/env python3
"""run.py record [TRACE …] | check [TRACE …] | test: the premises of theorems on real runs of the pinned prover (README.md).

record: runs the program for each trace of traces.json (without a name: the three standard ones), with all stops that the rows ask for, in one run.
check:  evaluates every row on each record; one line for each premise, tab-separated: row, trace, premise, `holds` | `FAILS` | `not checked` | `not reached`, reason or values, ghosts.
        It writes the lines to RECORDS/results.tsv too, and ends with the count of each row over the traces. Exit status 1 if a premise fails.
test:   the tool's own test: known false premises must fail, and the true ones hold.
--rows A,B: these rows alone (a row `test:…` is a known false premise, and is shown only if it is named). RECORDS is $REALRUN_RECORDS, or ~/.cache/leanvm-realrun; it has guests/ (guests/guests.sh) and elf/ (the linked test programs)."""
import argparse, hashlib, json, os, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H]; sys.dont_write_bytecode = True
import change

R = os.environ.get('REALRUN_RECORDS') or os.path.expanduser('~/.cache/leanvm-realrun'); EXE = os.path.dirname(os.path.dirname(H)) + '/.lake/build/bin/realrun'
T = json.load(open(H + '/traces.json')); STANDARD = [n for n, t in T.items() if not t['what'].startswith('special')]

def lean(*a, ok=(0,)):
    """What the Lean program prints."""
    if not os.path.exists(EXE): sys.exit(f'run.py: {EXE} is not built (lake build realrun)')
    p = subprocess.run([EXE, *a], capture_output=True, text=True)
    if p.returncode not in ok: sys.exit(f'run.py: realrun {" ".join(a)}: exit {p.returncode}\n{p.stdout[-2000:]}{p.stderr[-2000:]}')
    return p.stdout

def record(names, rows):
    want = lean('--stops', *rows)
    for n in names:
        t = T[n]; g = f'{R}/guests/{t["guest"]}'
        if hashlib.sha256(open(g, 'rb').read()).hexdigest() != t['sha256']: sys.exit(f'run.py: {g} is not the guest of traces.json')
        with tempfile.TemporaryDirectory() as d, tempfile.NamedTemporaryFile('w', suffix='.jsonl') as q:
            q.write(want); q.flush(); print(f'== {n}: {t["what"]}', flush=True)
            subprocess.run([sys.executable, H + '/record.py', '--elf', f'{R}/elf/{t["elf"]}', '--out', f'{R}/{n}', '--trace', n, '--heap', '--cpus', str(t['cpus']), '--request', q.name, '--',
                *({'GUEST': g, 'OUT': d}.get(x, x) for x in t['args'])], check=True)

def lines(name, rows, where=None): return [l.split('\t') for l in lean('--check', where or f'{R}/{name}', *rows, ok=(0, 1)).splitlines()]

def check(names, rows):
    all_ = [l for n in names for l in lines(n, rows) if rows or not l[0].startswith('test:')]
    with open(R + '/results.tsv', 'w') as f: f.writelines('\t'.join(l) + '\n' for l in all_)
    for l in all_: print('\t'.join(l))
    print()
    for row in dict.fromkeys(l[0] for l in all_):
        by = {n: [l for l in all_ if l[0] == row and l[1] == n] for n in names}; word = lambda ls: {l[3] for l in ls}
        bad = [n for n in names if 'FAILS' in word(by[n])]; late = [n for n in names if 'not reached' in word(by[n])]; good = [n for n in names if n not in bad and n not in late and 'holds' in word(by[n])]
        print(f'{row}: passed {len(good)}/{len(names)}' + (f', FAILS in {", ".join(bad)}' if bad else '') + (f', not reached in {", ".join(late)}' if late else '') +
            f'; not checkable by a run: {len({l[2] for l in all_ if l[0] == row and l[3] == "not checked"})}')
    return any(l[3] == 'FAILS' for l in all_)

def test():
    """Each case: a change of the record `keccak`, a row, and the premises that must fail after it; the same premises must hold before it."""
    from cases import CASES
    src = f'{R}/keccak'; bad = 0; before = {(l[0], l[2]): l for l in lines('keccak', [])}
    with tempfile.TemporaryDirectory(dir=R) as d:
        for what, f, row, premises, held in CASES:
            c = change.Record(src, d + '/r')
            if f: f(c); c.save()
            after = {l[2]: l for l in lines('', ['--rows', row], d + '/r')}
            for p in premises:
                b, a = before.get((row, p)), after.get(p)
                ok = b is not None and a is not None and a[3] == 'FAILS' and b[3] == {True: 'holds', False: 'FAILS', None: 'not checked'}[held]; bad += not ok
                print(f'{"ok " if ok else "BAD"} {what}: {row}, {p}: {b and b[3]} before, {a and a[3]} after ({a and a[4]})')
    print('the tool refuses each false premise' if not bad else f'{bad} cases are wrong'); return bad > 0

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); ap.add_argument('do', choices=['record', 'check', 'test']); ap.add_argument('traces', nargs='*'); ap.add_argument('--rows')
    a = ap.parse_args(); names = a.traces or STANDARD; rows = ['--rows', a.rows] if a.rows else []
    if any(n not in T for n in names): sys.exit(f'run.py: the traces are {", ".join(T)}')
    sys.exit(record(names, rows) if a.do == 'record' else check(names, rows) if a.do == 'check' else test())
