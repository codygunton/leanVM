# SegRunMergeB2's σ generator for the merge's second half (Merge/{Links,Event,Tail}Walks).
# gen2.py reads Probe2.lean's output (p3.txt) and Merge/Table2.lean, writes edges.json;
# emit2.py writes the σ lists and edge theorems into the walks' sources (p/).
# The paths are its scratch layout under /tmp/srmb: point them at yours before use.
import json,re
E=json.load(open('/tmp/srmb/gen/edges.json'))
files={'LinksWalks':[], 'EventWalks':[], 'TailWalks':[]}
for f in files:
    for m in re.finditer(r"sym_walk (\w+) :=", open(f'/tmp/srmb/p/{f}.lean').read()): files[f].append(m.group(1))
def wrap_list(s, ind='  '):
    body=s[1:-1]; parts=[]; depth=0; cur=''
    for ch in body:
        if ch in '([': depth+=1
        if ch in ')]': depth-=1
        if ch==',' and depth==0: parts.append(cur.strip()); cur=''; continue
        cur+=ch
    parts.append(cur.strip())
    return '\n'.join(ind+('[' if i==0 else ' ')+p+(']' if i==len(parts)-1 else ',') for i,p in enumerate(parts))
def wrapexpr(e, ind):
    words=e.split(' '); lines=[]; cur=ind
    for w in words:
        if len(cur)+len(w)+1>100 and cur.strip(): lines.append(cur.rstrip()); cur=ind+'    '
        cur+=w+' '
    lines.append(cur.rstrip()); return '\n'.join(lines)
for f,ws in files.items():
    out=['','/-! ## The edges','',
      'Each leaf at a cut of the second half is checked against the cut\'s template (`Merge.Table2`)',
      'with its ghosts `σ` (written from `Edge.autoσ`; the regions past the target\'s first `p` new at',
      'the edge), its writes within the writable regions and the windows it writes (`lim`). A leaf',
      'whose window writes are not covered by the target\'s dirty ranges writes outer memory',
      '(`At2.next_out`). -/','','@[expose] public section','']
    for w in ws:
        if w not in E: continue
        A,defs,conj,cov,stops=E[w]
        for (n,sig,B,i) in defs:
            out.append(f'/-- The ghosts of `{w}`\'s leaf at `{i}` (`{B}`). -/')
            out.append(f'def {n} : List (Nat × Sym) :=')
            out.append(wrap_list(sig,'  ')); out.append('')
        if conj:
            out.append(f'/-- **`{w}`\'s edges.** -/')
            out.append(f'theorem {w}_edges :')
            out.append(' ∧\n'.join(wrapexpr(c,'    ') for c in conj)+' := by')
            out.append('  decide +kernel'); out.append('')
        if cov:
            out.append(f'/-- `{w}`\'s dirty ranges and writes lie in its targets\' dirty ranges. -/')
            out.append(f'theorem {w}_cov :')
            out.append(' ∧\n'.join(wrapexpr(c,'    ') for c in cov)+' := by')
            out.append('  decide +kernel'); out.append('')
    out.append('end')
    s=open(f'/tmp/srmb/p/{f}.lean').read()
    s=s.split('\n/-! ## The edges')[0].rstrip('\n')
    endl=[l for l in s.split('\n') if l.startswith('end ProverX64V3Clmul')][0]
    s=s.replace(endl,'').rstrip('\n')
    s=s+'\n'+'\n'.join(out)+'\n\n'+endl+'\n'
    if 'Merge.Table2' not in s:
        s=s.replace('public import Elf.X64.Sym.WalkCmd','public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table2\npublic import Elf.X64.Sym.WalkCmd',1)
    open(f'/tmp/srmb/p/{f}.lean','w').write(s)
    print(f, len(s.split('\n')))
