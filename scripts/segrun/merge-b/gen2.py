# SegRunMergeB2's σ generator for the merge's second half (Merge/{Links,Event,Tail}Walks).
# gen2.py reads Probe2.lean's output (p3.txt) and Merge/Table2.lean, writes edges.json;
# emit2.py writes the σ lists and edge theorems into the walks' sources (p/).
# The paths are its scratch layout under /tmp/srmb: point them at yours before use.
import re,sys,json
log=open('/tmp/srmb/p3.txt',errors='replace').read().split('\n')
probe=open('/tmp/srmb/q/Probe2.lean').read()
src={}
for m in re.finditer(r'== (\w+)\\n" \+\+ records2 \(run code jumpTargets (\w+) \(?([\w .]+?)\)?\.i', probe):
    c=m.group(3); src[m.group(1)]=c if ' ' not in c else f'({c})'
cutname={}
for m in re.finditer(r'\| (\d+) => some (\(?[\w .]+?\)?)(?= \||\n)', open('/tmp/srmb/q/Table2.lean').read()):
    cutname[int(m.group(1))]=m.group(2)
def lean(s):
    s=re.sub(r'\s+',' ',s)
    s=s.replace('NativeRustcX64.Sym.','.').replace('NativeRustcX64.SBool.','.')
    s=re.sub(r'\(NativeRustcX64\.(?:BinOp|UnOp|CmpOp)\.(\w+)\)',r'.\1',s)
    s=re.sub(r'NativeRustcX64\.(?:BinOp|UnOp|CmpOp)\.',r'.',s)
    s=re.sub(r'\(Width\.(\w+)\)',r'.\1',s); s=re.sub(r'Width\.(\w+)',r'.\1',s)
    s=re.sub(r'\(Reg64\.(\w+)\)',r'.\1',s); s=re.sub(r'Reg64\.(\w+)',r'.\1',s)
    s=s.replace('( ','(').replace(' )',')').replace('[ ','[').replace(' ]',']')
    assert 'NativeRustcX64' not in s, s
    return s
walks={}; order=[]; cur=None
for l in log:
    m=re.match(r'== (\w+)$',l)
    if m: cur=m.group(1); walks[cur]=[]; order.append(cur); continue
    if l.startswith('EDGE|'): walks[cur].append(l.split('|'))
out={}
for w in order:
    A=src[w]; conj=[]; cov=[]; defs=[]; stops=[]
    for f in walks[w]:
        _,k,kind,i=f[:4]; i=int(i)
        if kind in('stop','call?','other'): stops.append((k,i)); continue
        sig,ext,res,resM,clim,ok,cv,p=f[4:12]
        B=cutname[i]; sig=lean(sig); ext=lean(ext)
        assert ok=='true', (w,f[:4])
        name=f'{w}_σ{k}' if kind=='at' else f'{w}_σ{k}c'
        if len(sig)>60:
            if name not in [d[0] for d in defs]: defs.append((name,sig,B,i))
            sigt=name
        else: sigt=sig
        lim='Serial.writable' if ext=='[]' else f'(Serial.writable ++ {ext})'
        S=f'{w}.S{k}'
        if kind=='at':
            conj.append(f'edgeOk2 {sigt} {A} {B} {p} {S} {lim} = true')
            if cv=='true': cov.append(f'({A}.dirty ++ {lim}).all (covered {sigt} [] {A} {B}) = true')
        else:
            conj.append(f'callOk2 {sigt} {lean(res)} {lean(resM)} {A} {B} {p} {S} {lim} {lean(clim)} [] = true')
    # dedupe identical conjuncts
    dc=[];[dc.append(c) for c in conj if c not in dc]
    dv=[];[dv.append(c) for c in cov if c not in dv]
    out[w]=(A,defs,dc,dv,stops)
json.dump(out,open('/tmp/srmb/gen/edges.json','w'),indent=1,ensure_ascii=False)
for w in order: print(w, len(out[w][2]), len(out[w][3]), out[w][4])
