import sys,re
sys.path.insert(0,'/tmp/pg25'); sys.path.insert(0,'/tmp/pg25/gen')
import g4, g4walks
DEAD={6842,7239,7415,7541,7621,7862,7878,7885,7890,4262,4510}
CL={3784:'[(0, 488, 512)]',3839:'[(0, 1272, 1288)]',3948:'[(0, 1720, 1736)]',4121:'[(0, 328, 344)]',
    7383:'[(0, 488, 504)]',7395:'[(0, 488, 504)]',7406:'[(0, 488, 504)]'}
def parse(path):
    M={}
    for line in open(path):
        p=line.split()
        if p: M[p[0]]=[tuple(x.split(':')) for x in p[1:]]
    return M
info={}
for c in g4.CUTS:
    out,vr,rs,ws,al,born,ro,dirty=g4.regsAt(c)
    info[c]=dict(regs=out,vregs=vr,rs=rs,al=al)
RN={v:k for k,v in g4.G.items()}
def sigma(T,S,res_ghosts=()):
    I=info[T]; out=[]
    for r in I['regs']:
        m=re.match(r'\(\.(\w+), \.var (\d+)\)',r)
        if m and int(m.group(2)) not in res_ghosts: out.append(f'({m.group(2)}, rg {S} .{m.group(1)})')
    for v in I['vregs']:
        m=re.match(r'\(\.(mm\d), \[\.var (\d+)',v)
        base=int(m.group(2))
        for i in range(4): out.append(f'({base+i}, lane {S} .{m.group(1)} {i})')
    for a in I['al']:
        m=re.match(r'\((.*), (\d+), (\d+)\)$',a)
        expr,idx,delta=m.group(1),int(m.group(2)),int(m.group(3))
        g=int(re.match(r'\((\d+),',I['rs'][idx]).group(1))
        gs=[int(x) for x in re.findall(r'\.var (\d+)',expr)]
        e=f'rg {S} .{RN[gs[0]]}' if len(gs)==1 else f'.bin .add .W64 (rg {S} .{RN[gs[0]]}) (rg {S} .{RN[gs[1]]})'
        if delta: e=f'.bin .sub .W64 ({e}) (.lit {delta})'
        out.append(f'({g}, {e})')
    return '['+', '.join(out)+']'
def pOf(A,T,res_ghosts=()):
    a=[x for x in info[A]['rs']]; b=info[T]['rs']; p=g4.NFIX
    while p<len(b) and p<len(a) and b[p]==a[p] and int(re.match(r'\((\d+),',b[p]).group(1)) in (90,91) and int(re.match(r'\((\d+),',b[p]).group(1)) not in res_ghosts: p+=1
    return p
def resOf(T):
    I=info[T]; res=[]
    for r in I['regs']:
        m=re.match(r'\(\.rax, \.var (\d+)\)',r)
        if m: res.append(('rax',int(m.group(1))))
        m=re.match(r'\(\.rax, \.ptr (\d+) 0\)',r)
        if m:
            g=int(re.match(r'\((\d+),',I['rs'][int(m.group(1))]).group(1)); res.append(('rax',g))
    return res
def leafEdges(src,w,leaves,label):
    conj=[]; notes=[]
    for stop,Sn in leaves:
        S=f'{w}.{Sn}'
        if stop.startswith('call'):
            T=int(stop[4:])
            if T in DEAD: notes.append(f'a panic or failed allocation (back at {T})'); continue
            res=resOf(T); rg_=[g for _,g in res]
            resL='['+', '.join(f'(.{r}, {g})' for r,g in res)+']'
            conj.append(f'callOk2 {sigma(T,S,rg_)} {resL} [] c{src} c{T} {pOf(src,T,rg_)} {S} c{src}.dirty {CL.get(T,"[]")} [] = true')
        elif stop.startswith('at'):
            T=int(stop[2:])
            conj.append(f'edgeOk2 {sigma(T,S)} c{src} c{T} {pOf(src,T)} {S} c{src}.dirty = true')
        elif stop.startswith('stuck'):
            notes.append(f'the slot lookup at {stop[5:]} (`split`)')
    conj=list(dict.fromkeys(conj))
    if not conj: return ''
    doc=f'/-- **{label}\'s leaves**' + (f'; not here: {", ".join(sorted(set(notes)))}' if notes else '') + '. -/'
    return f'{doc}\ntheorem {w}_ok :\n    ' + ' ∧\n    '.join(conj) + ' := by\n  decide +kernel\n'
if __name__=='__main__':
    M=parse('/tmp/pg25/gen/g4map.txt'); MS=parse('/tmp/pg25/gen/g4mapS.txt')
    for part in 'ABC':
        out=[]
        for c in g4.CUTS:
            if not g4walks.PARTS[part](c) or c==4853: continue
            e=leafEdges(c,f'w{c}',M[f'c{c}'],f'`c{c}`')
            if e: out.append(e)
        if part=='B':
            for n,lv in MS.items():
                a=int(n[1:5]); src={4411:4401,4475:4465,4544:4534}[a]
                e=leafEdges(src,n,lv,f'`c{src}` with the slot {n[-1]}')
                if e: out.append(e)
        hdr='''
/-! ## The edge checks -/

'''
        open(f'/tmp/pg25/gen/g4edges_{part}.lean','w').write(hdr+'\n'.join(out))
