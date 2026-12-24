import sys,re,json
sys.path.insert(0,'/tmp/pg25')
from cfg import D,lab,reach
from live import dataflow, succ, regs_in, split_ops, R64, reg as regname

S=reach([3748],{4853})
LIN=dataflow(S)
DEAD=('panic','handle_error','expect_failed','slice_index_fail','assert_failed','handle_alloc')
REGS=['rax','rbx','rcx','rdx','rsi','rdi','rbp','r8','r9','r10','r11','r12','r13','r14','r15']
G={r:60+i for i,r in enumerate(REGS)}
CALLER=['rax','rcx','rdx','rsi','rdi','r8','r9','r10','r11']
# ---- forward kinds
WORDS={232:('ptr',9,0)}  # frame slot (region offset) -> sym kind
def kinds_fwd():
    K={d:None for d in S}
    start={r:None for r in REGS}
    K[3748]=start
    work=[3748]
    def tr(d,k):
        k=dict(k); t=D[d]
        if not t or t.endswith(':') or t.startswith('.'): return k
        parts=t.split(None,1); m=parts[0]; ops=split_ops(parts[1]) if len(parts)>1 else []
        if m=='callq':
            for r in CALLER: k[r]=None
            return k
        if not ops: return k
        dst=ops[-1]; dr=regname(dst) if dst.startswith('%') else None
        if dr is None or dr.startswith('mm'): return k
        src=ops[0]
        v=None
        if m=='leaq':
            mm=re.match(r'(-?\d+)\(%rsp\)$',src)
            if mm: v=('ptr',0,int(mm.group(1))+8)
            mm=re.match(r'([.\w$]+)\(%rip\)$',src)
            if mm: v=('lab',mm.group(1))
        elif m=='movq':
            mm=re.match(r'(\w+)@GOTPCREL\(%rip\)$',src)
            if mm: v=('lab',mm.group(1))
            mm=re.match(r'(\d+)\(%rsp\)$',src)
            if mm and int(mm.group(1))+8 in WORDS: v=WORDS[int(mm.group(1))+8]
            if src.startswith('%') and regname(src) in k: v=k[regname(src)]
            mm=re.match(r'\$(-?\d+)$',src)
            if mm: v=('lit',int(mm.group(1)))
        elif m=='movl':
            mm=re.match(r'\$(\d+)$',src)
            if mm: v=('lit',int(mm.group(1)))
        elif m=='xorl' and len(ops)==2 and ops[0]==ops[1]: v=('lit',0)
        k[dr]=v
        return k
    while work:
        d=work.pop()
        kout=tr(d,K[d])
        for s in succ(d):
            if s not in K: continue
            if K[s] is None: K[s]=dict(kout); work.append(s)
            else:
                new={r:(K[s][r] if K[s][r]==kout[r] else None) for r in REGS}
                if new!=K[s]: K[s]=new; work.append(s)
    return K
K=kinds_fwd()
def symOf(v):
    if v[0]=='ptr': return f'.ptr {v[1]} {v[2]}'
    if v[0]=='lab':
        l=v[1]; return f'.label "{l}"'
    if v[0]=='lit': return f'.lit {v[1] % 2**64}'

# ---- cuts
FIXED_RS=['(17, frameSize + 8)','(18, 8)','(19, 8)','(20, 8)','(21, 8)','(22, 32)','(23, 32)','(24, 32)','(25, 48)','(26, 216)','(27, 144)']
NFIX=11
ENTR='(27, 144)'   # layout entries, from 4566
# windows: (regs, size, delta, rw)
W={
 3801:[(('rax',),104,0,False)],
 3867:[(('rdi','r8'),256,192,True)], 3898:[(('rdx',),64,0,True)], 3914:[(('rdx',),16,0,True)],
 3976:[(('r8','r9'),256,192,True)], 4007:[(('rsi',),64,0,True)], 4024:[(('rax',),16,0,True)],
 4049:[(('rbp',),24,16,False)], 4064:[(('rbp',),24,16,False)],
 4146:[(('r8',),256,192,True)], 4175:[(('rdi',),64,0,True)], 4191:[(('rax',),16,0,True)],
 4211:[(('rbx',),24,8,False)],
 4389:[(('rcx',),24,16,True)], 4391:[(('rcx',),24,16,True)], 4401:[(('r14',),16,0,False)],
 4454:[(('rdx',),24,16,True)], 4456:[(('rdx',),24,16,True)], 4465:[(('r14',),16,0,False)],
 4523:[(('rdx',),24,16,True)], 4525:[(('rdx',),24,16,True)], 4534:[(('r14',),16,0,False)],
 4614:[(('r10',),16,8,True)], 4617:[(('r10',),16,8,True)], 4625:[(('r14',),24,16,False)], 4628:[(('r14',),24,16,False)],
 4712:[(('r8',),96,0,False),(('rdi',),64,0,True)], 4795:[(('r8',),96,0,False),(('rdi',),64,0,True)],
 4737:[(('rsi',),24,0,False),(('r8',),16,8,True)], 4820:[(('rsi',),24,0,False),(('r8',),16,8,True)],
}
# call-result regions: cut -> (reg, ghost, size); and extra kept regions
RES={3756:[('rax',90,48)], 3769:[('rax',91,48)], 4570:[('rax',90,96)]}
KEEPR={3769:[('r13',90,48)]}
CUTS=sorted({3748,3756,3769,3784,3801,3827,3839,3844,3867,3898,3914,3936,3948,3976,4007,4024,4049,4055,4058,4064,
  4084,4093,4100,4106,4110,4121,4146,4175,4191,4207,4211,4217,4230,4234,4271,4291,4299,4309,4317,4325,4333,4341,4346,
  4352,4371,4389,4391,4401,4439,4454,4456,4465,4503,4523,4525,4534,4566,4570,4599,4614,4617,4625,4628,4712,4737,
  4795,4820,4853,7383,7395,7406,3924,4221,4223,4281,4419,4485,4549})
ENTRY_FROM=4566
def stopkind(t):
    return any(x in t for x in DEAD)
def walkinfo(c):
    # explore from c to cuts; collect live call returns
    seen=set(); st=[c]; rets=set(); stuck=[]
    while st:
        d=st.pop()
        if d in seen: continue
        seen.add(d)
        if d!=c and d in CUTS: continue
        t=D[d]
        if t.startswith('callq'):
            if not stopkind(t): rets.add(d+1)
            continue
        if t.startswith('jmp') and t.split()[1] not in lab: continue
        for s in succ(d): st.append(s)
    return rets
def regsAt(c):
    live=LIN.get(c,set())
    if c==4853: live={'rdi','rsi','rdx','rcx','r8','r9'}
    k=K.get(c) or {}
    out=[]; vl=[]
    res={r:(g,sz) for r,g,sz in RES.get(c,[])}
    keep={r:(g,sz) for r,g,sz in KEEPR.get(c,[])}
    rs=list(FIXED_RS)
    ws=[]; al=[]; born=[]; ro=[]; dirty=[]
    for r,(g,sz) in list(keep.items())+list(res.items()):
        idx=len(rs); rs.append(f'({g}, {sz})'); born.append(idx); dirty.append(f'({idx}, 0, {sz})')
    regmap={}
    for r,(g,sz) in list(keep.items())+list(res.items()):
        regmap[r]=f'.ptr {rs.index(f"({g}, {sz})")} 0'
    for wi,(rr,sz,delta,rw) in enumerate(W.get(c,[])):
        idx=len(rs); g=92+wi; rs.append(f'({g}, {sz})'); born.append(idx)
        if rw: dirty.append(f'({idx}, 0, {sz})')
        else: ro.append(idx)
        a=f'.var {G[rr[0]]}' if len(rr)==1 else f'.bin .add .W64 (.var {G[rr[0]]}) (.var {G[rr[1]]})'
        al.append(f'({a}, {idx}, {delta})')
    for r in REGS:
        if r in regmap: out.append(f'(.{r}, {regmap[r]})'); continue
        if r not in live or r not in (DEF.get(c) or set()): continue
        v=k.get(r)
        if v and not (v[0]=='ptr' and v[1]==9 and c<0): out.append(f'(.{r}, {symOf(v)})')
        else: out.append(f'(.{r}, .var {G[r]})')
    vr=[]
    RETS={d+1 for d in S if D[d].startswith('callq')}
    for i,m in enumerate(['mm0','mm1']):
        if m in live and c not in RETS: vr.append(f'(.{m}, [.var {100+4*i}, .var {101+4*i}, .var {102+4*i}, .var {103+4*i}])')
    return out,vr,rs,ws,al,born,ro,dirty
def cutDef(c):
    out,vr,rs,ws,al,born,ro,dirty=regsAt(c)
    rets=walkinfo(c) if c!=4853 else set()
    if len(rets)>1: print('MULTI',c,rets,file=sys.stderr)
    ret=min(rets) if rets else 0
    return f'''/-- Directive {c}. -/
def c{c} : Cut2 := mk {c} [{", ".join(out)}] (ret := {ret}) (rs := [{", ".join(rs[NFIX:])}])
  (born := [{", ".join(map(str,born))}]) (ro := [{", ".join(map(str,ro))}]) (dirty := [{", ".join(dirty)}])
  (aliases := [{", ".join(al)}]) (vregs := [{", ".join(vr)}])'''
if __name__=='__main__':
    for c in CUTS: cutDef(c)

def jtLit():
    out=[]
    for d in sorted(S):
        t=D[d]; op=t.split()[0] if t else ''
        if op.startswith('j') and len(t.split())>1 and t.split()[1] in lab: out.append((d,lab[t.split()[1]]))
    return '[' + ', '.join(f'({a}, {b})' for a,b in out) + ']'
def emitCuts():
    import textwrap
    head=open('/tmp/pg25/gen/g4head.lean').read()
    jl=textwrap.fill(jtLit(), 116, initial_indent='  ', subsequent_indent='    ')
    body='\n\n'.join(cutDef(c) for c in CUTS)
    cl=textwrap.fill('[' + ', '.join(map(str,CUTS)) + ']', 116, initial_indent='  ', subsequent_indent='    ')
    return head.replace('JTLIST', jl.strip()) + body + '\n\n/-- The cuts of G4\'s walks. -/\ndef cuts : List Nat :=\n  ' + cl.strip() + '\n\nend\n\nend ProverAsm.Prove.Exec.G4\n'

# ---- must-defined registers (forward): a cut pins only registers both live and defined on every path
RESCALLS=('malloc','__rust_alloc','bcmp')
def must_def():
    ALL=set(REGS)
    Dn={d:None for d in S}
    Dn[3748]={'rbp'}
    work=[3748]
    def tr(d,x):
        x=set(x); t=D[d]
        if not t or t.endswith(':') or t.startswith('.'): return x
        if t.startswith('callq'):
            x-=set(CALLER)
            if any(r in t for r in RESCALLS): x.add('rax')
            return x
        from live import rw
        r,w=rw(t)
        return x|{q for q in w if q in ALL}
    while work:
        d=work.pop()
        o=tr(d,Dn[d])
        for s2 in succ(d):
            if s2 not in Dn: continue
            if Dn[s2] is None: Dn[s2]=set(o); work.append(s2)
            else:
                n=Dn[s2]&o
                if n!=Dn[s2]: Dn[s2]=n; work.append(s2)
    return Dn
DEF=must_def()
