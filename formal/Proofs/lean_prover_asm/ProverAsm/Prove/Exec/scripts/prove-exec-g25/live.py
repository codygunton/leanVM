import re,sys
sys.path.insert(0,'/tmp/pg25')
from cfg import D,lab
R64={}
for n in ['ax','bx','cx','dx','si','di','bp','sp']:
    for v in ['r'+n,'e'+n,n]: R64[v]='r'+n
for n,l in [('ax','al'),('bx','bl'),('cx','cl'),('dx','dl'),('si','sil'),('di','dil'),('bp','bpl')]: R64[l]='r'+n
for i in range(8,16):
    for s in ['','d','w','b']: R64[f'r{i}{s}']=f'r{i}'
def reg(tok):
    tok=tok.strip().lstrip('%')
    if tok in R64: return R64[tok]
    m=re.match(r'[xyz]mm(\d+)$',tok)
    if m: return 'mm'+m.group(1)
    return None
def split_ops(s):
    out=[];depth=0;cur=''
    for ch in s:
        if ch=='(' : depth+=1
        if ch==')': depth-=1
        if ch==',' and depth==0: out.append(cur.strip()); cur=''
        else: cur+=ch
    if cur.strip(): out.append(cur.strip())
    return out
def regs_in(op):
    return [reg(t) for t in re.findall(r'%\w+',op) if reg(t)]
def isMem(op): return '(' in op or (not op.startswith('%') and not op.startswith('$'))
def rw(t):
    parts=t.split(None,1); m=parts[0]; ops=split_ops(parts[1]) if len(parts)>1 else []
    reads=set();writes=set()
    for o in ops:
        if isMem(o): reads|=set(regs_in(o))
    if not ops: return reads,writes
    dst=ops[-1]; srcs=ops[:-1]
    for o in srcs:
        if not isMem(o): reads|=set(regs_in(o))
    if m.startswith('cmp') or m.startswith('test') or m.startswith('j') or m.startswith('call') or m.startswith('push'):
        if not isMem(dst): reads|=set(regs_in(dst))
        return reads,writes
    if not isMem(dst):
        d=regs_in(dst)
        if d:
            full = m.startswith('mov') or m.startswith('lea') or m.startswith('vmov') or m.startswith('vpbroadcast') or m.startswith('set') or m in('popcntq','tzcntq','bsrq','shlxq','shrxq','bzhiq','pdepq','vextracti128','vpermq','vpermd','vpshufd','imulq') and len(ops)>=2
            if m.startswith('v') and len(ops)>=3: full=True
            if m.startswith('xor') and len(srcs)==1 and srcs[0]==dst: reads-=set(d); full=True
            if (m.startswith('vpxor') or m.startswith('vxorps')) and len(set(ops))==1: reads-=set(d); full=True
            if re.search(r'%(al|bl|cl|dl|sil|dil|bpl|r\d+b)\b',dst) and m.startswith('mov') and not m.startswith('movz') and not m.startswith('movs'): full=False
            if m.startswith('cmov'): full=False
            if m=='imulq' and len(ops)==2: full=False
            if not full: reads|=set(d)
            writes|=set(d)
    return reads,writes
CALLER=['rax','rcx','rdx','rsi','rdi','r8','r9','r10','r11']+['mm%d'%i for i in range(16)]
def succ(d):
    t=D[d]; op=t.split()[0] if t else ''
    if op=='jmp':
        tg=t.split()[1]; return [lab[tg]] if tg in lab else []
    if op.startswith('j'):
        tg=t.split()[1]; return [d+1]+([lab[tg]] if tg in lab else [])
    if op in('retq','ud2'): return []
    return [d+1]
def livein(start,cuts,stopcalls=True):
    # DFS paths; live = read before written along some path up to cut/call
    live=set(); seen=set(); calls=[]
    stack=[(start,frozenset())]
    while stack:
        d,wr=stack.pop()
        if (d,wr) in seen: continue
        seen.add((d,wr))
        if d!=start and d in cuts: continue
        t=D[d]
        if not t or t.endswith(':') or t.startswith('.'):
            for s in succ(d): stack.append((s,wr)); 
            continue
        if t.startswith('call'):
            calls.append((d,t.split()[1][:60]))
            tgt=t.split()[1]
            if tgt.startswith('*'): live|=set(r for r in regs_in(tgt) if r not in wr)
            continue
        r,w=rw(t)
        live|=set(x for x in r if x not in wr and x!='rsp')
        for s in succ(d): stack.append((s,wr|frozenset(w)))
    return live,calls
if __name__=='__main__':
    cuts=set(int(x) for x in sys.argv[2].split(','))
    for a in sys.argv[1].split(','):
        l,c=livein(int(a),cuts)
        print(a, sorted(l), sorted(set(c)))

def dataflow(nodes):
    # nodes: set of directives considered; returns live-in per directive
    nodes=sorted(nodes)
    LIN={d:set() for d in nodes}
    changed=True
    while changed:
        changed=False
        for d in reversed(nodes):
            t=D[d]
            out=set()
            for s in succ(d):
                if s in LIN: out|=LIN[s]
            if not t or t.endswith(':') or t.startswith('.'):
                lin=out
            elif t.startswith('call'):
                tgt=t.split()[1]
                lin=set(x for x in out if x not in CALLER)
                if tgt.startswith('*'): lin|=set(regs_in(tgt))
                if 'panic' in t or 'handle_error' in t or 'expect_failed' in t or 'slice_index_fail' in t or 'assert_failed' in t or 'handle_alloc' in t: lin=set()
            else:
                r,w=rw(t)
                lin=(out-w)|set(x for x in r if x!='rsp')
            if lin!=LIN[d]: LIN[d]=lin; changed=True
    return LIN
