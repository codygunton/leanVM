"""The layout of the linked prover as numbers: sections, labels, trees and rows, from data.py's lines, the assembly's labels and the statement's lists."""
import re, sys, bisect
sys.setrecursionlimit(10**6)

def key(s):
    k=0
    for b in reversed(s.encode()): k=b+1+257*k
    return k

def tree(es):
    """The balanced search tree of the pairs (key, value), each with its place in the list; None is the empty tree."""
    a=sorted((k,i,v) for i,(k,v) in enumerate(es))
    if any(x[0]==y[0] for x,y in zip(a,a[1:])): raise SystemExit('two entries with one key')
    def go(lo,hi):
        if lo>=hi: return None
        m=(lo+hi)//2; k,i,v=a[m]; return (k,i,v,go(lo,m),go(m+1,hi))
    return go(0,len(a))

def lists(text):
    L={}
    for l in text.splitlines(True):
        m=re.match(r'@(\w+\.\w+) (.*)\n',l)
        if m: L.setdefault(m[1],[]).append(m[2].split(' '))
    return L

def functions(repo):
    """main's lists of functions, in order: the namespace, the symbol, the label where the ingested code stops, the short name."""
    B=repo+'/formal/Bridge/'; o=[]
    for m in ('Functions','FunctionsMore'):
        for d,n in re.findall(r'\(ProverX64V3Clmul\.(\w+)\.(\w+)\.entryLabel',open(f'{B}ProverAsm/StatementX64/{m}.lean').read()):
            g=re.search(r'^ingest_x64_prover(_cut)? "\w+"\s+"([^"]+)"(?:\s+"([^"]+)")?(?:\s+"([^"]+)")?',open(f'{B}ProverX64V3Clmul/Code/{d}/{n}.lean').read(),re.M)
            o.append((f'ProverX64V3Clmul.{d}.{n}',g[2],g[4] if g[1] else None,g[3] if g[1] else g[4]))
    return o

def code_labels(asm,stops):
    """For each function: its items in order, a label's name or None for a directive with a size (an instruction or an alignment)."""
    src=open(asm).read().split('\n'); F={}; fn=None
    isfn={m[1].strip('"') for l in src if (m:=re.match(r'\t\.type\t([^,]+),@function',l))}
    pre=False; tls=False
    for l in src:
        m=re.match(r'("?)([^\s:#"]+)\1:',l)
        if m:
            n=m[2]
            if n in isfn: fn=n; F[n]=[('L',n)]
            elif n.startswith('.Lfunc_end'): fn=None
            elif fn:
                F[fn].append(('L',n))
                if stops.get(fn)==n: fn=None
            continue
        if fn is None: continue
        m=re.match(r'\t\.p2align\t(\d+)',l)
        if m: F[fn].append(('A',2**int(m[1]))); continue
        s=l.strip()
        if l.startswith('\t') and s and s[0] not in '#.':
            if pre: pre=False; F[fn][-1]=('I',F[fn][-1][1]+' '+s); continue
            if s in('lock','rep','repne'): pre=True
            if tls and '__tls_get_addr' in s: tls=False; F[fn].append(('J',s)); continue
            tls='@TLSLD(' in s
            F[fn].append(('I',s))
    return F

class Section:
    """kind F (function), T (table) or P (further section). labels: (name, address). count: the number of directives, the labels too."""
    def __init__(s,kind,va,size,labels,count,**k):
        s.kind=kind; s.va=va; s.size=size; s.labels=[(key(l),a) for l,a in labels]; s.names=[l for l,_ in labels]; s.count=count; s.head=True; s.__dict__.update(k)

def sections(lines,unused,L,repo,asm):
    """The certificate's sections in the order of the statement: the functions, the tables, the further sections."""
    order=functions(repo); items=code_labels(asm,{n:c for _,n,c,_ in order}); fs=[]
    for (ns,n,_,short),(_,n2,a,z) in zip(order,[l.split(' ') for l in lines if l[0]=='F'],strict=True):
        if n!=n2: raise SystemExit(f'functions {n} and {n2}')
        a=at=int(a); i=0; labels=[]; count=0; dirs=[]
        for k,x in items[n]:
            if k=='L':
                # the ingestion's names: `.LBB<n>_<b>` is `.L<Fn>_<b>`; the marks of the debug lines go
                if x.startswith(('.Ltmp','.Lfunc_begin')): continue
                labels.append((re.sub(r'^\.LBB\d+_',f'.L{short}_',x),at)); count+=1; dirs.append(('L',None,0,at))
            elif k=='A' and at%x==0: pass   # an alignment without padding is no directive of the code
            else:
                n_=int(z[i],16); dirs.append((k,x,n_,at)); at+=n_; i+=1; count+=1
        if i!=len(z): raise SystemExit(f'{n}: {i} directives with a size, {len(z)} sizes')
        fs.append(Section('F',a,at-a,labels,count,ns=ns,sizes=z,dirs=dirs,short=short))
    ts=[Section('T',int(a),len(h)//2,[(l,int(a))],2,hex=h) for _,l,a,h in (x.split(' ') for x in lines if x[0]=='T')]
    col=lambda k,*c: [e[i] for e in L.get(k,[]) for i in c]
    listed=set()
    for p in 'PET':
        for k in ('tab','par','rea','ali','weak','tls','sta','gt0','gw0','gt1','gw1'): listed.update(col(f'{p}.{k}',0))
        listed.update(col(f'{p}.slo',0,2)); listed.update(x for e in L.get(f'{p}.jum',[]) for x in e)
    drop={u for u in unused if u not in listed}
    def data(a,n,ls):
        d=[]; at=0; lb=[]
        for o,l in ls:
            if at<o: d.append(('n',o-at)); at=o
            d.append(('l',l)); lb.append((l,a+at))
        if at<n: d.append(('n',n-at))
        return Section('P',a,n,lb,len(d),dirs=d,begins=bool(d) and d[0][0]=='l')
    P=[data(0,16,[(0,l.split(' ')[1]) for l in lines if l[0]=='I'])]
    for l in lines:
        e=l.split(' ')
        if e[0]=='S':
            q=[x.rsplit('+',1) for x in e[3:]]; P.append(data(int(e[1]),int(e[2]),[(int(o),n) for n,o in q if n not in drop]))
        if e[0]=='G': P.append(Section('P',int(e[2]),8,[(e[1]+'@GOTPCREL',int(e[2]))],2,dirs=[('l',e[1]+'@GOTPCREL'),('w',e[1])],begins=True))
    have={n for s in P for n in s.names}
    for l in lines:
        e=l.split(' ')
        if e[0]!='X' or e[1] in have or e[1] in drop: continue
        if e[1]=='__tls_get_addr@PLT': P.append(Section('P',int(e[2]),6,[(e[1],int(e[2]))],2,dirs=None,begins=True))
        else: P.append(Section('P',int(e[2]),0,[(e[1],int(e[2]))],1,dirs=[('l',e[1])],begins=True))
    return fs,ts,P

SHIFT=1048576
class Layout:
    def __init__(s,fs,ts,P,L):
        s.fs,s.ts,s.P=fs,ts,P; s.all=fs+ts+P; s.data=ts+P
        s.S=tree([(x.va*SHIFT+i,x.va+x.size) for i,x in enumerate(s.all)])
        s.tab=[e for x in s.all for e in x.labels]; s.A=tree(s.tab)
        s.rows=[(x.va,x.size,x.labels[0][0] if x.labels and x.__dict__.get('begins',True) else None,x.labels) for x in s.data]
        dedup=lambda l:list(dict.fromkeys(l))
        tls=[key(e[0]) for e in L['P.tls']]; oth=dedup([key(e[0]) for e in L['P.other']]); u=dedup(tls)
        s.T=tree([e for r in s.rows for e in r[3]]); s.H=tree([(r[2],r[1]) for r in s.rows if r[2] is not None])
        s.O=tree([(k,0) for k in oth]); s.U=tree([(k,0) for k in u]); o=set(oth)
        s.F=tree([(r[0],r[0]+r[1]) for r in s.rows if r[2] not in o and r[1]>0])
