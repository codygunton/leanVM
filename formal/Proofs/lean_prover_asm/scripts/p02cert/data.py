#!/usr/bin/env python3
"""data.py ELF PIN.s REPO: the layout of the linked prover as text lines, from the file and the pinned assembly.

The file has no local names, so the assembly gives the labels and the file gives each address:
1. operands: each function's instructions in the file, one for each of the assembly (a relaxed thread-local pair is one). The target of a
   `label+c(%rip)` operand, less c, is the label's address;
2. relocated words: the addend of the relative relocation at a `.quad label+c`; and `.long label-table`;
3. two references to a label must agree, and the bytes in the assembly must be those of the file.
The order of the functions is that of `proverFunctions ++ proverFunctionsMore` (REPO). Nothing here has trust: the kernel tests the literals.

Lines: `F name address sizes`, `T label address bytes` (tables, cut where the next starts), `S address length label+offset…` (other objects),
`G symbol slot`, `I label` (a `tls_index`, which the linker removed), `X label address` (other names), `U label` (a local name that no code has)."""
import re,struct,subprocess,collections,bisect

def lines(elfp,pin,repo):
    elf=open(elfp,'rb').read()
    def die(m): raise SystemExit('data.py: '+m)
    def run(*a): return subprocess.run(a,capture_output=True,text=True,check=True,env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}).stdout.splitlines()
    # the functions of main's lists: the name, and the label where the ingested code stops
    B=repo+'/formal/Bridge/'; order=[]
    for m in ('Functions','FunctionsMore'):
        for d,n in re.findall(r'\(ProverX64V3Clmul\.(\w+)\.(\w+)\.entryLabel',open(f'{B}ProverAsm/StatementX64/{m}.lean').read()):
            g=re.search(r'^ingest_x64_prover(_cut)? "\w+"\s+"([^"]+)"(?:\s+"([^"]+)")?(?:\s+"([^"]+)")?',open(f'{B}ProverX64V3Clmul/Code/{d}/{n}.lean').read(),re.M)
            order.append((g[2],g[4] if g[1] else None))
    # the file
    seg=[]
    for i in range(struct.unpack_from('<H',elf,56)[0]):
        t,f,off,v,_,fs,ms,_=struct.unpack_from('<IIQQQQQQ',elf,struct.unpack_from('<Q',elf,32)[0]+56*i)
        if t==1: seg.append((v,fs,ms,off,f))
    def at(a,n):
        for v,fs,ms,off,f in seg:
            if v<=a and a+n<=v+fs: return elf[off+a-v:off+a-v+n]
            if v+fs<=a and a+n<=v+ms: return bytes(n)
    PAD=re.compile(r'(data16 |cs )*(nop\w?|xchg +%ax,%ax)( |$)'); tgt={}; ins=[]; ln={}; last=0; pair=set()
    for l in run('objdump','-d','--no-show-raw-insn',elfp):
        m=re.match(r'\s*([0-9a-f]+):\t(.+)',l)
        if not m: continue
        a=int(m[1],16)
        t=re.search(r'\s+# ([0-9a-f]+)(?: <|$)',m[2])
        if t: tgt[a]=int(t[1],16)
        if not PAD.match(m[2]): ins.append(a)
        if last: ln[last]=a-last
        last=a
        if re.match(r'(data16 )+mov +%fs:0x0,%rax',m[2]): pair.add(a)
    rel={}; slot={}; sym={}; fun={}; syms={}; tls={}
    for l in run('readelf','-rW',elfp):
        p=l.split()
        if len(p)>=4 and p[2]=='R_X86_64_RELATIVE': rel[int(p[0],16)]=int(p[3],16)
        if len(p)>=5 and p[2] in('R_X86_64_GLOB_DAT','R_X86_64_JUMP_SLOT'): slot.setdefault(p[4].split('@')[0],[]).append(int(p[0],16))
    for l in run('readelf','-sW',elfp):
        p=l.split()
        if len(p)<8 or not re.fullmatch('[0-9a-f]{16}',p[1]) or not p[6].isdigit(): continue
        v=int(p[1],16)
        if p[3]=='TLS': tls.setdefault(p[7],[]).append(v); continue
        if p[3]=='FUNC': fun.setdefault(p[7].split('@')[0],set()).add((v,int(p[2],0)))
        sym.setdefault(p[7].split('@')[0],set()).add(v); syms.setdefault(p[7],[]).append((v,p[3]))
    # the assembly: the instructions of each function, and the bytes and words of each data label
    ESC={'n':10,'t':9,'r':13,'f':12,'b':8,'\\':92,'"':34}
    def unesc(s): return bytes(ord(m[2]) if m[2] else int(m[1],8) if m[1][0] in '01234567' else ESC[m[1]] for m in re.finditer(r'\\([0-7]{1,3}|.)|(.)',s,re.S))
    W={'byte':1,'short':2,'value':2,'long':4,'quad':8}; F={}; D={}; stop={}; fn=None; ob=[]; src=open(pin).read().split('\n')
    cut=dict(order)
    isfn={m[1].strip('"') for l in src if (m:=re.match(r'\t\.type\t([^,]+),@function',l))}
    def put(b,wild=None):
        for o in ob:
            if wild: D[o][1].append((len(D[o][0]),)+wild)
            D[o][0].extend(b)
    for l in src:
        m=re.match(r'("?)([^\s:#"]+)\1:',l)
        if m:
            n=m[2]
            if n in isfn: fn=n; F[n]=[]; ob=[]
            elif re.match(r'\.L(func_end|cfi|tmp|BB)',n):
                if fn and cut.get(fn)==n: stop[fn]=len(F[fn])
                if n.startswith('.Lfunc_end'): fn=None
            elif fn is None or re.match(r'\.L(CPI|JTI|anon|switch)',n): D[n]=[bytearray(),[]]; ob=[o for o in ob if not D[o][0]]+[n]
            continue
        if re.match(r'\t\.(section|text|data|bss)',l): ob=[]; continue
        m=re.match(r'\t\.(\w+)\s*(.*?)\s*$',l)
        if m:
            d,r=m[1],m[2]
            if ob:
                if d in('ascii','asciz'): put(unesc(re.match(r'"(.*)"$',r)[1])+(b'\0' if d=='asciz' else b''))
                elif d=='zero': a=[int(x,0) for x in r.split(',')]; put(bytes([a[1] if len(a)>1 else 0])*a[0])
                elif d in W:
                    for x in ([r] if '"' in r else r.split(',')):
                        x=x.split('#')[0].strip()
                        try: put((int(x,0)%2**(8*W[d])).to_bytes(W[d],'little'))
                        except ValueError: put(bytes(W[d]),(W[d],x))
            continue
        s=l.strip()
        if fn is not None and l.startswith('\t') and s and not s.startswith('#'):
            if F[fn] and F[fn][-1] in('lock','rep','repne'): F[fn][-1]+=' '+s   # a prefix on its own line
            else: F[fn].append(s)
    # 1. the operands
    got=collections.defaultdict(set); relaxed=set(); RIP=re.compile(r'([^\s,*(]+)\(%rip\)')
    def expr(x):
        m=re.fullmatch(r'("?)([^"+\s@]+(?:-[^\d"][^"+\s@]*)?)\1(@\w+)?([+-]\d+)?',x)
        return (m[2],m[3] or '',int(m[4] or 0)) if m else die('operand '+x)
    span=lambda n: next(iter(fun[n])); inside=lambda n: ins[bisect.bisect_left(ins,span(n)[0]):bisect.bisect_left(ins,sum(span(n)))]
    for n,body in F.items():
        if len(fun.get(n,()))!=1: die(f'function {n}: {len(fun.get(n,()))} symbols in the file')
        b=[]
        for t in body:
            if b and '@TLSLD(' in b[-1] and '__tls_get_addr' in t: b[-1]+='; '+t
            else: b.append(t)
        js=inside(n)
        if len(b)!=len(js): die(f'function {n}: {len(b)} instructions in the assembly, {len(js)} in the file')
        for t,a in zip(b,js):
            m=RIP.search(t)
            if m:
                e=expr(m[1])
                if e[1] in('@TLSLD','@TLSGD'): relaxed.add(e[0])
                elif a not in tgt: die(f'{n}: operand {m[1]} has no target')
                else: got[e[0]+e[1]].add(tgt[a]-e[2])
    # 2. the relocated words, until nothing is new
    known={}; seen=set()
    def settle():
        for l,c in got.items():
            if len(c)>1: die(f'label {l} at {sorted(c)}')
            known[l]=next(iter(c))
        for n,v in sym.items():
            if n in D and len(v)==1: known.setdefault(n,next(iter(v)))
    settle()
    while new:=[(l,o,w,x) for l,(b,ws) in D.items() if l in known for (o,w,x) in ws if (l,o) not in seen]:
        for l,o,w,x in new:
            seen.add((l,o))
            if w==4:
                m=re.fullmatch(r'"?([^"]+?)"?-"?([^"]+?)"?',x)
                if m and m[2] in known and not m[1].startswith('.LBB'): got[m[1]].add(known[m[2]]+struct.unpack('<i',at(known[l]+o,4))[0])
            elif w==8 and known[l]+o in rel: e=expr(x); got[e[0]].add(rel[known[l]+o]-e[2])
        settle()
    # 3. the bytes
    for l,(b,ws) in D.items():
        if l not in known: continue   # no code and no word that has an address names it
        f=at(known[l],len(b)); w={i for o,n,_ in ws for i in range(o,o+n)}
        if f is None or any(i not in w and b[i]!=f[i] for i in range(len(b))): die('other bytes: '+l)
    out=[]
    # a size for each instruction (two for a pair), and one for each padding
    for n,c in order:
        a0,sz=span(n); js=inside(n); z=[]; q=0
        for i,a in enumerate(js):
            if c and i==stop[n]: break
            end=js[i+1] if i+1<len(js) else a0+sz; k=ln[a]
            z+=[7,k-7] if a in pair else [k]
            if a+k<end: z.append(end-a-k)
        if max(z)>15: die('a size over 15 in '+n)
        out.append(f"F {n} {a0} {''.join('%x'%x for x in z)}")
    # a table: fixed bytes, in a segment that is only read
    def plain(l): b,ws=D[l]; return not ws and any(v<=known[l] and known[l]+len(b)<=v+fs and f==4 for v,fs,_,_,f in seg)
    def clusters(ls):
        cl=[]
        for a,e,l in sorted((known[l],known[l]+len(D[l][0]),l) for l in ls):
            if cl and a<cl[-1][1]: cl[-1][1]=max(cl[-1][1],e); cl[-1][2].append((a,l))
            else: cl.append([a,e,[(a,l)]])
        return cl
    objs=[l for l in D if D[l][0] and l in known]; tc=clusters(filter(plain,objs)); rc=clusters(l for l in objs if not plain(l))
    q=sorted(tc+rc,key=lambda c:c[0])
    if any(x[1]>y[0] for x,y in zip(q,q[1:])): die('tables and other objects share bytes')
    have={n for n,_ in order}
    for a,e,ls in tc:
        by=at(a,e-a)
        for i,(x,l) in enumerate(ls): y=ls[i+1][0] if i+1<len(ls) else e; out.append(f"T {l} {x} {by[x-a:y-a].hex()}"); have.add(l)
    for a,e,ls in rc: out.append(f"S {a} {e-a} "+' '.join(f'{l}+{x-a}' for x,l in ls))
    gots=[(l,known[l+'@GOTPCREL']) for l in sorted(l[:-9] for l in known if l.endswith('@GOTPCREL')) if known[l+'@GOTPCREL'] in slot.get(l,())]+[('__tls_get_addr',slot['__tls_get_addr'][0])]
    out+=[f'G {l} {a}' for l,a in gots]+[f'I {l}@TLSLD' for l in sorted(relaxed)]
    # the other names
    ext=[]
    def add(l,v):
        if l not in have: have.add(l); ext.append(f'X {l} {v}')
    for a,e,ls in rc:
        for x,l in ls: add(l,x)
    for l,a in gots: add(l+'@GOTPCREL',a)
    for n,v in sorted(syms.items()):
        if len(v)==1 and v[0][1]=='FUNC': add(n,v[0][0])
    ph=[l.split() for l in run('readelf','-lW',elfp) if l.split()[:1]==['TLS']][0]; m,al=int(ph[5],16),int(ph[-1],16); top=(m+al-1)//al*al
    for n,v in sorted(tls.items()): add(n+'@DTPOFF',(v[0]-top)%2**64)
    for l in run('objdump','-d','--no-show-raw-insn','--section=.plt','--section=.plt.got',elfp):
        m=re.match(r'\s*([0-9a-f]+):\tjmp\s+\*.*# ([0-9a-f]+)',l)
        if m:
            for k,v in sorted(slot.items()):
                if int(m[2],16) in v: add(k+'@PLT',int(m[1],16))
    add('_Unwind_Resume@GOTPCREL',slot['_Unwind_Resume'][0]); add('__dso_handle',syms['__dso_handle'][0][0])
    used={e[0] for n,_ in order for t in F[n] if (m:=RIP.search(t)) for e in [expr(m[1])]}
    un=sorted(l for _,_,ls in rc for _,l in ls if l.startswith('.L') and l not in used)
    facts=dict(tls=top,image=max(v+ms for v,_,ms,_,_ in seg),span={n:span(n) for n in ('wave0_call_entry','leanvm_prover_prove','leanvm_prover_execute') if n in fun})
    return out+ext,un,facts
