# Generates G5/Cuts.lean (cuts and walks; edges appended from a leaf table)
import json,sys
SP=[(6,15),(21,15),(36,8),(44,15),(59,14),(73,137)]
G={'rax':60,'rbx':61,'rcx':62,'rdx':63,'rsi':64,'rdi':65,'r8':66,'r9':67,'r10':68,'r11':69,'r12':70,'r13':71,'r14':72}
def regs(spec):
    out=[]
    for r,v in spec:
        if v=='g': v=f'.var {G[r]}'
        out.append(f'(.{r}, {v})')
    return '['+', '.join(out)+']'
# per-iteration cut table: name, directive, reg spec (function of k), kind
def it(k):
    st,n=SP[k]
    P1352='.ptr 0 1352'; P856='.ptr 0 856'; FREE='.label "free"'
    R15=('r15',f'.lit {k}'); RBP=('rbp',f'.lit {st}')
    m3=True
    return [
     ('H',4935,[R15,('rbx','.ptr 4 0'),('rdi','.ptr 5 0'),('r13',P1352),('r12',P856)],'head',4959),
     ('A1',4959,[R15,('rbx',f'.lit {n}'),RBP,('r14',f'.var {40+k}'),('r13',P1352),('r12',P856)],'res',4983),
     ('A2',4983,[R15,RBP,('r13',P1352),('r12',P856)],'res',5077),
     ('V1',5035,[R15,RBP]+[(r,'g') for r in ['rax','rbx','rcx','rdx','rsi','rdi','r8','r9','r10','r12','r13','r14']],'vloop',0),
     ('S1',5057,[R15,RBP]+[(r,'g') for r in ['rax','rbx','rcx','rdx','rsi','r12','r13','r14']],'sloop',0),
     ('J1',5069,[R15,RBP]+[(r,'g') for r in ['rbx','r12','r13','r14']],'m3',5077),
     ('F1',5077,[R15,RBP,('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'',0),
     ('K1',5078,[R15,RBP,('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'m3',5258),
     ('R1',5258,[R15,RBP]+[(r,'g') for r in ['r12']],'',0),
     ('C1',5090,[R15,RBP,('r13',P1352),('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'',5099),
     ('M1',5099,[R15,RBP,('r13',P1352),('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'',5107),
     ('F2',5107,[R15,RBP,('r13',P1352)]+[(r,'g') for r in ['rbx']],'',5125),
     ('A3',5125,[R15,RBP,('r13',P1352),('r12',P856)]+[(r,'g') for r in ['rbx']],'res',5219),
     ('V2',5176,[R15,RBP]+[(r,'g') for r in ['rax','rbx','rcx','rdx','rsi','rdi','r8','r9','r10','r11','r12','r13','r14']],'vloop',0),
     ('S2',5198,[R15,RBP]+[(r,'g') for r in ['rax','rbx','rcx','rdx','rsi','r11','r12','r13','r14']],'sloop',0),
     ('J2',5210,[R15,RBP]+[(r,'g') for r in ['rbx','r11','r12','r13','r14']],'m3',5219),
     ('F3',5219,[R15,RBP,('r14',FREE)]+[(r,'g') for r in ['rbx','r12','r13']],'',0),
     ('K2',5221,[R15,RBP,('r14',FREE)]+[(r,'g') for r in ['rbx','r11','r12']],'m3',5270),
     ('R2',5270,[R15,RBP]+[(r,'g') for r in ['r12']],'',0),
     ('C2',5232,[R15,RBP,('r13',P1352),('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'',5241),
     ('M2',5241,[R15,RBP,('r13',P1352),('r14',FREE)]+[(r,'g') for r in ['rbx','r12']],'',5249),
     ('F4',5249,[R15,RBP,('r13',P1352)],'',5282 if k==5 else 0),
    ]
out=[]
for k in range(6):
    for name,i,spec,kind,ret in it(k):
        out.append((f'{name.lower()}{k}',i,spec,kind,ret,k))
json.dump([(a,b,c,d,e,f) for a,b,c,d,e,f in out],open('/tmp/pg25/gen/g5cuts.json','w'))
L=[]
for nm,i,spec,kind,ret,k in out:
    extra=''
    args=[f'{i}', regs(spec)]
    opt=[]
    if kind=='vloop':
        opt.append('(extra := [(75, 96), (76, 96)])')
        opt.append(f"(aliases := idxAl {G['rax']} {G['r9']} 7 ++ idxAl {G['r13']} {G['r9']} 8)")
        opt.append('(loopRw := true)')
    if kind=='sloop':
        opt.append('(extra := [(75, 24), (76, 24)])')
        opt.append(f"(aliases := [(.var {G['rsi']}, 7, 0), (.var {G['rdx']}, 8, 24)])")
        opt.append('(loopRw := true)')
    if kind in('vloop','sloop','m3'):
        opt.append('(vregs := [(.mm3, [.var 73, .var 74])])')
    if kind=='res':
        opt.append('(ws := [⟨0, 1352, 8, .var 25⟩])')
    if ret: opt.append(f'(ret := {ret})')
    L.append(f'/-- Table {k}: `{nm}` (directive {i}). -/\ndef {nm} : Cut2 := it {" ".join(args)} {" ".join(opt)}'.rstrip())
open('/tmp/pg25/gen/g5cuts.lean','w').write('\n\n'.join(L)+'\n')
W=[]
for nm,i,spec,kind,ret,k in out:
    W.append(f'sym_walk w{nm} := run code jt cuts {nm}.i {nm}.S')
open('/tmp/pg25/gen/g5walks.lean','w').write('\n'.join(W)+'\n')
print(len(out))
