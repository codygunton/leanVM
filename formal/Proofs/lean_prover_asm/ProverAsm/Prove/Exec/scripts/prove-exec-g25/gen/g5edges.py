import json,re
cuts=json.load(open('/tmp/pg25/gen/g5cuts.json'))
M={}
for line in open('/tmp/pg25/gen/g5map.txt'):
    p=line.split(); M[p[0]]=[tuple(x.split(':')) for x in p[1:]]
G={'rax':60,'rbx':61,'rcx':62,'rdx':63,'rsi':64,'rdi':65,'r8':66,'r9':67,'r10':68,'r11':69,'r12':70,'r13':71,'r14':72}
byname={c[0]:c for c in cuts}
bydir={}
for nm,i,spec,kind,ret,k in cuts: bydir[(k,i)]=nm
def sigma(B,S):
    if B in ('c4875','c4868','c4873r','c5274','c5282','h0') or B.startswith('h'): return '[]'
    nm,i,spec,kind,ret,k=byname[B]
    if kind=='vloop': return f'(σV {B} {S})'
    if kind=='sloop': return f'(σS {B} {S})'
    return f'(σOf {B} {S})'
CALL={  # return directive -> (res, resM, clim)
 4959:('[]','[(0, 1352, 25)]','[(0, 1352, 1424)]'),4983:('[]','[(0, 1352, 25)]','[(0, 1352, 1424)]'),5125:('[]','[(0, 1352, 25)]','[(0, 1352, 1424)]'),
 5077:('[]','[]','[]'),5107:('[]','[]','[]'),5219:('[]','[]','[]'),5249:('[]','[]','[]'),5282:('[]','[]','[]'),
 5258:('[]','[]','[(0, 352, 368)]'),5270:('[]','[]','[(0, 352, 368)]'),
 5099:('[]','[]','[]'),5241:('[]','[]','[]'),
}
DEAD_CALL={8015,7560,8023,7590,6813,7895}
def pcount(B):
    if B in ('c4873r',): return 5
    if B in ('c4875',): return 6
    if B=='h0': return 6
    return 7
def nameOf(k,T,src):
    if T==4935: return f'h{k+1}' if k+1<6 else None
    if T==5274: return 'c5274'
    return bydir[(k,T)]
out=[]
lim='limG'
for nm,i,spec,kind,ret,k in cuts:
    w='w'+nm; conj=[]; notes=[]
    for stop,S in M[nm]:
        Sx=f'{w}.{S}'
        if stop.startswith('call'):
            T=int(stop[4:])
            if T in DEAD_CALL: notes.append(f'a panic (back at {T})'); continue
            B=nameOf(k,T,nm)
            res,resM,clim=CALL[T]
            conj.append(f'callOk2 {sigma(B,Sx) if B not in("c5282",) else "[]"} {res} {resM} {nm} {B} {pcount(B)} {Sx} {lim} {clim} [] = true')
        elif stop.startswith('at'):
            T=int(stop[2:])
            if nm.startswith(('a2','a3')) and T in (4935,5274):
                notes.append('the `None` of `scaled` (dead)'); continue
            B=nameOf(k,T,nm)
            conj.append(f'edgeOk2 {sigma(B,Sx)} {nm} {B} {pcount(B)} {Sx} {lim} = true')
        else:
            raise Exception(stop)
    conj=list(dict.fromkeys(conj))
    if not conj: continue
    doc=f'/-- **`{nm}`\'s leaves** (table {k}, from {i})' + (f'; not checked: {", ".join(sorted(set(notes)))}' if notes else '') + '. -/'
    body=' ∧\n    '.join(conj)
    out.append(f'{doc}\ntheorem {w}_ok :\n    {body} := by\n  decide +kernel')
open('/tmp/pg25/gen/g5edges_it.lean','w').write('\n\n'.join(out)+'\n')
print(len(out))
