import re,sys
D={}
for line in open('/tmp/pg25/d.txt'):
    d,t=line.rstrip('\n').split('\t',1); D[int(d)]=t.strip()
lab={}
for d,t in D.items():
    if t.endswith(':'): lab[t[:-1]]=d
def succ(d):
    t=D[d]; op=t.split()[0] if t else ''
    if op=='jmp':
        tg=t.split()[1]
        return [lab[tg]] if tg in lab else []
    if op.startswith('j'):
        tg=t.split()[1]; return [d+1]+([lab[tg]] if tg in lab else [])
    if op in('retq','ud2'): return []
    return [d+1]
def reach(starts,stops):
    seen=set(); st=list(starts)
    while st:
        d=st.pop()
        if d in seen: continue
        seen.add(d)
        if d in stops and d not in starts: continue
        t=D[d]
        if t.startswith('callq') and ('panic' in t or 'handle_error' in t or 'handle_alloc' in t or 'unwrap_failed' in t or 'slice_' in t and 'fail' in t or 'expect_failed' in t or 'assert' in t):
            continue
        for s in succ(d): st.append(s)
    return seen
if __name__=='__main__':
    a=int(sys.argv[1]); stops=set(int(x) for x in sys.argv[2].split(','))
    S=reach([a],stops)
    blocks=sorted(d for d in S if D[d].endswith(':') or d==a)
    print(len(blocks),'blocks')
    calls=[(d,D[d]) for d in sorted(S) if D[d].startswith('call')]
    print(len(calls),'calls')
    for d,t in calls: print(' ',d,t[:150])
    rng=[];s=sorted(S);b=s[0];p=b
    for x in s[1:]:
        if x!=p+1: rng.append((b,p)); b=x
        p=x
    rng.append((b,p)); print(rng)
