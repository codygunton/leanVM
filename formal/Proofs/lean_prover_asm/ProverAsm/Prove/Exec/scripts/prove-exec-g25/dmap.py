import sys
L=open('/tmp/pg25/pe.s').read().split('\n')
BASE=100214
drop={104237,104349,104522}
out=[]  # (d, sline, text)
d=-1
for i,t in enumerate(L):
    s=BASE+i
    if i==0: continue
    st=t.strip()
    if not st or st.startswith('.cfi') or st.startswith('.Ltmp'): continue
    if s in drop: continue
    d+=1
    out.append((d,s,t))
import pickle; pickle.dump(out,open('/tmp/pg25/dmap.pkl','wb'))
for d,s,t in out: print(d,s,t,sep='\t')
