import sys
sys.path.insert(0,'/tmp/pg25')
from cfg import D,lab,reach
a=int(sys.argv[1]); stops=set(int(x) for x in sys.argv[2].split(','))
extra=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else []
S=reach([a]+extra,stops)
out=[]
for d in sorted(S):
    t=D[d]; op=t.split()[0] if t else ''
    if op.startswith('j') and len(t.split())>1 and t.split()[1] in lab:
        out.append((d,lab[t.split()[1]]))
print('['+', '.join(f'({x}, {y})' for x,y in out)+']')
