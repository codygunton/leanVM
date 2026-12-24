import sys,json,os
sys.path.insert(0,'/tmp/pg25'); sys.path.insert(0,'/tmp/pg25/gen')
import g4
PARTS={'A':lambda c: 3748<=c<4230,'B':lambda c: 4230<=c<4566 or c in (7383,7395,7406),'C':lambda c: 4566<=c<4853}
DOC={'A':"the claim's point, `tables()` and the loop over the tables (3748 to 4229)",
     'B':"`drop_glue::<[Table]>`, the owners' concatenation and the three owners' `Vec`s (4230 to 4565)",
     'C':"the spans and `w.columns()`, to the call of `prove_balance` (4566 to 4853)"}
def extra(part):
    p='/tmp/pg25/gen/g4split_%s.lean'%part
    return open(p).read() if os.path.exists(p) else ''
def edges(part):
    p='/tmp/pg25/gen/g4edges_%s.lean'%part
    return open(p).read() if os.path.exists(p) else ''
def emit(part):
    cs=[c for c in g4.CUTS if PARTS[part](c)]
    ws='\n'.join(f'sym_walk w{c} := run code jt cuts c{c}.i c{c}.S' for c in cs)
    return f'''module

public import ProverAsm.Prove.Exec.G4.Cuts
public meta import ProverAsm.Prove.Exec.G4.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# G4's walks, part {part}: {DOC[part]}

One walk from each cut of `ProverAsm.Prove.Exec.G4.Cuts` in the part, and each leaf's edge check, in this module
(the kernel does not unfold another module's walk states).
-/

namespace ProverAsm.Prove.Exec.G4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

{ws}
{extra(part)}{edges(part)}
end

end ProverAsm.Prove.Exec.G4
'''
if __name__=='__main__':
    for part in 'ABC':
        open(f'/tmp/pg25/G4/Walks{part}.lean','w').write(emit(part))
    # probe module
    names=[]
    for part in 'ABC':
        names+= [f'c{c}' for c in g4.CUTS if PARTS[part](c)]
    names+= [n for n in sys.argv[1:]]
    lines='\n'.join(f'#eval leafMap "{n}" (run code jt cuts {n}.i {n}.S)' for n in names)
    t=open('/tmp/pg25/scratch/T.lean').read()
    head=t[:t.index('#eval')]
    head=head.replace('ProverAsm.Prove.Exec.G5.Cuts','ProverAsm.Prove.Exec.G4.Cuts').replace('ProverAsm.Prove.Exec.G5.T','ProverAsm.Prove.Exec.G4.T').replace('ProverAsm.Prove.Exec.G5\n','ProverAsm.Prove.Exec.G4\n')
    open('/tmp/pg25/scratch/T4.lean','w').write(head+lines+'\n\nend ProverAsm.Prove.Exec.G4.T\n')
