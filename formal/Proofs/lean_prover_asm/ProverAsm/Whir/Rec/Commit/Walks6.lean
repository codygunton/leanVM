module

public import ProverAsm.Whir.Rec.Commit.Walks5
public meta import ProverAsm.Whir.Rec.Commit.Walks5

/-!
# A level's next commitment: the walks that set the workers' slots to zero, and that of a refused block (x86-64)

Ghosts as in `Walks5`. The templates of the two loops have the frame without the caller's argument as region `0`, and the part of the slots' block that one turn writes as region `1`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The block of the slots was refused (directive 7574): RBX is its alignment, R14 its size. -/
def atOR : Cut2 where
  i := 7574
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit 128), (.r14, .var 26)]
  words := []
  ret := 7578

/-- The loop over four slots (directive 2914): RCX slots are done, RDX their last. Region `1`: the next four. -/
def atY4 : Cut2 where
  i := 2914
  rs := [(17, 7832), (30, 512)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rsi, .ptr 1 384)]
  words := []

/-- The loop over one slot (directive 2930): RCX the first slot of the loop, RDX how far. Region `1`: the slot's tag. -/
def atY : Cut2 where
  i := 2930
  rs := [(17, 7832), (30, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 32), (.rcx, .var 33), (.rdx, .var 35)]
  words := []
  aliases := [(mkAdd64 (mkAdd64 (.var 33) (mkBin .mul .W64 (.var 35) (.lit 1))) (.lit 0), 1, 0)]

sym_walk wOR := run code jtO cutsO atOR.i atOR.S
sym_walk wY4 := run code jtO cutsO atY4.i atY4.S
sym_walk wY := run code jtO cutsO atY.i atY.S

end

end ProverAsm.Whir.Rec.Commit
