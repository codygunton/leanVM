module

public import ProverAsm.Whir.Rec.Commit.Walks1
public meta import ProverAsm.Whir.Rec.Commit.Walks1

/-!
# The encode's refused allocation: its walk (x86-64)
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The exit of a refused allocation (directive 7567), R14 the alignment. -/
def atX : Cut2 where
  i := 7567
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 7571

sym_walk wX := run code [] [] atX.i atX.S

end

end ProverAsm.Whir.Rec.Commit
