module

public import ProverAsm.Whir.Rec.Commit.Walks1
public meta import ProverAsm.Whir.Rec.Commit.Walks1

/-!
# The encode: the walks of its refused allocation and of a jump (x86-64)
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

/-- The jump after the 64-bit division (directive 2670). -/
def atA2j : Cut2 where
  i := 2670
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

sym_walk wA2j := run code [(2670, 2675)] [2675] atA2j.i atA2j.S
sym_walk wX := run code [] [] atX.i atX.S

end

end ProverAsm.Whir.Rec.Commit
