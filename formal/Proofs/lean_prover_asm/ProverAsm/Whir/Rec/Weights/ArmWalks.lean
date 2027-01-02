module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The choice of the arm: the walk (x86-64)

From directive 4641: the dense arm starts at 4697, block `_741`, where the folded polynomial has fewer than 12 variables or the queries are few; else the sparse arm starts at 4652.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The rows are folded (directive 4641): R10 the rows of the opened commitment's codeword. -/
def atC0 : Cut2 where
  i := 4641
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r10, .var 18)]
  words := [fw 160 (.var 19), fw 168 (.var 20)]

sym_walk wC0 := run code [(4643, 4697), (4651, 4697)] [4652, 4697] atC0.i atC0.S

end

end ProverAsm.Whir.Rec.Weights
