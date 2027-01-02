module

public import ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The sparse arm's plan starts: the template (x86-64)

From directive 5491 to 5531: the two `Vec`s of the plan, and the numbers that its loops use.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtP : List (Nat × Nat) := [(5525, 5531)]

def cutsP : List Nat := [5531]

/-- The marks of the live blocks are there (directive 5491): R12 the domain's logarithm, RBX the place of the first end. -/
def pA : Cut2 where
  i := 5491
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r12, .var 19)]
  words := [fw 1208 (.var 19), fw 200 (.var 20), fw 1176 (.var 21), fw 1184 (.var 22), fw 1200 (.var 23), fw 1912 (.lit 10)]

sym_walk yA := run code jtP cutsP pA.i pA.S

end

end ProverAsm.Whir.Rec.Sparse
