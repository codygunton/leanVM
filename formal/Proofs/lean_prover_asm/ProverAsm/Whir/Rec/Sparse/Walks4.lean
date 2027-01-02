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
# The sparse arm's result: the templates (x86-64)

From directive 6712 to 6750: the buffer of the table and the data of the last passes' closure.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtK : List (Nat × Nat) := [(6727, 9484)]

def cutsK : List Nat := [6750, 9484]

/-- The plan is made (directive 6712). -/
def kA : Cut2 where
  i := 6712
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 160 (.var 18)]
  ret := 6726

/-- `__rust_alloc` returned the table's buffer (directive 6726). -/
def kB : Cut2 where
  i := 6726
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := []

/-- It refused (directive 9484). -/
def kR : Cut2 where
  i := 9484
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 9488

sym_walk xA := run code jtK cutsK kA.i kA.S
sym_walk xB := run code jtK cutsK kB.i kB.S
sym_walk xR := run code jtK cutsK kR.i kR.S

end

end ProverAsm.Whir.Rec.Sparse
