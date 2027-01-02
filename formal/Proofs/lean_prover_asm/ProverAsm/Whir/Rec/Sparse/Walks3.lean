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
# The sparse arm's marks of live blocks: the templates (x86-64)

From directive 5105 to 5491: eight bytes for the first end of the plan, and a zeroed byte for each row.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtL : List (Nat × Nat) := [(5108, 9139), (5114, 8367), (5115, 5488), (5122, 5491), (5123, 8369)]

def cutsL : List Nat := [5491, 8367, 8369, 9139]

/-- `malloc` is called (directive 5105). Region 1 its GOT slot. -/
def bA : Cut2 where
  i := 5105
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  ret := 5107

/-- `malloc` refused (directive 5107). -/
def bB0 : Cut2 where
  i := 5107
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []

/-- `malloc` returned a block, region 1 (directive 5107). -/
def bB : Cut2 where
  i := 5107
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
  words := [fw 456 (.var 19)]
  ret := 5120

/-- `handle_alloc_error` is called (directive 9139). -/
def bH : Cut2 where
  i := 9139
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 9143

/-- `__rust_alloc_zeroed` returned the marks of the live blocks (directive 5120). -/
def bC : Cut2 where
  i := 5120
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := []

/-- It refused (directive 8369): `handle_error` is called with the alignment 1. -/
def bR : Cut2 where
  i := 8369
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 1)]
  words := [fw 40 (.var 18)]
  ret := 8373

sym_walk tA := run code jtL cutsL bA.i bA.S
sym_walk tB0 := run code jtL cutsL bB0.i bB0.S
sym_walk tB := run code jtL cutsL bB.i bB.S
sym_walk tH := run code jtL cutsL bH.i bH.S
sym_walk tC := run code jtL cutsL bC.i bC.S
sym_walk tR := run code jtL cutsL bR.i bR.S

end

end ProverAsm.Whir.Rec.Sparse
