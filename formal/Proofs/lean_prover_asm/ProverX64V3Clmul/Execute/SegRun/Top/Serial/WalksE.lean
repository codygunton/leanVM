module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public import ProverX64V3Clmul.Execute.Ends.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the walks of its two shared exits

The first two calls of `walk::<Mem>` leave on the same code:

- `exE` (4795): an error. Its first word is in RCX, its second word's low byte in RAX; the 104 bytes
  at `R + 1024` are copied to the result, on to the epilogue (4843);
- `exD` (4839): the program's end. `Ok(true)` into the result, on to the epilogue.

`wW1x`: the walk from the first call's return (56) that stops at 4795 too, and before the bound
panic (4934).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (copiesAt')

set_option Elab.async false

@[expose] public section

/-- The registers at `exE`: the error's first word, its second word's low byte. -/
def exERegs : List (Reg64 × Sym) :=
  [(.rcx, .load 0 1032 8), (.rax, .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.load 0 1040 8)))]

/-- An error of a walk, to be copied to the result. -/
def exE : Cut2 := sc 4795 exERegs

/-- The program's end. -/
def exD : Cut2 := sc 4839 []

end

sym_walk wExE := run code jt stops exE.i exE.S
sym_walk wExD := run code jt stops exD.i exD.S
sym_walk wW1x := run code jt (4795 :: 4934 :: stops) w1.i w1.S

public section

/-- **The error's leaf after the first walk** (to 4795): nothing written, the error's first word in
RCX, its second word's low byte in RAX. -/
theorem w1_err : wW1x.S0.mem = [] ∧ wW1x.S0.reg .rsp = some (.ptr 0 8) ∧
    wW1x.S0.reg .rcx = some (.var 45) ∧
    wW1x.S0.reg .rax = some (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 46))) := by
  decide +kernel

/-- **The end's leaf after the first walk** (to 4839): nothing written. -/
theorem w1_done : wW1x.S1.mem = [] ∧ wW1x.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **The mark's leaf after the first walk** (to 66): nothing written, the marks' table in RAX, the
run's `pc` in RBX. -/
theorem w1_mark : wW1x.S3.mem = [] ∧ wW1x.S3.reg .rsp = some (.ptr 0 8) ∧
    wW1x.S3.reg .rax = some (.var 40) ∧ wW1x.S3.reg .rbx = some (.un (.bytes 0 4) .W64 (.var 47)) ∧
    wW1x.S3.reg .r13 = some (.ptr 3 0) ∧ wW1x.S3.reg .r15 = some (.ptr 4 0) := by
  decide +kernel

/-- **The error's copy**: 104 bytes, nothing else written. -/
theorem exE_leaf : copiesAt' wExE.S0.mem 1 0 104 1032 = true ∧
    writesWithin wExE.S0 [(1, 0, 104)] = true ∧ wExE.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`Ok(true)`** into the result. -/
theorem exD_leaf : Ends.writesWords wExD.S0.mem
      [(1, 0, 8, .lit 18446744073709551615), (1, 8, 1, .lit 1)] = true ∧
    writesWithin wExD.S0 [(1, 0, 104)] = true ∧ wExD.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
