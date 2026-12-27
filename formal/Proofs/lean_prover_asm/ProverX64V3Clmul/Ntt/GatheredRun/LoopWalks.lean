module

public import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks around its loop over tasks

- `wH`, from 87 to the head of the loop over the groups of eight lanes (941). The code cuts the lines into the stage
  (`160(pass)` words) and the scratch (the rest), and writes the loop's constants in the frame. The other leaves have
  no run: the two panics (1571, 1578), the path of a pass with no stage (134), and an empty loop (1516, twice).
- `wTail`, from the loop's end (1516) to the return: the borrow given back (`incq`), the pushed registers restored. A
  pass that streams runs `sfence` first.

Region `0` is the frame, region `1` the cell, region `2` the pass (193 bytes, read-only).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of the two walks, each with its target. -/
def jtH : List (Nat × Nat) := [(89, 1571), (92, 1578), (103, 134), (106, 1516), (109, 1516), (133, 941), (1518, 1520)]

/-- The state at 87. -/
def sH : SState := initRo [1, 2] [520, 40, 193] [(.rsp, .ptr 0 8), (.r15, .ptr 2 0)] [] [] [(.load 0 152 8, 1, 0)]

/-- The state at the loop's end. -/
def sT : SState := initRo [0] [520, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 152 8, 1, 0)]

sym_walk wH := run ProverX64V3Clmul.Ntt.RunClosure0.code jtH [134, 941, 1516, 1571, 1578] 87 sH

sym_walk wTail := run ProverX64V3Clmul.Ntt.RunClosure0.code jtH [] 1516 sT

/-- The stage's words, the scratch's words, the lines' address, the scratch's address. -/
def stageS : Sym := .load 2 160 8
def restS : Sym := .bin .sub .W64 (.reg .rsi) stageS
def ptrS : Sym := .load 1 16 8
def scrS : Sym := .bin .add .W64 ptrS (.bin .mul .W64 stageS (.lit 8))

/-- An address's bits 3 to 5, with a length's low three bits: `0` for a stage that the streaming copy takes. -/
def alignS (len addr : Sym) : Sym :=
  .bin .or .W64 (.bin .and .W32 (.un .trunc .W32 len) (.lit 7)) (.bin .and .W32 addr (.lit 56))

/-- The stream byte, as the code moves it. -/
def streamS : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 2 192 1))

/-- The groups of eight lanes. -/
def octetsS : Sym := .bin .shr .W64 (.load 2 96 8) (.lit 3)

/-- **What the code leaves in the frame at 941**, by offset. -/
def headSyms : List (Nat × Sym) :=
  [(56, ptrS), (72, scrS), (80, stageS), (104, restS), (376, octetsS), (392, .ptr 2 32),
    (416, .bin .shr .W64 stageS (.lit 3)), (424, .bin .shr .W64 restS (.lit 3)), (432, alignS stageS ptrS),
    (440, alignS restS scrS), (240, .lit 0)]

/-- The bytes that `wH` writes at 941. -/
def headRanges : List (Nat × Nat) := (23, 24) :: headSyms.map fun w => (w.1, w.1 + 8)

/-- The callee-saved registers that the epilogue pops, with the frame's offsets. -/
def popSyms : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 520), (.rbx, .load 0 464 8), (.r12, .load 0 472 8), (.r13, .load 0 480 8), (.r14, .load 0 488 8),
    (.r15, .load 0 496 8), (.rbp, .load 0 504 8)]

/-- The borrow flag, one more. -/
def backS : Sym := .bin .add .W64 (.load 1 0 8) (.lit 1)

/-- A leaf of `wTail` has the pushed registers back, and wrote only the borrow flag. -/
def backOk (S : SState) : Bool :=
  popSyms.all (fun p => decide (S.reg p.1 = some p.2)) && ProverX64V3Clmul.Trace.writesIn [1] S &&
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(0, 8)] S.mem && ProverX64V3Clmul.Runtime.wroteAt 1 0 8 backS S.mem

end

public section

theorem wH_regs : wH.S5.reg .rsp = some (.ptr 0 8) ∧ wH.S5.reg .r15 = some (.ptr 2 0) ∧
    wH.S5.reg .r12 = some (.reg .r12) ∧ wH.S5.reg .rax = some (.lit 0) := by
  decide +kernel

theorem wH_mem : ProverX64V3Clmul.Trace.writesIn [0] wH.S5 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 520 headRanges wH.S5.mem = true := by
  decide +kernel

theorem wH_words : headSyms.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 wH.S5.mem) = true := by
  decide +kernel

theorem wH_stream : ProverX64V3Clmul.Runtime.wroteAt 0 23 1 streamS wH.S5.mem = true := by
  decide +kernel

/-- The two paths of `wTail`, with `sfence` and without, end in one state. -/
theorem wTail_ok : backOk wTail.S0 = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
