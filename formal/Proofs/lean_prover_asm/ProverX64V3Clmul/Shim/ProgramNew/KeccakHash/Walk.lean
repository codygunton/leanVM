module

public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
public meta import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Cuts
public meta import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Cuts

/-!
# `keccak_hash`'s walks (x86-64)

The seven walks of `Cuts.lean`'s table (`wEntry`, `wLoop`, `wBack`, `wPad`, `wLast`, `wFin`, `wOut`)
and what their writes give, by the newest write of each byte of the frame (`findWrite`): checks on the
literal states, in their own module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Isa.HashKeccakHash (code jumpTargets)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jumpTargets [38] 0 entryS
sym_walk wLoop := run code jumpTargets [] 38 loopS
sym_walk wBack := run code jumpTargets [38] 56 backS
sym_walk wPad := run code jumpTargets [81] 80 padS
sym_walk wLast := run code jumpTargets [82] 81 lastS
sym_walk wFin := run code jumpTargets [] 82 finS
sym_walk wOut := run code jumpTargets [] 102 outS

/-- The bytes of the code's copies of lanes 0 to 13, from the state's in `ws`' start memory. -/
def Copies (ws : List Write) : Prop :=
  (∀ j < 32, findWrite 0 (392 + j) ws = some (.load 0 (8 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ j < 32, findWrite 0 (360 + j) ws = some (.load 0 (40 + 8 * (j / 8)) 8, j % 8)) ∧
    (∀ j < 32, findWrite 0 (424 + j) ws = some (.load 0 (72 + 8 * (j / 8)) 8, j % 8)) ∧
    ∀ j < 16, findWrite 0 (456 + j) ws = some (.load 0 (104 + 8 * (j / 8)) 8, j % 8)

instance (ws : List Write) : Decidable (Copies ws) := by unfold Copies; infer_instance

/-- The copy of the lane at `o` that the last block's XOR reads: lanes 0 to 3 from 392, 4 to 7 from
360, 8 to 13 from 424; the lanes past them from the state. -/
def copyOff (o : Nat) : Nat :=
  if o < 32 then 392 + o else if o < 64 then 360 + (o - 32) else if o < 112 then 424 + (o - 64)
  else 8 + o

/-- Lane `i` of the state as the last block's XOR reads it, lane 14 in R12. -/
def laneS (i : Nat) : Sym := if i = 14 then .reg .r12 else .load 0 (copyOff (8 * i)) 8

end

public section

/-! ## The registers -/

theorem entry_regs0 : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S0.reg .rbx = some (.reg .rdi) ∧
    wEntry.S0.reg .rbp = some (.reg .rbp) ∧ wEntry.S0.reg .r12 = some (.reg .rsi) ∧
    wEntry.S0.reg .r13 = some (.ptr 0 8) ∧
    wEntry.S0.reg .r14 = some (.bin .sub .W64 (.reg .rdx) blocksS) ∧
    wEntry.S0.reg .r15 = some (.bin .add .W64 (.reg .rsi) blocksS) := by decide +kernel

theorem entry_regs1 : wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rbx = some (.reg .rdi) ∧
    wEntry.S1.reg .rbp = some (.reg .rbp) ∧ wEntry.S1.reg .r12 = some (.lit 0) ∧
    wEntry.S1.reg .r14 = some (.bin .sub .W64 (.reg .rdx) blocksS) ∧
    wEntry.S1.reg .rdi = some (.ptr 0 216) ∧
    wEntry.S1.reg .rsi = some (.bin .add .W64 (.reg .rsi) blocksS) ∧
    wEntry.S1.reg .rdx = some (.bin .sub .W64 (.reg .rdx) blocksS) := by decide +kernel

theorem loop_regs : wLoop.S0.reg .rsp = some (.ptr 0 0) ∧ wLoop.S0.reg .rbx = some (.reg .rbx) ∧
    wLoop.S0.reg .rbp = some (.reg .rbp) ∧ wLoop.S0.reg .rdi = some (.reg .r13) ∧
    wLoop.S0.reg .r12 = some (.ptr 1 0) ∧ wLoop.S0.reg .r13 = some (.reg .r13) ∧
    wLoop.S0.reg .r14 = some (.reg .r14) ∧ wLoop.S0.reg .r15 = some (.reg .r15) := by decide +kernel

theorem back_regs0 : wBack.S0.reg .rsp = some (.ptr 0 8) ∧ wBack.S0.reg .rbx = some (.reg .rbx) ∧
    wBack.S0.reg .rbp = some (.reg .rbp) ∧
    wBack.S0.reg .r12 = some (.bin .add .W64 (.lit 136) (.reg .r12)) ∧
    wBack.S0.reg .r13 = some (.reg .r13) ∧ wBack.S0.reg .r14 = some (.reg .r14) ∧
    wBack.S0.reg .r15 = some (.reg .r15) := by decide +kernel

theorem back_regs1 : wBack.S1.reg .rsp = some (.ptr 0 0) ∧ wBack.S1.reg .rbx = some (.reg .rbx) ∧
    wBack.S1.reg .rbp = some (.reg .rbp) ∧ wBack.S1.reg .r12 = some (.load 0 120 8) ∧
    wBack.S1.reg .r14 = some (.reg .r14) ∧ wBack.S1.reg .rdi = some (.ptr 0 216) ∧
    wBack.S1.reg .rsi = some (.reg .r15) ∧ wBack.S1.reg .rdx = some (.reg .r14) := by decide +kernel

theorem pad_regs (r : Reg64) : wPad.S0.reg r = some (.reg r) := by cases r <;> decide +kernel

theorem last_regs (r : Reg64) : wLast.S0.reg r = some (.reg r) := by cases r <;> decide +kernel

theorem fin_regs : wFin.S0.reg .rsp = some (.ptr 0 0) ∧ wFin.S0.reg .rbx = some (.reg .rbx) ∧
    wFin.S0.reg .rbp = some (.reg .rbp) ∧ wFin.S0.reg .rdi = some (.ptr 0 8) := by decide +kernel

theorem out_regs : wOut.S0.reg .rsp = some (.ptr 0 536) ∧ wOut.S0.reg .rbp = some (.reg .rbp) ∧
    ∀ p ∈ slots, wOut.S0.reg p.2 = some (.load 0 p.1 8) := by decide +kernel

/-! ## The writes -/

theorem pad_mem : wPad.S0.mem = [⟨0, 0, 1, .bin .xor .W8 (.load 0 0 1) (.lit 1)⟩] := by decide +kernel

theorem last_mem : wLast.S0.mem =
    [⟨0, 0, 1, .bin .xor .W8 (.load 0 0 1) (.lit 18446744073709551488)⟩] := by decide +kernel


theorem entry_low : (∀ w ∈ wEntry.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 528) ∧
    ∀ w ∈ wEntry.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 528 := by decide +kernel

theorem entry_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) wEntry.S0.mem = some (.reg p.2, i) ∧
      findWrite 0 (p.1 + i) wEntry.S1.mem = some (.reg p.2, i) := by decide +kernel

theorem entry_zero : (∀ j < 200, findWrite 0 (8 + j) wEntry.S0.mem = some (.lit 0, j % 8)) ∧
    ∀ j < 200, findWrite 0 (8 + j) wEntry.S1.mem = some (.lit 0, j % 8) := by decide +kernel

/-- The last block and the copies, zero when there is no whole block. -/
theorem entry_tail : ∀ j < 264, findWrite 0 (216 + j) wEntry.S1.mem =
    if 136 ≤ j ∧ j < 144 then none else some (.lit 0, j % 8) := by decide +kernel

theorem loop_low : ∀ w ∈ wLoop.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem loop_state : ∀ j < 200, findWrite 0 (8 + j) wLoop.S0.mem =
    if j < 136 then
      some (.bin .xor .W64 (.load 0 (8 + 8 * (j / 8)) 8) (.load 1 (8 * (j / 8)) 8), j % 8)
    else none := by decide +kernel

theorem back_low : (∀ w ∈ wBack.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488) ∧
    ∀ w ∈ wBack.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem back_state : (∀ j < 200, findWrite 0 (8 + j) wBack.S0.mem = none) ∧
    ∀ j < 200, findWrite 0 (8 + j) wBack.S1.mem = none := by decide +kernel

theorem back_copies : Copies wBack.S1.mem := by decide +kernel

theorem back_blk : ∀ j < 136, findWrite 0 (216 + j) wBack.S1.mem = some (.lit 0, j % 8) := by
  decide +kernel

theorem fin_low : ∀ w ∈ wFin.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 488 := by decide +kernel

theorem fin_state : ∀ j < 200, findWrite 0 (8 + j) wFin.S0.mem =
    if j < 136 then
      some (.bin .xor .W64 (laneS (j / 8)) (.load 0 (216 + 8 * (j / 8)) 8), j % 8)
    else none := by decide +kernel

theorem out_mem : ∀ w ∈ wOut.S0.mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by decide +kernel

theorem out_digest : ∀ j < 32, findWrite 1 j wOut.S0.mem =
    some (.load 0 (8 + 8 * (j / 8)) 8, j % 8) := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
