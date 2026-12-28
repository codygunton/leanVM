module

public import ProverAsm.Witness.X64.BlockLanes.Slot.RoundLoop
public meta import ProverAsm.Witness.X64.BlockLanes.Slot.RoundLoop
public import ProverAsm.Witness.X64.BlockLanes.Slot.Copy0Walks
public meta import ProverAsm.Witness.X64.BlockLanes.Slot.Copy0Walks
public import ProverAsm.Witness.X64.Lanes.CommitFacts

/-!
# A round's copy into the slot: the walks around the loop

In a round of `block_lanes_into` with a slot, after `linear` (directive `468`), `store(round, &u)`
copies `u`'s 102400 bytes into the slot's round at `D = base + 8·stride·r` (`r` = R14, `base` and
`stride` the frame words `32` and `48`): `memcpy` of the `h` bytes up to the next 64-byte boundary
`A = D + h`, the loop of non-temporal stores (`RoundLoop`) over `rbOf h` bytes, `memcpy` of the rest.

- `wR1`: from `468` to the first `memcpy` call; it writes the frame words `80` (`h`), `88`
  (`102400 - h`) and `96` (`D`);
- `wR2`: from its return (`488`) to the loop's head (RAX `0`);
- `wR3`: from the loop's exit (`500`) to the second `memcpy` call, the tail's.

The leaves' values (`rdS` the destination, `rhS` its distance `h` to the next 64-byte boundary,
`rbS` the loop's bound) and their arithmetic: `h = hOf D`, `rbOf h = (102400 - h) / 64 · 64`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Slot

open NativeRustcX64 ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open NativeRustcX64.Sym hiding M64
open ProverAsm.Witness.X64.Tramp.Fc (rbOf rbOf_le rbOf_ge rbOf_mod rbOf_tail and_106432 rGotMemcpy)
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq hOf_mod and_m64 M64 or_eq_add)

@[expose] public section

/-- The first `memcpy`'s return, and the second's. -/
def rc1Ret : Nat := 488
def rc2Ret : Nat := 509

/-- The round copy's start, after `linear`'s return. -/
def rcAt : Nat := 468

def r1T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def r2T : Tpl where
  sizes := []
  regs := [(.r13, .var 70), (.rbx, .var 72), (.r12, .var 61)]

def r3T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 61)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The destination: the frame word `32` plus eight times R14 times the frame word `48`. -/
def rdS : Sym :=
  .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .r14) (.load 0 56 8)) (.lit 8))

/-- The destination's distance to the next 64-byte boundary. -/
def rhS : Sym := .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.lit 63) rdS) (.lit M64)) rdS

/-- The aligned destination: the frame word `128` rounded down to 64. -/
def raS : Sym := .bin .and .W64 (.load 0 136 8) (.lit M64)

/-- The tail's word, `102400 - h`. -/
def rtS : Sym := .bin .sub .W64 (.lit 102400) rhS

/-- The loop's bound. -/
def rbS : Sym := .bin .and .W32 rtS (.lit 106432)

end

set_option Elab.async false

public section

sym_walk wR1 := run code (jumpTable code) [] rcAt r1T.S

sym_walk wR2 := run code (jumpTable code) [rlAt] rc1Ret r2T.S

sym_walk wR3 := run code (jumpTable code) [] rlOut r3T.S

end

public section

theorem wR1_leaf : run code (jumpTable code) [] rcAt r1T.S =
    some [⟨[], wR1.S0, .call "memcpy" rc1Ret⟩] := wR1

theorem wR1_regs : wR1.S0.reg .rdi = some rdS ∧ wR1.S0.reg .rsi = some (.load 0 24 8) ∧
    wR1.S0.reg .rdx = some rhS ∧ wR1.S0.reg .r13 = some raS ∧
    wR1.S0.reg .rbx = some (.bin .add .W64 (.load 0 168 8) raS) ∧
    wR1.S0.reg .r12 = some rbS ∧ wR1.S0.reg .rsp = some (.ptr 0 0) ∧
    wR1.S0.reg .rbp = some (.reg .rbp) ∧ wR1.S0.reg .r14 = some (.reg .r14) ∧
    wR1.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

theorem wR1_mem : wR1.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 88, 8, rhS⟩, ⟨0, 104, 8, rdS⟩,
    ⟨0, 96, 8, rtS⟩] := by
  decide +kernel

theorem wR1_w88 : ∀ i < 8, findWrite 0 (80 + 8 + i) wR1.S0.mem = some (rhS, i) := by
  decide +kernel

theorem wR1_w104 : ∀ i < 8, findWrite 0 (96 + 8 + i) wR1.S0.mem = some (rdS, i) := by
  decide +kernel

theorem wR1_w96 : ∀ i < 8, findWrite 0 (88 + 8 + i) wR1.S0.mem = some (rtS, i) := by
  decide +kernel

theorem wR2_leaf : run code (jumpTable code) [rlAt] rc1Ret r2T.S =
    some [⟨[], wR2.S0, .at rlAt⟩] := wR2

theorem wR2_regs : wR2.S0.reg .rax = some (.lit 0) ∧ wR2.S0.mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rax → wR2.S0.reg r = r2T.S.reg r := by
  decide +kernel

theorem wR2_keep : wR2.S0.reg .r13 = some (.var 70) ∧ wR2.S0.reg .rbx = some (.var 72) ∧
    wR2.S0.reg .r12 = some (.var 61) ∧
    ∀ r ∈ [Reg64.rsp, .rbp, .r14, .r15], wR2.S0.reg r = some (.reg r) := by
  decide +kernel

theorem wR3_leaf : run code (jumpTable code) [] rlOut r3T.S =
    some [⟨[], wR3.S0, .call "memcpy" rc2Ret⟩] := wR3

/-- `h + B`, the tail's offset. -/
@[expose] public def roS : Sym := .bin .add .W64 (.load 0 88 8) (.var 61)

theorem wR3_regs : wR3.S0.reg .rdi = some (.bin .add .W64 roS (.load 0 104 8)) ∧
    wR3.S0.reg .rsi = some (.bin .add .W64 (.load 0 24 8) roS) ∧
    wR3.S0.reg .rdx = some (.bin .and .W32 (.load 0 96 8) (.lit 63)) ∧
    wR3.S0.reg .rsp = some (.ptr 0 0) ∧ wR3.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    ∀ r ∈ [Reg64.rbp, .r14, .r15], wR3.S0.reg r = some (.reg r) := by
  decide +kernel

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- **The distance**: `rhS` is `hOf D`, `D` the destination, when its bytes do not wrap. -/
theorem eval_rhS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rhS.eval env = BitVec.ofNat 64 (hOf D.toNat) := by
  simp only [rhS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hd]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 63 + D).toNat = D.toNat + 63 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 := and_m64 (BitVec.ofNat 64 63 + D)
  rw [h1, hOf_eq] at h2
  rw [BitVec.toNat_sub, h2, BitVec.toNat_ofNat]
  have := hOf_lt D.toNat
  have := D.isLt
  simp only [Width.bits] at *
  omega

/-- **The tail's word**: `rtS` is `102400 - h`. -/
theorem eval_rtS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rtS.eval env = BitVec.ofNat 64 (102400 - hOf D.toNat) := by
  simp only [rtS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (rhS.eval env) = _ from eval_rhS hd hnw]
  apply BitVec.eq_of_toNat_eq
  have := hOf_lt D.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- **The loop's bound**: `rbS` is `rbOf h`. -/
theorem eval_rbS {D : BitVec 64} (hd : rdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    rbS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat)) := by
  simp only [rbS, Sym.eval, BinOp.apply]
  rw [show (rtS.eval env) = _ from eval_rtS hd hnw]
  have hh := hOf_lt D.toNat
  apply BitVec.eq_of_toNat_eq
  rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hl : Sym.low .W32 (BitVec.ofNat 64 (102400 - hOf D.toNat)) = BitVec.ofNat 32 (102400 - hOf D.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have hm : Sym.low .W32 (BitVec.ofNat 64 106432) = 106432#32 := by decide
  rw [hl, hm, and_106432 _ hh]
  unfold rbOf
  omega

end

end

end ProverAsm.Witness.X64.BlockLanes.Slot
