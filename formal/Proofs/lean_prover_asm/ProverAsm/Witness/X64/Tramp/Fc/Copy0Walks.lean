module

public import ProverAsm.Witness.X64.Tramp.Fc.RoundCopyWalks
public meta import ProverAsm.Witness.X64.Tramp.Fc.RoundCopyWalks

/-!
# Round `0`'s stream copy: the walks

After the slice (directive `654`), `from_committed`'s trampoline copies the state's 102400 bytes
(RBX) into the slot's round `0`, at its base `D` (the frame word `48`): `memcpy` of the `h` bytes up
to the next 64-byte boundary `A = D + h`, a loop of non-temporal stores over `rbOf h` bytes, `memcpy`
of the rest, and reaches directive `694`. The code is not the rounds' copy (`RoundCopyWalks`): its
registers differ, and so does its loop.

- `wZ1`: from `654` to the first `memcpy` call (the frame from 8 bytes below RSP, `memcpy`'s GOT
  slot); it writes no frame word;
- `wZ2`: from its return (`668`) to the loop's head (`672`, RCX `0`);
- `wZL`: one iteration of the loop: R15 `A`, RAX the source's 64-byte chunk's address plus `32`, RCX
  the offset `c`, R14 the bound; it copies the 64 bytes at the source plus `c` to `A + c` and adds 64
  to RCX, back to the head while RCX is below R14, else to the loop's exit (`683`);
- `wZ3`: from the loop's exit to the second `memcpy` call, the tail's, which returns to `694`.

The leaves' values: `zdS` the destination `D`, `zhS` its distance `h` to the next 64-byte boundary,
`zaS` the aligned destination, `ztS` `102400 - h`, `zbS` the loop's bound `rbOf h`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open NativeRustcX64.Sym hiding M64
open ProverAsm.Witness.X64.Lanes (Tpl hOf hOf_lt hOf_eq and_m64 M64)

@[expose] public section

/-- Round `0`'s copy's start, the first `memcpy`'s return, the loop's head and exit, the second
`memcpy`'s return. -/
def z0At : Nat := 654
def z1Ret : Nat := 668
def zlAt : Nat := 672
def zlOut : Nat := 683
def z2Ret : Nat := 694

def z1T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

def z2T : Tpl where
  sizes := []
  regs := [(.r15, .var 70), (.r12, .var 73), (.r13, .var 74)]

/-- The loop's destination chunk, `A + c` (ghosts 70 and 71). -/
def zlDst : Sym := .bin .add .W64 (.var 70) (.var 71)

def zLT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.r15, .var 70), (.rcx, .var 71), (.rax, .var 72), (.r14, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(zlDst, 0, 0), (.bin .add .W64 (.lit 32) zlDst, 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

def z3T : Tpl where
  sizes := [rfSize, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 61), (.r12, .var 73), (.rbx, .var 75)]
  aliases := [(.label rGotMemcpy, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The destination: the frame word `48`. -/
def zdS : Sym := .load 0 56 8

/-- The aligned destination. -/
def zaS : Sym := .bin .and .W64 (.bin .add .W64 zdS (.lit 63)) (.lit M64)

/-- The destination's distance to the next 64-byte boundary. -/
def zhS : Sym := .bin .sub .W64 zaS zdS

/-- `102400 - h`. -/
def ztS : Sym := .bin .sub .W64 (.lit 102400) zhS

/-- The loop's bound. -/
def zbS : Sym := .bin .and .W32 (.un .trunc .W32 ztS) (.lit 106432)

/-- `B | h`, the tail's offset. -/
def zoS : Sym := .bin .or .W64 (.var 61) (.var 73)

end

set_option Elab.async false

public section

sym_walk wZ1 := run code (jumpTable code) [] z0At z1T.S

sym_walk wZ2 := run code (jumpTable code) [zlAt] z1Ret z2T.S

sym_walk wZL := run code (jumpTable code) [zlAt, zlOut] zlAt zLT.S

sym_walk wZ3 := run code (jumpTable code) [] zlOut z3T.S

end

public section

theorem wZ1_leaf : run code (jumpTable code) [] z0At z1T.S =
    some [⟨[], wZ1.S0, .call "memcpy" z1Ret⟩] := wZ1

theorem wZ1_regs : wZ1.S0.reg .rdi = some zdS ∧ wZ1.S0.reg .rsi = some (.reg .rbx) ∧
    wZ1.S0.reg .rdx = some zhS ∧ wZ1.S0.reg .r15 = some zaS ∧ wZ1.S0.reg .r12 = some zhS ∧
    wZ1.S0.reg .r13 = some (.reg .rbx) ∧ wZ1.S0.reg .r14 = some zbS ∧
    wZ1.S0.reg .rbx = some ztS ∧ wZ1.S0.reg .rsp = some (.ptr 0 0) ∧
    wZ1.S0.reg .rbp = some (.reg .rbp) ∧ wZ1.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

theorem wZ2_leaf : run code (jumpTable code) [zlAt] z1Ret z2T.S =
    some [⟨[], wZ2.S0, .at zlAt⟩] := wZ2

theorem wZ2_regs : wZ2.S0.reg .rax = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 73) (.var 74))) ∧
    wZ2.S0.reg .rcx = some (.lit 0) ∧ wZ2.S0.mem = [] := by
  decide +kernel

theorem wZ2_keep : wZ2.S0.reg .r15 = some (.var 70) ∧ wZ2.S0.reg .r12 = some (.var 73) ∧
    ∀ r ∈ [Reg64.rsp, .rbp, .r14, .rbx], wZ2.S0.reg r = some (.reg r) := by
  decide +kernel

theorem wZL_leaves : ∃ c, run code (jumpTable code) [zlAt, zlOut] zlAt zLT.S =
    some [⟨[(c, true)], wZL.S0, .at zlAt⟩, ⟨[(c, false)], wZL.S0, .at zlOut⟩] ∧
    c = .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61) := by
  exact ⟨_, wZL, rfl⟩

theorem wZL_bytes : ∀ i < 64, findWrite 0 i wZL.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8) := by
  decide +kernel

theorem wZL_regs : wZL.S0.reg .rcx = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → wZL.S0.reg r = zLT.S.reg r := by
  decide +kernel

theorem wZL_within : writesWithin wZL.S0 [(0, 0, 64)] = true := by decide +kernel

theorem zLT_some : ∀ r ∈ allRegs, (zLT.S.reg r).isSome = true := by decide +kernel

theorem wZ3_leaf : run code (jumpTable code) [] zlOut z3T.S =
    some [⟨[], wZ3.S0, .call "memcpy" z2Ret⟩] := wZ3

theorem wZ3_regs : wZ3.S0.reg .rdi = some (.bin .add .W64 (.load 0 56 8) zoS) ∧
    wZ3.S0.reg .rsi = some (.bin .add .W64 (.load 0 48 8) zoS) ∧
    wZ3.S0.reg .rdx = some (.bin .and .W32 (.var 75) (.lit 63)) ∧
    wZ3.S0.reg .rbx = some (.load 0 48 8) ∧ wZ3.S0.reg .r15 = some (.load 0 56 8) ∧
    wZ3.S0.reg .rsp = some (.ptr 0 0) ∧ wZ3.S0.reg .rbp = some (.reg .rbp) ∧
    wZ3.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- **The aligned destination**: `zaS` is `D + hOf D`, when `D`'s bytes do not wrap. -/
theorem eval_zaS {D : BitVec 64} (hd : zdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    zaS.eval env = D + BitVec.ofNat 64 (hOf D.toNat) := by
  simp only [zaS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hd]
  apply BitVec.eq_of_toNat_eq
  have h1 : (D + 63#64).toNat = D.toNat + 63 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have h2 := and_m64 (D + 63#64)
  rw [h1, hOf_eq] at h2
  rw [h2, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := hOf_lt D.toNat
  simp only [Width.bits]
  omega

/-- **The distance**: `zhS` is `hOf D`. -/
theorem eval_zhS {D : BitVec 64} (hd : zdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    zhS.eval env = BitVec.ofNat 64 (hOf D.toNat) := by
  simp only [zhS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show Sym.eval env zaS = _ from eval_zaS hd hnw, show Sym.eval env zdS = D from hd,
    BitVec.add_comm D, BitVec.add_sub_cancel]

/-- **`102400 - h`**: `ztS`. -/
theorem eval_ztS {D : BitVec 64} (hd : zdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    ztS.eval env = BitVec.ofNat 64 (102400 - hOf D.toNat) := by
  simp only [ztS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show Sym.eval env zhS = _ from eval_zhS hd hnw]
  apply BitVec.eq_of_toNat_eq
  have := hOf_lt D.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits] at *
  omega

/-- **The loop's bound**: `zbS` is `rbOf h`. -/
theorem eval_zbS {D : BitVec 64} (hd : zdS.eval env = D) (hnw : D.toNat + 102400 ≤ 2 ^ 64) :
    zbS.eval env = BitVec.ofNat 64 (rbOf (hOf D.toNat)) := by
  simp only [zbS, Sym.eval, BinOp.apply, UnOp.apply, low_ext]
  rw [show (ztS.eval env) = _ from eval_ztS hd hnw]
  have hh := hOf_lt D.toNat
  apply BitVec.eq_of_toNat_eq
  rw [Sym.ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hl : Sym.low .W32 (BitVec.ofNat 64 (102400 - hOf D.toNat)) =
      BitVec.ofNat 32 (102400 - hOf D.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have hm : Sym.low .W32 (BitVec.ofNat 64 106432) = 106432#32 := by decide
  rw [hl, hm, and_106432 _ hh]
  unfold rbOf
  omega

end

end

end ProverAsm.Witness.X64.Tramp.Fc
