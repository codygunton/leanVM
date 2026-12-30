module

public import ProverX64V3Clmul.Shim.DecodeOp.Arms
public import ProverX64V3Clmul.Shim.DecodeOp.Kept.Leaf
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public meta import ProverX64V3Clmul.Shim.DecodeOp.Arms
import all ProverX64V3Clmul.Shim.DecodeOp.Arms

/-!
# `decode_op`'s arms but `KECCAK`, with no new data memory
-/

namespace ProverX64V3Clmul.Shim.DecodeOp.Kept

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput)

set_option Elab.async false

public section

set_option hygiene false in
/-- A leaf of an arm: its end, its conditions in the record's words, the `decodeOp` branch the
other cannot be, an error leaf's result. Leaves the success leaf's op. -/
local macro "arm_leaf" dec:term : tactic => `(tactic| (
  rintro s1 ⟨hm, hc, hpc⟩
  refine .done _ (exit_final h rfl rfl hA hnn hm hpc (by heavy_decide) ?_)
  simp (disch := decide) only [CondsOk, AllOf, eval_not, eval_and, eval_eq0, toNat_shr32, eval_or,
    eval_ult _ _ (show 3 < 2 ^ 64 by decide), toNat_rec h rfl rfl hA, or_shr_zero, Nat.reduceDiv,
    Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    and_true] at hc
  rw [$dec _ h0]
  split_ifs with hg <;> simp only [zeroFrom4, zeroFrom5] at hg
  all_goals first
    | (exfalso; omega)
    | exact err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) rfl
    | skip))

variable [Host] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {s : MachineState}

/-- **The `XOR` arm**: the record's tag `0`. -/
theorem xor_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 0)
    (hA : At2 k m0 frameSize NoOut NoH (arm 14) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wXor ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_xor
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

/-- **The `MUL` arm**: the record's tag `1`. -/
theorem mul_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 1)
    (hA : At2 k m0 frameSize NoOut NoH (arm 78) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wMul ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_mul
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

/-- **The `JUMP` arm**: the record's tag `4`. -/
theorem jump_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 4)
    (hA : At2 k m0 frameSize NoOut NoH (arm 30) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wJump ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_jump
  obtain ⟨h1, h2, h3, -⟩ := hg
  exact ⟨tag_find hm (base1 rfl hA.fixed _ _) (by decide) (by heavy_decide),
    offs3 hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩

/-- **The `SET` arm**: the record's tag `2`; the limbs copied as 64-bit words. -/
theorem set_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 2)
    (hA : At2 k m0 frameSize NoOut NoH (arm 44) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wSet ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_set
  obtain ⟨h1, -⟩ := hg
  have hb : ((arm 44).envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_, ?_, ?_, ?_⟩
  · rw [u32_find hm hb (o := 4) (v := .un .trunc .W32 (.load 2 8 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32,
      toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide), Nat.reduceDiv]
    omega
  · rw [u64_find hm hb (o := 8) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 16 8))
      (.bin .shl .W64 (.bin .shr .W64 (.load 2 16 8) (.lit 32)) (.lit 32))) (by decide) (by heavy_decide),
      eval_split_join, toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide), eOf_c0 _ _ _ (w_lt _ _)]
  · rw [u64_find hm hb (o := 16) (v := .load 2 24 8) (by decide) (by heavy_decide),
      toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide), eOf_c1 _ _ _ (w_lt _ _)]
  · rw [u64_find hm hb (o := 24) (v := .bin .or .W64
      (.bin .shl .W64 (.bin .shr .W64 (.load 2 32 8) (.lit 32)) (.lit 32)) (.un .trunc .W32 (.load 2 32 8)))
      (by decide) (by heavy_decide), eval_split_join', toNat_rec h rfl rfl hA (o := 32) (by decide) (by decide),
      eOf_c2 _ _ _ (w_lt _ _)]

/-- **The `DEREF` arm**: the record's tag `3`, the mode word below `3` its byte `1`. -/
theorem deref_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 3)
    (hA : At2 k m0 frameSize NoOut NoH (arm 59) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  refine At2.walk hp hA wDeref ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals arm_leaf decodeOp_deref
  obtain ⟨h1, h2, h3, h4, -⟩ := hg
  have hb : ((arm 59).envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_,
    offs3 hm hb (by heavy_decide) (by heavy_decide) (by heavy_decide)
      (toNat_rec h rfl rfl hA (o := 8) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 16) (by decide) (by decide))
      (toNat_rec h rfl rfl hA (o := 24) (by decide) (by decide)) h1 h2 h3⟩
  rw [byteAt_find hm hb (o := 1) (v := .un .trunc .W8 (.load 2 32 8)) (t := 0) (by decide)
    (by heavy_decide), byteOf0, toNat_trunc8, toNat_rec h rfl rfl hA (o := 32) (by decide) (by decide)]
  simp only [Nat.reduceDiv]
  rw [derefIdx_modeOf h4]
  omega

end

end ProverX64V3Clmul.Shim.DecodeOp.Kept
