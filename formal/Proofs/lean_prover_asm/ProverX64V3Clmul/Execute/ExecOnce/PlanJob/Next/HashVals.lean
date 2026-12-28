module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Leaves

/-!
# `next` (x86-64): the name's hash on numbers

- `foldK_eval`: `Fold`'s 128-bit product, its halves xored. `step_eval`, `step2_eval`: the walks' steps are `foldStep`.
- `hashAcc_succ`: a byte more. `hashAcc_full`: the hash of the whole name.
- The measure of the hash's edges.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

theorem foldStep_lt (h x : Nat) : foldStep h x < 2 ^ 64 := by
  unfold foldStep
  have hm := Nat.mod_lt (h ^^^ x) (show 0 < 2 ^ 64 by decide)
  refine Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul ?_)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (by decide)) (Nat.mul_le_mul_left _ (by decide))

theorem hashAcc_lt (s : String) : ∀ k, hashAcc s k < 2 ^ 64 := by
  intro k
  unfold hashAcc
  rcases List.eq_nil_or_concat (s.toUTF8.toList.take k) with h | ⟨l, b, h⟩
  · rw [h]; decide
  · rw [h, List.concat_eq_append, List.foldl_append]
    exact foldStep_lt _ _

theorem hashAcc_succ {s : String} {k : Nat} (hk : k < s.toUTF8.toList.length) :
    hashAcc s (k + 1) = foldStep (hashAcc s k) (s.toUTF8.toList[k]).toNat := by
  unfold hashAcc
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  rfl

theorem hashAcc_full (s : String) : strFoldHash s = foldStep (hashAcc s s.utf8ByteSize) 0xff := by
  unfold strFoldHash hashAcc
  rw [show s.toUTF8.toList.take s.utf8ByteSize = s.toUTF8.toList from
    List.take_of_length_le (Nat.le_of_eq (ProverAsm.Model.Shim.length_toUTF8_toList s))]

theorem and_even {n : Nat} :
    BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551614) = BitVec.ofNat 64 (n / 2 * 2 - 0) := by
  simp only [BinOp.apply, low_W64, ext_W64, Nat.sub_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  replace hi : i < 64 := hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  have e : (18446744073709551614 : Nat) = (2 ^ 63 - 1) * 2 := by decide
  rw [e]
  cases i with
  | zero => simp [Nat.testBit_zero, Nat.mul_mod_left]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_div_cancel _ (by decide),
      Nat.testBit_two_pow_sub_one]
    simp [show i < 63 by omega]
    exact fun h _ ↦ h

section
variable [Kraken.Labels] {E : Env}

/-- **`Fold`'s product**: its halves xored. -/
theorem foldK_eval {x : Sym} {n : Nat} (hx : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .xor .W64 (.bin .mulhi .W64 foldK x) (.bin .mul .W64 foldK x)).eval E =
      BitVec.ofNat 64 ((n * 0x9e3779b97f4a7c15) % 2 ^ 64 ^^^ (n * 0x9e3779b97f4a7c15) / 2 ^ 64) := by
  simp only [Sym.eval, hx, foldK]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  have hh : (n * 0x9e3779b97f4a7c15) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (by decide)) (Nat.mul_le_mul_left _ (by decide)))
  have hmh : BitVec.ofInt 64 (((BitVec.ofNat 64 11400714819323198485).unsigned * (BitVec.ofNat 64 n).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 ((n * 0x9e3779b97f4a7c15) / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow, BitVec.ofInt_natCast, Nat.mul_comm]
  rw [hmh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) hh), Nat.xor_comm,
    Nat.mul_comm]
  rfl

theorem xor_eval {a b : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) :
    (Sym.bin .xor .W64 a b).eval E = BitVec.ofNat 64 (m ^^^ n) := by
  simp only [Sym.eval, ha, hb, BinOp.apply, low_W64, ext_W64]
  exact (BitVec.ofNat_xor ..).symm

theorem zext_eval {b : Sym} {B : Nat} (hb : b.eval E = BitVec.ofNat 64 B) (hB : B < 256) :
    (Sym.un (.zext .W8) .W32 b).eval E = BitVec.ofNat 64 B := by
  simp only [Sym.eval, hb, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- A step on a byte. -/
theorem step_eval {h b : Sym} {H B : Nat} (hh : h.eval E = BitVec.ofNat 64 H) (hH : H < 2 ^ 64) (hb : b.eval E = BitVec.ofNat 64 B)
    (hB : B < 256) : (stepT h b).eval E = BitVec.ofNat 64 (foldStep H B) := by
  have hx : B ^^^ H < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) hH
  unfold stepT foldStep
  simp only
  rw [foldK_eval (xor_eval (zext_eval hb hB) hh) hx, Nat.xor_comm H B, Nat.mod_eq_of_lt hx]

/-- Two steps. -/
theorem step2_eval {h b0 b1 : Sym} {H B0 B1 : Nat} (hh : h.eval E = BitVec.ofNat 64 H) (hH : H < 2 ^ 64)
    (h0 : b0.eval E = BitVec.ofNat 64 B0) (hB0 : B0 < 256) (h1 : b1.eval E = BitVec.ofNat 64 B1) (hB1 : B1 < 256) :
    (step2T h b0 b1).eval E = BitVec.ofNat 64 (foldStep (foldStep H B0) B1) := by
  have hs := step_eval hh hH h0 hB0
  have hl := foldStep_lt H B0
  have hx : B1 ^^^ foldStep H B0 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) hl
  unfold step2T
  simp only
  rw [foldK_eval (n := B1 ^^^ foldStep H B0) ?_ hx]
  · rw [foldStep.eq_def (foldStep H B0) B1]
    simp only
    rw [Nat.xor_comm (foldStep H B0) B1, Nat.mod_eq_of_lt hx]
  · have hz := zext_eval h1 hB1
    unfold stepT at hs
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at hs hz ⊢
    rw [BitVec.ofNat_xor, ← hs, ← hz, BitVec.xor_assoc]
    congr 1
    rw [BitVec.xor_comm]

/-- **The hash** of the last input. -/
theorem hash_eval {s : String} {x : Sym} (hx : x.eval E = BitVec.ofNat 64 (hashAcc s s.utf8ByteSize ^^^ 0xff)) :
    (Sym.bin .xor .W64 (.bin .mulhi .W64 foldK x) (.bin .mul .W64 foldK x)).eval E = BitVec.ofNat 64 (strFoldHash s) := by
  have hl : hashAcc s s.utf8ByteSize ^^^ 0xff < 2 ^ 64 := Nat.xor_lt_two_pow (hashAcc_lt _ _) (by decide)
  rw [foldK_eval hx hl, hashAcc_full, foldStep]
  rw [Nat.mod_eq_of_lt hl]

end

/-! ## The measure -/

section
variable {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem μ_empty : μ 7 g' d' < μ 4 g d := by unfold μ; simp only [T]; omega

theorem μ_bytes : μ 5 g' d' < μ 4 g d := by
  have := (g' 35).isLt
  unfold μ; simp only [T]; omega

theorem μ_one : μ 6 g' d' < μ 4 g d := by unfold μ; simp only [T]; omega

theorem μ_loop (h : (g' 35).toNat < (g 35).toNat) : μ 5 g' d' < μ 5 g d := by unfold μ; simp only [T]; omega

theorem μ_done : μ 7 g' d' < μ 5 g d := by unfold μ; simp only [T]; omega

theorem μ_odd : μ 6 g' d' < μ 5 g d := by unfold μ; simp only [T]; omega

theorem μ_last : μ 7 g' d' < μ 6 g d := by unfold μ; simp only [T]; omega

theorem grpW_lt (g : Nat → BitVec 64) : grpW g ≤ 2 ^ 84 := by unfold grpW; omega

theorem μ_probe : μ 8 g' d' < μ 7 g d ∧ μ 9 g' d' < μ 7 g d := by
  have := grpW_lt g'
  unfold μ; simp only [T]; omega

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
