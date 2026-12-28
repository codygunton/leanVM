module

public import ProverAsm.Layout.X64.Build.S3.Loop
public import ProverAsm.Layout.X64.Build.S3.PadCuts
public import ProverAsm.Commit.X64.Keep.PlanArith

/-!
# The rows' numbers at S3's end (x86-64)

`rows_eval`: for `n` rows, the rounded rows are `2 ^ nStepsLog n` (the model's), with their blocks and their log.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

public section

/-- `nStepsLog` as the code computes it. -/
theorem nStepsLog_val {n : Nat} (hn : n ≤ 2 ^ 57) : nStepsLog n = Nat.log2 (max n 512 - 1) + 1 ∧ 9 ≤ nStepsLog n ∧
    nStepsLog n ≤ 57 ∧ n ≤ 2 ^ nStepsLog n := by
  have h1 : nStepsLog n = Nat.log2 (max n 512 - 1) + 1 := by
    unfold nStepsLog LeanVM.log2Ceil LeanVM.bitLength
    rw [show (2 : Nat) ^ keccakMinStepsLog = 512 by decide]
    have e : (if n < 512 then 512 else n) = max n 512 := by split <;> omega
    rw [e, ite_eq_right (by omega)]
  have h0 : max n 512 - 1 ≠ 0 := by omega
  have h2 := (Nat.log2_eq_iff h0).1 rfl
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]
    have : ¬ Nat.log2 (max n 512 - 1) < 8 := fun hc ↦ by
      have := (Nat.log2_lt h0).1 hc
      omega
    omega
  · rw [h1]
    have := (Nat.log2_lt h0).2 (show max n 512 - 1 < 2 ^ 57 by omega)
    omega
  · rw [h1]
    omega

section
variable [Kraken.Labels] {E : Env} {n l : Nat}

/-- **The rows' numbers.** -/
theorem rows_eval (h : E.vars 29 = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 57) (hl : nStepsLog n = l) :
    clzR.eval E = BitVec.ofNat 64 (64 - l) ∧ logR.eval E = BitVec.ofNat 64 l ∧ rowsR.eval E = BitVec.ofNat 64 (2 ^ l) ∧
      blkR.eval E = BitVec.ofNat 64 (2 ^ l / 512) ∧ nBlk.eval E = BitVec.ofNat 64 ((n + 511) / 512) ∧
      (Sym.bin .shl .W64 (.lit 50) (.un .neg .W64 clzR)).eval E = BitVec.ofNat 64 (50 * 2 ^ l) := by
  obtain ⟨h1, h2, h3, h4⟩ := nStepsLog_val hn
  rw [hl] at h1 h2 h3 h4
  have hm : mR.eval E = BitVec.ofNat 64 (max n 512 - 1) := by
    show BinOp.apply .sub .W64 (if (!CmpOp.apply .ult .W64 (E.vars 29) (BitVec.ofNat 64 513)) = true then E.vars 29 else
        BitVec.ofNat 64 512)
      (BitVec.ofNat 64 1) = _
    rw [h, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by omega)]
    have e : (if (!decide (n < 513)) = true then BitVec.ofNat 64 n else BitVec.ofNat 64 512) = BitVec.ofNat 64
        (max n 512) := by
      by_cases hc : n < 513
      · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show max n 512 = 512 by omega]
      · simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
        rw [show max n 512 = n by omega]
    rw [e, ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega)]
  have hlt : max n 512 - 1 < 2 ^ 64 := by omega
  have hc : clzR.eval E = BitVec.ofNat 64 (64 - l) := by
    show UnOp.apply .clz .W64 (mR.eval E) = _
    rw [hm]
    have hne : BitVec.ofNat 64 (max n 512 - 1) ≠ 0#64 := fun hz ↦ by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this
      omega
    have hz := ProverAsm.Commit.X64.Keep.clz_toNat hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hz
    simp only [UnOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [hz, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hlg : logR.eval E = BitVec.ofNat 64 l := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (clzR.eval E) = _
    rw [hc, ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega)]
    congr 1
    omega
  have key : ∀ l : Fin 58, 9 ≤ l.val → BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 l.val) =
      BitVec.ofNat 64 (2 ^ l.val) ∧
      BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ l.val)) (BitVec.ofNat 64 9) = BitVec.ofNat 64 (2 ^ l.val / 512) ∧
      BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (UnOp.apply .neg .W64 (BitVec.ofNat 64 (64 - l.val))) = BitVec.ofNat 64
          (50 * 2 ^ l.val) := by
    decide +kernel
  obtain ⟨k1, k2, k3⟩ := key ⟨l, by omega⟩ h2
  have hr : rowsR.eval E = BitVec.ofNat 64 (2 ^ l) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (logR.eval E) = _
    rw [hlg]
    exact k1
  refine ⟨hc, hlg, hr, ?_, ?_, ?_⟩
  · show BinOp.apply .shr .W64 (rowsR.eval E) (BitVec.ofNat 64 9) = _
    rw [hr]
    exact k2
  · show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (E.vars 29) (BitVec.ofNat 64 511)) (BitVec.ofNat 64 9) = _
    rw [h, ProverAsm.Commit.X64.Keep.add_nat]
    have hs : shiftCount .W64 (BitVec.ofNat 64 9) = 9 := by decide
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (n + 511) >>> 9).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [Width.bits]
    omega
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (UnOp.apply .neg .W64 (clzR.eval E)) = _
    rw [hc]
    exact k3

/-- A `not (x == y)` that is false: the values are equal. -/
theorem eq_of_cond {lf : Leaf} {x y : Sym} (hc : AllOf (fun p : SBool × Bool ↦ p.1.eval E = p.2) lf.conds)
    (h : lf.conds.contains (.not (.cmp .eq .W64 x y), false) = true) : x.eval E = y.eval E := by
  have := mem_of_allOf hc (List.contains_iff_mem.1 h)
  have : (!CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = false := this
  simpa [CmpOp.apply] using this

end

end

end ProverAsm.Layout.X64.Build.S3
