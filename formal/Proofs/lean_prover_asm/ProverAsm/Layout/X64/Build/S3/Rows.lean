module

public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S3.PadCuts
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Layout.X64.Build.S3.Loop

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

/-- `ja`'s condition. -/
theorem gtC_eval {x y : Sym} (h : (gtC x y).eval E = true) : (y.eval E).toNat < (x.eval E).toNat := by
  have : (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E) && !CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = true := h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, Width.bits] at this
  have h2 : (x.eval E).toNat ≠ (y.eval E).toNat := fun e ↦ this.2 (BitVec.eq_of_toNat_eq e)
  omega

omit [Kraken.Labels] in
/-- The slots' count: `6 + l`, for a count's register that holds `6` in its low byte. -/
theorem slots_count : ∀ l < 58, 9 ≤ l →
    shiftCount .W64 (BinOp.apply .merge .W8 (BitVec.ofNat 64 6) (BinOp.apply .sub .W8 (BitVec.ofNat 64 6)
      (BitVec.ofNat 64 (64 - l)))) = l + 6 ∧
    shiftCount .W64 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (BitVec.ofNat 64 25600) (BitVec.ofNat 64 6))
      (BinOp.apply .sub .W8 (BinOp.apply .merge .W8 (BitVec.ofNat 64 25600) (BitVec.ofNat 64 6))
        (BitVec.ofNat 64 (64 - l)))) = l + 6 := by
  decide +kernel

/-- **The states fit in the slots**: `50` lanes a row, `64` slots. -/
theorem states_fit (h93 : E.vars 93 = BitVec.ofNat 64 l) (h9 : 9 ≤ l) (hl : l ≤ 57) {x c : Sym}
    (hx : x.eval E = BitVec.ofNat 64 6 ∨ x.eval E = BinOp.apply .merge .W8 (BitVec.ofNat 64 25600) (BitVec.ofNat 64 6))
    (hc : c.eval E = BitVec.ofNat 64 (64 - l))
    (h : (gtC (.bin .shl .W64 (.lit 50) (.var 93)) (slotsS x c)).eval E = true) : False := by
  have h1 := gtC_eval h
  have p57 : 2 ^ l ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) hl
  have hs : shiftCount .W64 (BinOp.apply .merge .W8 (x.eval E) (BinOp.apply .sub .W8 (x.eval E) (c.eval E))) =
      l + 6 := by
    rw [hc]
    obtain ⟨k1, k2⟩ := slots_count l (by omega) h9
    rcases hx with hx | hx <;> rw [hx]
    · exact k1
    · exact k2
  have e2 : ((slotsS x c).eval E).toNat = 64 * 2 ^ l := by
    show (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .merge .W8 (x.eval E)
      (BinOp.apply .sub .W8 (x.eval E) (c.eval E)))).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64] at hs ⊢
    rw [hs, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_add,
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.one_mul, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [fifty_eval h93 (by omega), e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  omega

omit [Kraken.Labels] in
theorem ofNat_lt {x y : Nat} (hx : x < 2 ^ 64) (h : (BitVec.ofNat 64 y).toNat < (BitVec.ofNat 64 x).toNat)
    (hy : y < 2 ^ 64) :
    y < x := by
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

/-- **No panic from 1829**: the rows are at most the rounded rows and the states fit in the slots. -/
theorem panicQ_dead {cs : List (SBool × Bool)} (h9 : 9 ≤ l) (h57 : l ≤ 57) (hle : n ≤ 2 ^ l)
    (h93 : E.vars 93 = BitVec.ofNat 64 l) (h29 : E.vars 29 = BitVec.ofNat 64 n)
      (h212 : E.vars 212 = BitVec.ofNat 64 (2 ^ l))
    (h215 : E.vars 215 = BitVec.ofNat 64 (64 - l)) (h208 : E.vars 208 = BitVec.ofNat 64 25600)
    (hc : AllOf (fun p : SBool × Bool ↦ p.1.eval E = p.2) cs) (h : panicQ cs = true) : False := by
  have p57 : 2 ^ l ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) h57
  unfold panicQ at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := gtC_eval (mem_of_allOf hc (List.contains_iff_mem.1 h))
    rw [show (Sym.var 29).eval E = E.vars 29 from rfl, show (Sym.var 212).eval E = E.vars 212 from rfl, h29,
      h212] at this
    have := ofNat_lt (by omega) this (by omega)
    omega
  · refine states_fit (x := .bin .merge .W8 (.var 208) (.lit 6)) (c := .var 215) h93 h9 h57 (.inr ?_) h215
      (mem_of_allOf hc (List.contains_iff_mem.1 h))
    rw [← h208]
    rfl

/-- **No panic from 1790**: the `Blocks` are the execution's rows, the states' length is the rounded rows', and both
fit. -/
theorem panicP_dead {cs : List (SBool × Bool)} (hn : n ≤ 2 ^ 57) (h29 : E.vars 29 = BitVec.ofNat 64 n)
    (h93 : E.vars 93 = BitVec.ofNat 64 (nStepsLog n)) (h240 : (Sym.load 1 240 8).eval E = BitVec.ofNat 64 n)
    (hc : AllOf (fun p : SBool × Bool ↦ p.1.eval E = p.2) cs) (h : panicP cs = true) : False := by
  obtain ⟨-, h9, h57, hle⟩ := nStepsLog_val hn
  obtain ⟨e1, -, e3, -, -, e6⟩ := rows_eval h29 hn rfl
  have p57 : 2 ^ nStepsLog n ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) h57
  have ne : ∀ {x y : Sym}, x.eval E = y.eval E → (SBool.not (.cmp .eq .W64 x y)).eval E = true → False := fun e hx ↦ by
    have : (!CmpOp.apply .eq .W64 (Sym.eval E _) (Sym.eval E _)) = true := hx
    rw [e] at this
    simp [CmpOp.apply] at this
  unfold panicP at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact ne (x := .var 29) (y := .load 1 240 8) (h29.trans h240.symm) (mem_of_allOf hc (List.contains_iff_mem.1 h))
  · exact ne (x := .bin .shl .W64 (.lit 50) (.var 93)) (y := .bin .shl .W64 (.lit 50) (.un .neg .W64 clzR))
      ((fifty_eval h93 (by omega)).trans e6.symm) (mem_of_allOf hc (List.contains_iff_mem.1 h))
  · have := gtC_eval (mem_of_allOf hc (List.contains_iff_mem.1 h))
    rw [show (Sym.var 29).eval E = E.vars 29 from rfl, h29, e3] at this
    have := ofNat_lt (by omega) this (by omega)
    omega
  · exact states_fit (x := .lit 6) (c := clzR) h93 h9 h57 (.inl rfl) e1 (mem_of_allOf hc (List.contains_iff_mem.1 h))

/-- A `not (x == y)` that is false: the values are equal. -/
theorem eq_of_cond {lf : Leaf} {x y : Sym} (hc : AllOf (fun p : SBool × Bool ↦ p.1.eval E = p.2) lf.conds)
    (h : lf.conds.contains (.not (.cmp .eq .W64 x y), false) = true) : x.eval E = y.eval E := by
  have := mem_of_allOf hc (List.contains_iff_mem.1 h)
  have : (!CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = false := this
  simpa [CmpOp.apply] using this

end

end

end ProverAsm.Layout.X64.Build.S3
