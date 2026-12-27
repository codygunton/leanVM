module

public import ProverX64V3Clmul.Ntt.Transform.MdWalks
import ProverX64V3Clmul.Ntt.Transform.GaVals
import ProverX64V3Clmul.Ntt.Transform.GaWords
import ProverX64V3Clmul.Ntt.Transform.ShiftNat
import ProverAsm.Heavy

/-!
# `transform`: the numbers of the deep pass's setup (842 to 1021)

- `fuse_byte`, `sink_eval`, `defer_byte`: with `0 < deep_start < log_d` the deep pass has the sink and defers; with
  `log_d ≤ deep_start` it has no sink and the flag is `0`.
- `lt_eval`: `log_task`. `chunk_eval`: a task's words. `first_eval`: the window's first task.
- `ceil_eval`: the task count, when the remainder is `0`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.Keep (ult_nat sub_nat)

set_option Elab.async false

public section

/-! ## Low bytes -/

theorem low8_toNat (x : BitVec 64) : (low .W8 x).toNat = x.toNat % 256 := by
  simp [low, Width.bits]

theorem merge_byte (x y : BitVec 64) : (BinOp.apply .merge .W8 x y).toNat % 256 = y.toNat % 256 := by
  show (x.replaceLow (low .W8 y)).toNat % 256 = _
  exact (replaceLow8 x (low .W8 y)).trans (low8_toNat y)

theorem and_byte (x y : BitVec 64) :
    (BinOp.apply .and .W8 x y).toNat % 256 = (x.toNat % 256) &&& (y.toNat % 256) := by
  have hl : (x.toNat % 256) &&& (y.toNat % 256) < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  have e : (BinOp.apply .and .W8 x y).toNat = (x.toNat % 256) &&& (y.toNat % 256) := by
    show ((low .W8 x &&& low .W8 y).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, low8_toNat, low8_toNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))
  rw [e, Nat.mod_eq_of_lt hl]

theorem eq_byte (x y : BitVec 64) : CmpOp.apply .eq .W8 x y = decide (x.toNat % 256 = y.toNat % 256) := by
  rw [Bool.eq_iff_iff]
  simp only [CmpOp.apply, beq_iff_eq, decide_eq_true_eq]
  rw [← BitVec.toNat_inj, low8_toNat, low8_toNat]

/-! ## Shifts -/

theorem mask63 : ∀ m < 64, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 m)) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 m := by
  decide +kernel

section
variable [Kraken.Labels] {E : Env}

/-! ## The sink and the defer flag -/

theorem pos_byte : (dsPosS.eval E).toNat % 256 = if (E.vars 26).toNat = 0 then 0 else 1 := by
  show (BinOp.apply .merge .W8 (E.regs .rcx) (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 26) (E.vars 26))
    (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat % 256 = _
  rw [merge_byte, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq]
  by_cases h : E.vars 26 = BitVec.ofNat 64 0
  · simp [h]
  · have h' : (E.vars 26).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, h']

theorem lt_byte : (dsLtS.eval E).toNat % 256 = if (E.vars 26).toNat < (E.vars 21).toNat then 1 else 0 := by
  show (BinOp.apply .merge .W8 (E.regs .rax) (if SBool.eval E (.and (.not (.cmp .ult .W64 (.var 21) (.var 26)))
    (.not (.cmp .eq .W64 (.var 21) (.var 26)))) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat % 256 = _
  rw [merge_byte, gt_eval]
  show (if decide ((E.vars 26).toNat < (E.vars 21).toNat) = true then BitVec.ofNat 64 1 else
    BitVec.ofNat 64 0).toNat % 256 = _
  by_cases h : (E.vars 26).toNat < (E.vars 21).toNat
  · simp [h]
  · simp [h]

/-- The deep pass fuses rows. -/
theorem fuse_byte : (fuseS.eval E).toNat % 256 =
    if 0 < (E.vars 26).toNat ∧ (E.vars 26).toNat < (E.vars 21).toNat then 1 else 0 := by
  show (BinOp.apply .and .W8 (dsPosS.eval E) (dsLtS.eval E)).toNat % 256 = _
  rw [and_byte, pos_byte, lt_byte]
  by_cases h0 : (E.vars 26).toNat = 0
  · simp [h0]
  · by_cases h : (E.vars 26).toNat < (E.vars 21).toNat
    · simp [h0, h, Nat.pos_of_ne_zero h0]
    · simp [h0, h]

/-- The deep pass's sink, when it fuses rows. -/
theorem sink_eval (h0 : 0 < (E.vars 26).toNat) (h : (E.vars 26).toNat < (E.vars 21).toNat) :
    sinkS.eval E = E.vars 9 := by
  have hf := fuse_byte (E := E)
  rw [ite_eq_left ⟨h0, h⟩] at hf
  show (if (!CmpOp.apply .eq .W8 (fuseS.eval E) (BitVec.ofNat 64 0)) = true then E.vars 9 else BitVec.ofNat 64 0) = _
  rw [eq_byte, hf]
  rfl

/-- The defer flag: the deep pass fuses rows. -/
theorem defer_byte : (deferS.eval E).toNat % 256 =
    if 0 < (E.vars 26).toNat ∧ (E.vars 26).toNat < (E.vars 21).toNat then 1 else 0 := by
  show (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (E.vars 21) (BitVec.ofNat 64 1))
    (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (E.vars 21) (BitVec.ofNat 64 1))
      (BinOp.apply .merge .W8 (dsPosS.eval E) (fuseS.eval E)))).toNat % 256 = _
  rw [merge_byte, and_byte, merge_byte, merge_byte, fuse_byte]
  split <;> rfl

/-! ## The task -/

variable {N ds par mg n : Nat}

/-- **`log_task`** (ghost `89`). -/
theorem ltS_eval (v21 : E.vars 21 = BitVec.ofNat 64 N) (v27 : E.vars 27 = BitVec.ofNat 64 mg)
    (v85 : E.vars 85 = BitVec.ofNat 64 (N - ds)) (v86 : E.vars 86 = BitVec.ofNat 64 par) (hN : N ≤ 63)
    (hp : par ≤ N) (hg : mg < 2 ^ 64) :
    ltS.eval E = BitVec.ofNat 64 (max (N - ds) (min mg (N - par))) := by
  have hr : restS1.eval E = BitVec.ofNat 64 (N - par) := by
    show BinOp.apply .sub .W64 (E.vars 21) (E.vars 86) = _
    rw [v21, v86]
    exact sub_nat hp (by omega)
  have hc : capS.eval E = BitVec.ofNat 64 (min mg (N - par)) := by
    show (if (!CmpOp.apply .ult .W64 (restS1.eval E) (E.vars 27)) = true then E.vars 27 else restS1.eval E) = _
    rw [hr, v27, ult_nat (by omega) hg]
    by_cases h : N - par < mg
    · simp [h, Nat.min_eq_right (Nat.le_of_lt h)]
    · simp [h, Nat.min_eq_left (Nat.le_of_not_lt h)]
  show (if SBool.eval E (.or (.cmp .ult .W64 capS (.var 85)) (.cmp .eq .W64 capS (.var 85))) = true then E.vars 85
    else capS.eval E) = _
  rw [le_eval]
  show (if decide ((capS.eval E).toNat ≤ (E.vars 85).toNat) = true then E.vars 85 else capS.eval E) = _
  rw [hc, v85, toNat_lit (by omega), toNat_lit (by omega)]
  by_cases h : min mg (N - par) ≤ N - ds
  · rw [ite_eq_left (decide_eq_true h), Nat.max_eq_left h]
  · rw [ite_eq_right (by simpa using h), Nat.max_eq_right (Nat.le_of_not_le h)]

variable {lt : Nat}

theorem ltSh_eval (h : ltS.eval E = BitVec.ofNat 64 lt) (hl : lt ≤ 63) : ltShS.eval E = BitVec.ofNat 64 lt := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (ltS.eval E)) (BitVec.ofNat 64 63) = _
  rw [h]
  exact mask63 lt (by omega)

/-- **A task's words** (ghost `90`). -/
theorem chunk_eval (h : ltS.eval E = BitVec.ofNat 64 lt) (hl : lt ≤ 63) (v29 : E.vars 29 = BitVec.ofNat 64 n)
    (hn : n * 2 ^ lt < 2 ^ 64) : mdChunkS.eval E = BitVec.ofNat 64 (n * 2 ^ lt) := by
  show BinOp.apply .shl .W64 (E.vars 29) (ltShS.eval E) = _
  rw [ltSh_eval h hl, v29]
  exact shl_nat (by omega) hn

/-- **The task count** (ghost `88`), the division exact. -/
theorem ceil_eval {q r : Sym} {t : Nat} (hq : q.eval E = BitVec.ofNat 64 t) (hr : r.eval E = BitVec.ofNat 64 0) :
    (ceilS q r).eval E = BitVec.ofNat 64 t := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (q.eval E) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.apply .ult .W64 (r.eval E) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hq, hr, show CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true by decide +kernel,
    ite_eq_left rfl]
  simp only [BinOp.apply, low_W64, ext_W64]
  show BitVec.ofNat 64 t - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = BitVec.ofNat 64 t
  bv_omega

end

end

#guard_axioms ltS_eval
#guard_axioms sink_eval
#guard_axioms defer_byte
#guard_axioms ceil_eval

end ProverX64V3Clmul.Ntt.Transform
