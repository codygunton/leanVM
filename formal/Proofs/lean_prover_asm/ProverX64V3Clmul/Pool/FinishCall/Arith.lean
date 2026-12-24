module

public import ProverX64V3Clmul.Pool.FinishCall.States
public import ProverX64V3Clmul.Pool.FillEq.Head

/-!
# `finish`'s chunk width and task count (x86-64)

`segments::finish` splits the `L` outputs into chunks of `w = min (max L 1) (max q 64)` outputs,
`q = ⌈L / 32·T⌉` for `T` threads, and dispatches `⌈L / w⌉` tasks. The values of the head's symbolic
terms (`States`) on numbers.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.FillEq (cnt_apply)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat)

@[expose] public section

/-- The chunks' count per thread's share: `⌈L / 32·T⌉`. -/
def chunkQ (L T : Nat) : Nat := (L + 32 * T - 1) / (32 * T)

/-- **The chunk width**: `min (max L 1) (max q 64)`. -/
def chunkW (L T : Nat) : Nat := min (max L 1) (max (chunkQ L T) 64)

end

public section

theorem chunkW_pos (L T : Nat) : 0 < chunkW L T := by
  unfold chunkW; omega

theorem chunkW_le (L T : Nat) : chunkW L T ≤ max L 1 := Nat.min_le_left _ _

variable [Kraken.Labels] {env : Env}

theorem eval_qS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT32 : T < 2 ^ 32)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T))) :
    qS.eval env = BitVec.ofNat 64 (chunkQ L T) := by
  simp only [qS, Sym.eval, SBool.eval, hrax, hrdx]
  exact cnt_apply (by omega) (by omega)

omit [Kraken.Labels] in
theorem chunkQ_le (L T : Nat) (hT : 0 < T) : chunkQ L T ≤ L := by
  unfold chunkQ
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h
    exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · apply Nat.div_le_of_le_mul
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    have h6 : l * 1 ≤ l * (32 * T) := Nat.mul_le_mul_left l (by omega)
    have h7 : 32 * T * (l + 1) = l * (32 * T) + 32 * T := by ring
    rw [h7]
    omega

theorem eval_wS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT32 : T < 2 ^ 32)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T)))
    (hLv : env.load 0 24 8 = BitVec.ofNat 64 L) :
    wS.eval env = BitVec.ofNat 64 (chunkW L T) := by
  have hq := eval_qS hL hT hT32 hrax hrdx
  have hqL := chunkQ_le L T hT
  have hw0 : w0S.eval env = BitVec.ofNat 64 (max (chunkQ L T) 64) := by
    simp only [w0S, Sym.eval, SBool.eval, hq]
    rw [ult_ofNat (by omega) (by decide)]
    by_cases h : chunkQ L T < 65
    · simp only [decide_eq_true h, ↓reduceIte]
      congr 1; omega
    · rw [decide_eq_false h]
      simp only [Bool.false_eq_true, ite_false]
      congr 1; omega
  have hmax : maxS.eval env = BitVec.ofNat 64 (max L 1) := by
    show (Sym.bin .add .W64 (.load 0 24 8) (.ite (.cmp .ult .W64 (.load 0 24 8) (.lit 1))
      (.lit 1) (.lit 0))).eval env = _
    simp only [Sym.eval, SBool.eval]
    change BinOp.apply .add .W64 (env.load 0 24 8) (if CmpOp.apply .ult .W64 (env.load 0 24 8)
      (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hLv, ult_ofNat (by omega) (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    by_cases h : L < 1
    · simp only [decide_eq_true h, ↓reduceIte]
      rw [← BitVec.ofNat_add]
      congr 1; omega
    · rw [decide_eq_false h]
      simp only [Bool.false_eq_true, ite_false, ← BitVec.ofNat_add]
      congr 1; omega
  simp only [wS, Sym.eval, SBool.eval, hmax, hw0]
  rw [ult_ofNat (by omega) (by omega)]
  unfold chunkW
  by_cases h : max L 1 < max (chunkQ L T) 64
  · rw [decide_eq_true h]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    congr 1; omega
  · rw [decide_eq_false h]
    simp only [Bool.not_false, ite_true]
    congr 1; omega

theorem eval_mS {L T : Nat} (hL : L < 2 ^ 63) (hT : 0 < T) (hT32 : T < 2 ^ 32)
    (hrax : env.regs .rax = BitVec.ofNat 64 (L / (32 * T)))
    (hrdx : env.regs .rdx = BitVec.ofNat 64 (L % (32 * T)))
    (hLv : env.load 0 24 8 = BitVec.ofNat 64 L) :
    mS.eval env = BitVec.ofNat 64 (L + chunkW L T - 1) := by
  have hw := eval_wS hL hT hT32 hrax hrdx hLv
  have hwp := chunkW_pos L T
  have hwl := chunkW_le L T
  simp only [mS, Sym.eval, hw]
  change BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.load 0 24 8) _) _ = _
  rw [hLv]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Pool.FinishCall
