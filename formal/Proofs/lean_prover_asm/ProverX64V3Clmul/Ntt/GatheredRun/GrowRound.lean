module

public import ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the growth of the scratch for any number of words

The code gives `n` words `(n + 7) / 8` lines of 8 words: it rounds up. A pass that stages a lane-major message has a
multiple of 8 words, and `GrowWalks.lean` asks for that. A pass whose source is in the window has rows of `num_ntts`
words, which can be no multiple of 8. These are the values and the conditions of `wB` with no such premise.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

public section

variable [Kraken.Labels] {env : Env} {n len cap : Nat}

/-- The test that `n` is a multiple of 8. -/
theorem remS_round (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    remS.eval env = decide (n % 8 = 0) := by
  have e := and7_apply (env.regs .r13)
  rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at e
  show (low .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.regs .r13)) (BitVec.ofNat 64 7))).ult
    (low .W64 (BitVec.ofNat 64 1)) = _
  rw [low_W64, low_W64, h13]
  show decide (BitVec.toNat _ < (BitVec.ofNat 64 1).toNat) = _
  refine decide_eq_decide.mpr ?_
  rw [e, show (BitVec.ofNat 64 1).toNat = 1 from rfl]
  omega

/-- The lines of `n` words. -/
theorem linesS_round (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    linesS.eval env = BitVec.ofNat 64 ((n + 7) / 8) := by
  have e : (BitVec.ofNat 64 n >>> 3).toNat = n / 8 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  have hz := remS_round h13 hn
  by_cases h8 : n % 8 = 0
  · rw [decide_eq_true h8] at hz
    simp only [linesS, Sym.eval, hz, ↓reduceIte, BinOp.apply, low_W64, ext_W64, h13]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change (BitVec.ofNat 64 n >>> 3) - BitVec.ofNat 64 ones - BitVec.ofNat 64 1 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold ones
    omega
  · rw [decide_eq_false h8] at hz
    simp only [linesS, Sym.eval, hz, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, h13]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change (BitVec.ofNat 64 n >>> 3) - BitVec.ofNat 64 ones - BitVec.ofNat 64 0 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold ones
    omega

theorem addS_round (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hle : len ≤ (n + 7) / 8) :
    addS.eval env = BitVec.ofNat 64 ((n + 7) / 8 - len) := by
  have e := linesS_round h13 hn
  show BinOp.apply .sub .W64 (linesS.eval env) (env.load 1 24 8) = _
  rw [e, hl]
  simp only [BinOp.apply, low_W64, ext_W64]
  change BitVec.ofNat 64 ((n + 7) / 8) - BitVec.ofNat 64 len = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- 81 has no run while the lines hold fewer than `n` words. -/
theorem cNone_round (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hlt : 8 * len < n) : cNone.eval env = false := by
  show ((low .W64 (linesS.eval env)).ult (low .W64 (env.load 1 24 8)) ||
    (low .W64 (linesS.eval env) == low .W64 (env.load 1 24 8))) = false
  rw [low_W64, low_W64, linesS_round h13 hn, hl, Bool.or_eq_false_iff]
  have e1 : (BitVec.ofNat 64 ((n + 7) / 8)).toNat = (n + 7) / 8 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · show decide ((BitVec.ofNat 64 ((n + 7) / 8)).toNat < (BitVec.ofNat 64 len).toNat) = false
    rw [e1, e2]
    exact decide_eq_false (by omega)
  · refine beq_eq_false_iff_ne.mpr fun e => ?_
    have := congrArg BitVec.toNat e
    rw [e1, e2] at this
    omega

/-- The call of `do_reserve_and_handle`: the capacity is below the lines that `n` words need. -/
theorem cRoom_round (h13 : env.regs .r13 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hl : env.load 1 24 8 = BitVec.ofNat 64 len) (hc : env.load 1 8 8 = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hle : len ≤ cap) (hlt : 8 * len < n) : cRoom.eval env = decide (cap < (n + 7) / 8) := by
  have ea := addS_round h13 hn hl (by omega)
  have ef : freeS.eval env = BitVec.ofNat 64 (cap - len) := by
    show BinOp.apply .sub .W64 (env.load 1 8 8) (env.load 1 24 8) = _
    rw [hc, hl]
    simp only [BinOp.apply, low_W64, ext_W64]
    change BitVec.ofNat 64 cap - BitVec.ofNat 64 len = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e1 : (BitVec.ofNat 64 ((n + 7) / 8 - len)).toNat = (n + 7) / 8 - len := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 (cap - len)).toNat = cap - len := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  show ((!((low .W64 (addS.eval env)).ult (low .W64 (freeS.eval env)))) &&
    (!(low .W64 (addS.eval env) == low .W64 (freeS.eval env)))) = _
  rw [low_W64, low_W64, ea, ef]
  have h1 : (BitVec.ofNat 64 ((n + 7) / 8 - len)).ult (BitVec.ofNat 64 (cap - len)) =
      decide ((n + 7) / 8 - len < cap - len) := by
    show decide ((BitVec.ofNat 64 ((n + 7) / 8 - len)).toNat < (BitVec.ofNat 64 (cap - len)).toNat) = _
    rw [e1, e2]
  have h2 : (BitVec.ofNat 64 ((n + 7) / 8 - len) == BitVec.ofNat 64 (cap - len)) =
      decide ((n + 7) / 8 - len = cap - len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rwa [e1, e2] at this
  rw [h1, h2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end

end ProverX64V3Clmul.Ntt.GatheredRun
