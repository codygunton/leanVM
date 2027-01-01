module

public import ProverX64V3Clmul.Whir.RunReplica.Plan
public import ProverX64V3Clmul.Whir.RunReplica.Rows

/-!
# `run_replica`: the numbers of a step's blocks

- `Sz`: the ghosts of a block's sizes, for `h` elements in a half. `sizes_eval`: the code computes them.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_ofNat_of ofNat_inj ev_eq ev_ult add64 sub64 mul64 and64 or64 shr64 shl64)

@[expose] public section

/-- **A block's sizes**, `h` elements in each half. -/
structure Sz (h : Nat) (g : Nat → BitVec 64) : Prop where
  g62 : g 62 = BitVec.ofNat 64 (2 * h)
  g63 : g 63 = BitVec.ofNat 64 h
  g65 : g 65 = BitVec.ofNat 64 (3 * h + 4)
  g66 : g 66 = BitVec.ofNat 64 (3 * h / 4 + 1)
  g67 : g 67 = BitVec.ofNat 64 (3 * h / 4)
  g68 : g 68 = BitVec.ofNat 64 (3 * h / 4)
  g69 : g 69 = BitVec.ofNat 64 (3 * h)
  g70 : g 70 = BitVec.ofNat 64 0
  g71 : g 71 = BitVec.ofNat 64 h
  g72 : g 72 = BitVec.ofNat 64 (24 * h)
  g73 : g 73 = BitVec.ofNat 64 (48 * h)
  g74 : g 74 = BitVec.ofNat 64 (24 * h)
  g75 : g 75 = BitVec.ofNat 64 h

end

public section

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- A multiple of `2 ^ e` under a mask of the bits from `e`. -/
theorem and_mask {n e u : Nat} (he : e ≤ u) (hu : u ≤ 64) (hn : n < 2 ^ u) (hd : n % 2 ^ e = 0) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ u - 2 ^ e) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases hb : (BitVec.ofNat 64 n).getLsbD i = true
  · rw [hb, Bool.true_and]
    rw [BitVec.getLsbD_ofNat] at hb ⊢
    simp only [hi, decide_true, Bool.true_and] at hb ⊢
    have h1 : e ≤ i := by
      refine Nat.le_of_not_lt fun hc ↦ ?_
      have := Nat.testBit_mod_two_pow n e i
      rw [hd, Nat.zero_testBit, decide_eq_true hc, Bool.true_and, hb] at this
      cases this
    have h2 : i < u := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hc))] at hb
      cases hb
    rw [show 2 ^ u - 2 ^ e = 2 ^ e * (2 ^ (u - e) - 1) by rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' he, Nat.mul_one], Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_sub_one]
    simp [h1]; omega
  · simp only [Bool.not_eq_true] at hb
    rw [hb, Bool.false_and]

theorem w3_eval {q : Sym} {n : Nat} (h : q.eval env = BitVec.ofNat 64 n) : (w3 q).eval env = BitVec.ofNat 64 (3 * n) := by
  show BinOp.apply .add .W64 (q.eval env) (BinOp.apply .mul .W64 (q.eval env) (BitVec.ofNat 64 2)) = _
  rw [add64, mul64, h, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega

theorem mulS_eval {q : Sym} {n m : Nat} (h : q.eval env = BitVec.ofNat 64 n) : (Sym.bin .mul .W64 q (.lit m)).eval env = BitVec.ofNat 64 (n * m) := by
  show BinOp.apply .mul .W64 (q.eval env) (BitVec.ofNat 64 m) = _
  rw [mul64, h, ← BitVec.ofNat_mul]

theorem shrS_eval {q : Sym} {n m : Nat} (h : q.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hm : m < 64) :
    (Sym.bin .shr .W64 q (.lit m)).eval env = BitVec.ofNat 64 (n / 2 ^ m) := by
  show BinOp.apply .shr .W64 (q.eval env) (BitVec.ofNat 64 m) = _
  rw [shr64 _ hm, h]
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_le_self n (2 ^ m)
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_of hn, toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow]

/-- The shift of a step: `k - 1 - j`. -/
theorem shift_eval {k j : Nat} (hk : k < 64) (hj : j < k) (e39 : env.vars 39 = BitVec.ofNat 64 k) (e50 : env.vars 50 = BitVec.ofNat 64 j) :
    (Sym.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 39)) (.un .not .W32 (.var 50))).eval env = BitVec.ofNat 64 (k - 1 - j) := by
  have h : ∀ a b : Fin 64, b.val < a.val → BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 a.val)) (UnOp.apply .not .W32 (BitVec.ofNat 64 b.val)) =
      BitVec.ofNat 64 (a.val - 1 - b.val) := by decide +kernel
  show BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (env.vars 39)) (UnOp.apply .not .W32 (env.vars 50)) = _
  rw [e39, e50]
  exact h ⟨k, hk⟩ ⟨j, by omega⟩ hj

/-- **A block's elements**, as the code computes them. -/
theorem len_eval {k j : Nat} (hk : k < 50) (hj : j < k) (e3 : env.vars 3 = BitVec.ofNat 64 (2 ^ k * 16)) (e39 : env.vars 39 = BitVec.ofNat 64 k)
    (e50 : env.vars 50 = BitVec.ofNat 64 j) : lenS.eval env = BitVec.ofNat 64 (2 * (2 ^ j * 16)) := by
  have hp : 2 ^ k < 2 ^ 50 := Nat.pow_lt_pow_right (by decide) hk
  show BinOp.apply .shr .W64 (env.vars 3) ((Sym.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 39)) (.un .not .W32 (.var 50))).eval env) = _
  rw [shift_eval (by omega) hj e39 e50, shr64 _ (by omega), e3]
  have e : 2 ^ k = 2 ^ (k - 1 - j) * (2 * 2 ^ j) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have hq : 2 ^ k * 16 / 2 ^ (k - 1 - j) = 2 * (2 ^ j * 16) := by
    rw [e, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_assoc]
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_le_self (2 ^ k * 16) (2 ^ (k - 1 - j))
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftRight_eq_div_pow, hq]

/-- **The sizes.** -/
theorem sizes_eval {h : Nat} (hl : lenS.eval env = BitVec.ofNat 64 (2 * h)) (h16 : h % 16 = 0) (hb : h < 2 ^ 54) : Sz h (gOf σB env) := by
  have half : halfS.eval env = BitVec.ofNat 64 h := by
    have := shrS_eval (m := 1) hl (by omega) (by decide)
    rwa [show 2 * h / 2 ^ 1 = h by omega] at this
  have hw : hwS.eval env = BitVec.ofNat 64 (3 * h) := w3_eval half
  have low : lowS.eval env = BitVec.ofNat 64 h := by
    show BinOp.apply .sub .W64 (lenS.eval env) (halfS.eval env) = _
    rw [sub64, hl, half, show 2 * h = h + h by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hmin : minS.eval env = BitVec.ofNat 64 h := by
    show (if (SBool.cmp .ult .W64 lowS halfS).eval env = true then lowS.eval env else halfS.eval env) = _
    rw [low, half, ite_self]
  have add4 : ∀ {q : Sym}, q.eval env = BitVec.ofNat 64 (3 * h) → (Sym.bin .add .W64 (.lit 4) q).eval env = BitVec.ofNat 64 (3 * h + 4) := fun {q} e ↦ by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (q.eval env) = _
    rw [add64, e, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨hl, half, ?_, ?_, ?_, ?_, ?_, ?_, hmin, ?_, ?_, ?_, ?_⟩
  · show BinOp.apply .and .W64 _ _ = _
    rw [and64, add4 hw]
    exact and_mask (e := 2) (u := 64) (by decide) (by decide) (by omega) (by omega)
  · have := shrS_eval (m := 2) (add4 (w3_eval low)) (by omega) (by decide)
    rwa [show (3 * h + 4) / 2 ^ 2 = 3 * h / 4 + 1 by omega] at this
  · exact shrS_eval (m := 2) (w3_eval low) (by omega) (by decide)
  · exact shrS_eval (m := 2) hw (by omega) (by decide)
  · show BinOp.apply .and .W64 _ _ = _
    rw [and64, hw]
    exact and_mask (e := 2) (u := 64) (by decide) (by decide) (by omega) (by omega)
  · show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (hwS.eval env)) (BitVec.ofNat 64 3) = _
    rw [hw]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, Sym.low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · have := w3_eval (mulS_eval (m := 8) half)
    rwa [show 3 * (h * 8) = 24 * h by omega] at this
  · have := w3_eval (mulS_eval (m := 8) hl)
    rwa [show 3 * (2 * h * 8) = 48 * h by omega] at this
  · have e : (Sym.bin .and .W64 (.bin .mul .W64 minS (.lit 8)) (.lit (2 ^ 64 - 32))).eval env = BitVec.ofNat 64 (h * 8) := by
      show BinOp.apply .and .W64 _ _ = _
      rw [and64, mulS_eval (m := 8) hmin]
      exact and_mask (e := 5) (u := 64) (by decide) (by decide) (by omega) (by omega)
    have := w3_eval e
    rwa [show 3 * (h * 8) = 24 * h by omega] at this
  · show BinOp.apply .and .W64 _ _ = _
    rw [and64, hmin]
    exact and_mask (e := 2) (u := 58) (by decide) (by decide) (by omega) (by omega)

end

end

end ProverX64V3Clmul.Whir.RunReplica
