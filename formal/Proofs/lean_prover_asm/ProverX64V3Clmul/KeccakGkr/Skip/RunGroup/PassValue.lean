module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.RunRows
import ProverAsm.Heavy

/-!
# What the two passes of `run_group` leave is the model's block (x86-64)

`block1 h 9` is the block after the first pass over the variables of the block before it; `block2 h 36` is the block after the second pass, over variables of its own.

- `pass1_acc`, `pass1_cof`, `pass1_fac`: the values after the first pass are the model's: one step of its first pass at each slot of the group, its cofactors and its factors;
- **`final_word`**: `block2 h 36` over the values of `block1 h 9` is `runGroupSY`'s block.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr.Clmul

/-! ## Slots -/

private theorem isSlot_iff {h p : Nat} : isSlot h p = true ↔ (p < 128 ∧ p / 64 = h) ∨ p = 128 + h := by
  simp [isSlot]

private theorem outOf_lt {h p : Nat} (hs : isSlot h p = true) : outOf h p < 65 := by
  have := isSlot_iff.1 hs
  unfold outOf
  split_ifs <;> omega

private theorem slot_outOf {h p : Nat} (hs : isSlot h p = true) : slot h (outOf h p) = p := by
  have := isSlot_iff.1 hs
  unfold slot outOf
  split_ifs <;> omega

private theorem not_slot {h p : Nat} (hh : h < 2) (hs : ¬ isSlot h p = true) : ∀ i < 65, slot h i ≠ p := by
  intro i hi e
  refine hs (isSlot_iff.2 ?_)
  unfold slot at e
  split_ifs at e <;> omega

private theorem ord_lt {i : Nat} (hi : i < 65) : ord i < 9 := by
  unfold ord
  split_ifs <;> omega

private theorem laneI_eq {b : Nat} {s : Fin 4} (h : b % 4 = s.val) : laneI b = s := Fin.ext h

section
variable [Kraken.Labels] {env env2 : Env} {half : Nat}

/-- The block before the passes. -/
private abbrev sb0 (env : Env) : SkipBlock := sbV.eval env fun _ ↦ #[]

/-- The row's weights. -/
private abbrev w0 (env : Env) (x k : ℕ) : Ymm := evalSY env (wSY x k)

/-- The model's block. -/
private abbrev rg (env : Env) (half : Nat) : SkipBlock := (sb0 env).runGroup half (w0 env)

private theorem model_eq : (runGroupSY sbV half wSY).eval env (fun _ ↦ #[]) = rg env half := runGroupSY_eval env sbV half wSY _

/-! ## The symbolic registers' values -/

private theorem eSY_val (x q : Nat) : evalSY env (eSY half x q) = packReg (sb0 env) half x q := by
  funext s
  show env.vars (boxVar _) = env.vars (boxVar _)
  congr 2
  omega

private theorem ext1_val (f i : Nat) : evalSY env (ext1 half f i) = packExt (sb0 env) half ([0, 1, 2, 4].getD f 0) i := by
  unfold ext1
  rw [evalSY_extendAt]
  funext s
  rw [extendAt_slice]
  exact congrArg (fun v ↦ extendAt (· ^^^ ·) v i) (funext fun q ↦ congrFun (eSY_val _ q) s)

private theorem cofSY_val {c k q : Nat} (hc : c < 2) (hk : k < 4) (hq : q < 16) : evalSY env (cofSY half c k q) = (rg env half).cofactors c k q := by
  rw [runGroup_cofactors _ _ _ hc hk hq]
  unfold cofSY
  split <;> rw [evalSY_cofactorSY, eSY_val, eSY_val]

private theorem row1_val {p k : Nat} (hk : k < 3) : evalSY env (row1 half p k) =
    firstRow (w0 env) (outOf half p, fun f ↦ packExt (sb0 env) half ([0, 1, 2, 4].getD f 0) (outOf half p)) ((sb0 env).acc p) k := by
  unfold row1 prod1
  simp only [evalSY_xor, evalSY_clmul, evalSY_unpacklo, ext1_val, firstRow, hk, ite_true]
  rfl

/-! ## The values after the first pass -/

section
variable (hv2 : env2.vars = fun i ↦ if 788 ≤ i ∧ i < 4540 then (block1 half 9 (i - 788)).eval env else env.vars i)
include hv2

private theorem var2 {b o : Nat} (hb : b < 3752) (ho : boxVar o = 788 + b) : (Sym.var (boxVar o)).eval env2 = (block1 half 9 b).eval env := by
  rw [ho]
  show env2.vars (788 + b) = _
  rw [hv2]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 788 ≤ 788 + b ∧ 788 + b < 4540)), Nat.add_sub_cancel_left]

/-- The sums after the first pass. -/
private theorem pass1_acc {p k : Nat} (hp : p < 130) (hk : k < 4) : evalSY env2 (sbV.acc p k) = if isSlot half p = true then
    firstRow (w0 env) (outOf half p, fun f ↦ packExt (sb0 env) half ([0, 1, 2, 4].getD f 0) (outOf half p)) ((sb0 env).acc p) k else (sb0 env).acc p k := by
  funext s
  have hs := s.isLt
  have ho : boxVar (128 * p + 32 * k + 8 * s) = 788 + (16 * p + 4 * k + s) := by
    unfold boxVar
    omega
  refine (var2 hv2 (by omega) ho).trans ?_
  have keep : (Sym.var (788 + (16 * p + 4 * k + s))).eval env = (sb0 env).acc p k s := by rw [← ho]; rfl
  unfold block1
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 16 * p + 4 * k + s.val < 2080)), show (16 * p + 4 * k + s.val) / 16 = p by omega, show (16 * p + 4 * k + s.val) / 4 % 4 = k by omega,
    laneI_eq (s := s) (by omega)]
  by_cases h : isSlot half p = true
  · have h9 := ord_lt (outOf_lt h)
    by_cases h3 : k < 3
    · simp only [h, h3, h9, decide_true, Bool.and_self, ite_true]
      exact congrFun (row1_val h3) s
    · simp only [h, h3, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, firstRow]
      exact keep
  · simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
    exact keep

/-- The cofactors after the first pass. -/
private theorem pass1_cof {c k q : Nat} (hc : c < 2) (hk : k < 4) (hq : q < 16) : evalSY env2 (sbV.cofactors c k q) = (rg env half).cofactors c k q := by
  rw [← cofSY_val hc hk hq]
  funext s
  have hs := s.isLt
  refine (var2 hv2 (b := 2720 + 256 * c + 64 * k + 4 * q + s) (by omega) (by unfold boxVar; omega)).trans ?_
  unfold block1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    show (2720 + 256 * c + 64 * k + 4 * q + s.val - 2720) / 256 = c by omega, show (2720 + 256 * c + 64 * k + 4 * q + s.val - 2720) / 64 % 4 = k by omega,
    show (2720 + 256 * c + 64 * k + 4 * q + s.val - 2720) / 4 % 16 = q by omega, laneI_eq (s := s) (by omega)]
  rfl

/-- The factors after the first pass. -/
private theorem pass1_fac {i : Nat} (hi : i < 65) : evalSY env2 (sbV.factors i).1 = packExt (sb0 env) half 2 i ∧ evalSY env2 (sbV.factors i).2 = packExt (sb0 env) half 4 i := by
  have key : ∀ t < 2, ∀ s : Fin 4, (block1 half 9 (3232 + 8 * i + 4 * t + s)).eval env = evalSY env (fac1 half i t) s := fun t ht s ↦ by
    have hs := s.isLt
    unfold block1
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      show (3232 + 8 * i + 4 * t + s.val - 3232) / 8 = i by omega, show (3232 + 8 * i + 4 * t + s.val - 3232) / 4 % 2 = t by omega, laneI_eq (s := s) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (ord_lt hi))]
    rfl
  constructor <;> funext s <;> have hs := s.isLt
  · refine (var2 hv2 (b := 3232 + 8 * i + 4 * 0 + s) (by omega) (by unfold boxVar; omega)).trans ((key 0 (by omega) s).trans ?_)
    exact congrFun (ext1_val 2 i) s
  · refine (var2 hv2 (b := 3232 + 8 * i + 4 * 1 + s) (by omega) (by unfold boxVar; omega)).trans ((key 1 (by omega) s).trans ?_)
    exact congrFun (ext1_val 3 i) s

private theorem ext2_val {c k : Nat} (hc : c < 2) (hk : k < 4) (i : Nat) : evalSY env2 (ext2 c k i) = cofExt (rg env half).cofactors c k i := by
  unfold ext2
  rw [evalSY_extendAt]
  funext s
  rw [extendAt_slice]
  exact extendAt_congr (fun q hq ↦ congrFun (pass1_cof hv2 hc hk hq) s) i

/-- The sums after the second pass. -/
private theorem row2_val (hh : half < 2) {p k : Nat} (hs : isSlot half p = true) (hp : p < 130) (hk : k < 4) : evalSY env2 (row2 half p k) = (rg env half).acc p k := by
  have hi := outOf_lt hs
  have h := runGroup_row (sb0 env) half (w0 env) hh hi hk
  rw [slot_outOf hs] at h
  rw [show (rg env half).acc p k = _ from h, runGroup_factors _ _ _ hi]
  unfold row2
  simp only [evalSY_xor, evalSY_clmul, ext2_val hv2 (show 0 < 2 by omega) hk, ext2_val hv2 (show 1 < 2 by omega) hk, (pass1_fac hv2 hi).1, (pass1_fac hv2 hi).2, pass1_acc hv2 hp hk, hs, ite_true]
  rfl

end

end

public section

/-- **After the two passes the block is the model's**: word `i` of `block2 half 36`, over the values of `block1 half 9`, is `runGroupSY`'s. -/
theorem final_word {half : Nat} (hh : half < 2) {V : Nat → BitVec 64} {env env2 : Env} [Kraken.Labels] (hv : env.vars = V)
    (hv2 : env2.vars = fun i ↦ if 788 ≤ i ∧ i < 4540 then (block1 half 9 (i - 788)).eval env else V i) {i : Nat} (hi : i < 3752) :
    (block2 half 36 i).eval env2 = ((runGroupSY sbV half wSY).word (8 * i)).eval env := by
  subst hv
  have hm := model_eq (env := env) (half := half)
  have hvar : (Sym.var (788 + i)).eval env2 = (block1 half 9 i).eval env := by
    have h := var2 hv2 hi (o := 8 * i) (by unfold boxVar; omega)
    rwa [show boxVar (8 * i) = 788 + i by unfold boxVar; omega] at h
  by_cases h1 : i < 2080
  · -- the sums
    have hr : ((runGroupSY sbV half wSY).word (8 * i)).eval env = (rg env half).acc (i / 16) (i / 4 % 4) (laneI i) := by
      rw [← hm]
      unfold SBS.word
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 8 * i / 128 = i / 16 by omega, show 8 * i / 32 % 4 = i / 4 % 4 by omega,
        show laneOf (8 * i) = laneI i from Fin.ext (show 8 * i / 8 % 4 = i % 4 by omega)]
      rfl
    rw [hr]
    unfold block2
    by_cases hs : isSlot half (i / 16) = true
    · have := ord_lt (outOf_lt hs)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [hs, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega))]
      exact congrFun (row2_val hv2 hh hs (by omega) (by omega)) _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])), hvar]
      unfold block1
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hs])), show (rg env half).acc (i / 16) = _ from runGroup_other _ _ _ (not_slot hh hs)]
      show env.vars _ = env.vars (boxVar _)
      congr 1
      show 788 + i = boxVar (128 * (i / 16) + 32 * (i / 4 % 4) + 8 * (i % 4))
      unfold boxVar
      omega
  have hb : (block2 half 36 i).eval env2 = (block1 half 9 i).eval env := by
    rw [← hvar]
    unfold block2
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
  rw [hb]
  unfold block1 SBS.word
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 8 * i < 16640))]
  by_cases h2 : i < 2720
  · -- the packs
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true (by omega : 8 * i < 21760))]
    show env.vars _ = env.vars (boxVar _)
    congr 1
    unfold boxVar
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 8 * i < 21760))]
  by_cases h3 : i < 3232
  · -- the cofactors
    rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true (by omega : 8 * i < 25856)), show (8 * i - 21760) / 2048 = (i - 2720) / 256 by omega,
      show (8 * i - 21760) / 512 % 4 = (i - 2720) / 64 % 4 by omega, show (8 * i - 21760) / 32 % 16 = (i - 2720) / 4 % 16 by omega,
      show laneOf (8 * i) = laneI i from Fin.ext (show 8 * i / 8 % 4 = i % 4 by omega)]
    refine (congrFun (cofSY_val (env := env) (half := half) (show (i - 2720) / 256 < 2 by omega) (show (i - 2720) / 64 % 4 < 4 by omega) (show (i - 2720) / 4 % 16 < 16 by omega)) _).trans ?_
    rw [← hm]
    rfl
  -- the factors
  have h65 : (i - 3232) / 8 < 65 := by omega
  have hf := (congrArg (fun b : SkipBlock ↦ b.factors ((i - 3232) / 8)) hm).trans (runGroup_factors (sb0 env) half (w0 env) h65)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 8 * i < 25856)), ite_eq_left_of_eq_true _ _ (eq_true (ord_lt h65)),
    show (8 * i - 25856) / 64 = (i - 3232) / 8 by omega, show laneOf (8 * i) = laneI i from Fin.ext (show 8 * i / 8 % 4 = i % 4 by omega)]
  rcases Nat.mod_two_eq_zero_or_one ((i - 3232) / 4) with h | h
  · rw [h, ite_eq_left_of_eq_true _ _ (eq_true (by omega : 8 * i / 32 % 2 = 0))]
    exact (congrFun (ext1_val 2 _) _).trans (congrFun (congrArg Prod.fst hf).symm _)
  · rw [h, ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 8 * i / 32 % 2 = 0))]
    exact (congrFun (ext1_val 3 _) _).trans (congrFun (congrArg Prod.snd hf).symm _)

end

end ProverX64V3Clmul.KeccakGkr.Skip

#guard_axioms ProverX64V3Clmul.KeccakGkr.Skip.final_word
