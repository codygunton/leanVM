module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Exec
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Model.KeccakGkr.Clmul.Basis

/-!
# `mu_at`'s sums: their values

`sum_toE`: with the powers `pw b` (`s^b` in `E`) at region 1, 24 bytes each, the three limbs of
instance `i`'s sum (`sumS i 0`, `1`, `2`) are an `F192` whose value in `E` is `Clmul.muAt s i`. The
sum is a fold over the bits `b < 24` that adds `pw b` at the set bits of `emb[i]` (`addFold`); its
limbs are the limbs' folds of `xor`s (`limbs_addFold`), its value the fold of the values over the
set bits (`toE_addFold`), which is `muAt`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters

@[expose] public section

/-- Limb `j` of an `F192`. -/
def limb (e : F192) : Nat → BitVec 64
  | 0 => e.c0
  | 1 => e.c1
  | _ => e.c2

/-- Bit `b` of `emb[i]`. -/
def embBit (i b : Nat) : Bool := (LeanVM.Protocol.Verifier.rmfeEmbed.getD i 0).testBit b

/-- The fold that adds `pw b` at the set bits of `emb[i]`. -/
def addFold (pw : Nat → F192) (i : Nat) (l : List Nat) (acc : F192) : F192 :=
  l.foldl (fun a b ↦ if embBit i b then a.add (pw b) else a) acc

end

public section

theorem sumS_eval_fold [Kraken.Labels] {env : Env} {pw : Nat → F192} {j : Nat}
    (hl : ∀ b < 24, (Sym.load 1 (24 * b + 8 * j) 8).eval env = limb (pw b) j) {i : Nat} :
    ∀ (l : List Nat), (∀ b ∈ l, b < 24) → ∀ acc : Sym,
      (l.foldl (fun acc b ↦ if embBit i b then .bin .xor .W64 acc (.load 1 (24 * b + 8 * j) 8)
        else acc) acc).eval env =
      l.foldl (fun a b ↦ if embBit i b then a ^^^ limb (pw b) j else a) (acc.eval env)
  | [], _, _ => rfl
  | b :: l, h, acc => by
    simp only [List.foldl_cons]
    rw [sumS_eval_fold hl l (fun c hc ↦ h c (List.mem_cons_of_mem _ hc))]
    congr 1
    by_cases hb : embBit i b
    · simp only [hb, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [← hl b (h b List.mem_cons_self)]
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem limbs_addFold (pw : Nat → F192) (i j : Nat) :
    ∀ (l : List Nat) (acc : F192), limb (addFold pw i l acc) j =
      l.foldl (fun a b ↦ if embBit i b then a ^^^ limb (pw b) j else a) (limb acc j)
  | [], _ => rfl
  | b :: l, acc => by
    have ih := limbs_addFold pw i j l
    simp only [addFold, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases hb : embBit i b
    · simp only [hb, ↓reduceIte]
      unfold limb F192.add
      split <;> rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem toE_addFold (pw : Nat → F192) (i : Nat) :
    ∀ (l : List Nat) (acc : F192), (addFold pw i l acc).toE =
      (l.filter (embBit i)).foldl (fun a b ↦ a + (pw b).toE) acc.toE
  | [], _ => rfl
  | b :: l, acc => by
    have ih := toE_addFold pw i l
    simp only [addFold, List.foldl_cons, List.filter_cons] at ih ⊢
    by_cases hb : embBit i b
    · simp only [hb, ↓reduceIte, List.foldl_cons]
      rw [ih, toE_add]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih acc

theorem foldl_pow_congr {x : E} {pw : Nat → F192} (hp : ∀ b < 24, (pw b).toE = x ^ b) :
    ∀ (l : List Nat), (∀ b ∈ l, b < 24) → ∀ acc : E,
      l.foldl (fun a b ↦ a + (pw b).toE) acc =
        l.foldl (fun a b ↦ a + (LeanVM.Protocol.Verifier.powers x 24).getD b 0) acc
  | [], _, _ => rfl
  | b :: l, h, acc => by
    simp only [List.foldl_cons]
    rw [hp b (h b List.mem_cons_self),
      ProverAsm.Model.KeccakGkr.Clmul.powers_getD x (h b List.mem_cons_self)]
    exact foldl_pow_congr hp l (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) _

theorem toE_zero : (⟨0, 0, 0⟩ : F192).toE = 0 := rfl

/-- **Instance `i`'s sum is `mu_at`'s weight**, with the powers `pw b` at region 1. -/
theorem sum_toE [Kraken.Labels] {env : Env} {x : E} {pw : Nat → F192}
    (hl : ∀ b < 24, ∀ j < 3, (Sym.load 1 (24 * b + 8 * j) 8).eval env = limb (pw b) j)
    (hp : ∀ b < 24, (pw b).toE = x ^ b) (i : Nat) :
    (⟨(sumS i 0).eval env, (sumS i 1).eval env, (sumS i 2).eval env⟩ : F192).toE =
      ProverAsm.Model.KeccakGkr.Clmul.muAt x i := by
  have hr : ∀ b ∈ List.range 24, b < 24 := fun b hb ↦ List.mem_range.mp hb
  have hj : ∀ j < 3, (sumS i j).eval env = limb (addFold pw i (List.range 24) ⟨0, 0, 0⟩) j := by
    intro j hj
    rw [limbs_addFold, sumS]
    exact (sumS_eval_fold (i := i) (fun b hb ↦ hl b hb j hj) _ hr _).trans (by
      congr 1
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl)
  rw [hj 0 (by decide), hj 1 (by decide), hj 2 (by decide)]
  change (addFold pw i (List.range 24) ⟨0, 0, 0⟩).toE = _
  rw [toE_addFold, toE_zero, foldl_pow_congr hp _ (fun b hb ↦ hr b (List.mem_filter.mp hb).1),
    ProverAsm.Model.KeccakGkr.Clmul.muAt]
  congr 1
  congr 1
  funext b
  rw [ProverAsm.Model.KeccakGkr.Clmul.shiftRight_and_one]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
