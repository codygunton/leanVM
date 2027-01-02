module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Ev
import ProverAsm.Heavy

/-!
# The values of the rows' code (x86-64)

`nibS_eval`: the fold of a nibble array on symbols is `nibbleRowsW`. `rowsOf_low`, `rowsOf_high`: rows `8d + i` and `8d + 4 + i`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr.Callees

public section

/-- The fold follows a map that takes sums to sums, on the first `16` sums. -/
theorem nibG_map {α β : Type} {x : α → α → α} {z : α} {y : β → β → β} {z' : β} (f : α → β) (hx : ∀ a b, f (x a b) = y (f a) (f b)) (hz : f z = z')
    {s : ℕ → α} {t : ℕ → β} (h : ∀ l < 16, f (s l) = t l) (i : ℕ) : f (nibG x z s i) = nibG y z' t i := by
  have acc : ∀ (l : List ℕ) (g : ℕ → α) (g' : ℕ → β), (∀ v ∈ l, f (g v) = g' v) → ∀ a a', f a = a' →
      f (l.foldl (fun acc v ↦ x acc (g v)) a) = l.foldl (fun acc v ↦ y acc (g' v)) a' := by
    intro l g g'
    induction l with
    | nil => exact fun _ _ _ h ↦ h
    | cons v l ih =>
      intro hg a a' ha
      exact ih (fun u hu ↦ hg u (List.mem_cons_of_mem _ hu)) _ _ (by rw [hx, ha, hg v List.mem_cons_self])
  have key : ∀ (l : List ℕ), (∀ j ∈ l, j < 4) → ∀ (st : (ℕ → α) × (ℕ → α)) (st' : (ℕ → β) × (ℕ → β)), (∀ l < 16, f (st.1 l) = st'.1 l) → (∀ j, f (st.2 j) = st'.2 j) →
      ∀ j, f ((l.foldl (fun (st : (ℕ → α) × (ℕ → α)) i ↦
        let acc := (List.range (2 ^ i)).foldl (fun acc y ↦ x acc (st.1 (2 ^ i + y))) z
        (fun y ↦ if y < 2 ^ i then x (st.1 y) (st.1 (2 ^ i + y)) else st.1 y, Function.update st.2 i acc)) st).2 j) =
        (l.foldl (fun (st : (ℕ → β) × (ℕ → β)) i ↦
        let acc := (List.range (2 ^ i)).foldl (fun acc w ↦ y acc (st.1 (2 ^ i + w))) z'
        (fun w ↦ if w < 2 ^ i then y (st.1 w) (st.1 (2 ^ i + w)) else st.1 w, Function.update st.2 i acc)) st').2 j := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ h ↦ h
    | cons i l ih =>
      intro hl st st' h1 h2
      have hi : 2 ^ i ≤ 8 := Nat.pow_le_pow_right (by decide) (show i ≤ 3 by have := hl i List.mem_cons_self; omega)
      refine ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)) _ _ (fun w hw ↦ ?_) fun j ↦ ?_
      · dsimp only
        split
        · rw [hx, h1 w hw, h1 _ (by omega)]
        · exact h1 w hw
      · dsimp only
        rw [Function.update_apply, Function.update_apply]
        split
        · exact acc _ _ _ (fun v hv ↦ h1 _ (by have := List.mem_range.1 hv; omega)) _ _ hz
        · exact h2 j
  exact key [3, 2, 1, 0] (by decide) (s, fun _ ↦ z) (t, fun _ ↦ z') h (fun _ ↦ hz) i

/-- **The fold on symbols is `nibbleRowsW`.** -/
theorem nibS_eval [Kraken.Labels] {env : Env} {o w : ℕ} {sums : ℕ → Part} (h : ∀ l < 16, (Sym.load 0 (o + 192 * l + 8 * w) 8).eval env = BitVec.ofNat 64 (sums l w)) (i : ℕ) :
    (nibS o w i).eval env = BitVec.ofNat 64 (nibbleRowsW sums i w) := by
  have h1 := nibG_map (x := .bin .xor .W64) (z := .lit 0) (y := fun a b : BitVec 64 ↦ a ^^^ b) (z' := 0#64) (fun s : Sym ↦ s.eval env)
    (fun a b ↦ by show ext .W64 (low .W64 _ ^^^ low .W64 _) = _; rw [low_W64, low_W64, ext_W64]) rfl h i
  have h2 := nibG_map (x := partAdd) (z := partZero) (y := fun a b : BitVec 64 ↦ a ^^^ b) (z' := 0#64) (fun p : Part ↦ BitVec.ofNat 64 (p w))
    (fun a b ↦ by show BitVec.ofNat 64 (a w ^^^ b w) = _; rw [BitVec.ofNat_xor]) rfl (s := sums) (fun _ _ ↦ rfl) i
  exact h1.trans h2.symm

theorem rowsOf_low (ord st : ℕ → ℕ → ℕ) (pl : ℕ → Part) {d i : ℕ} (hi : i < 4) : rowsOf ord st pl (8 * d + i) = nibbleRowsW (lowHighW pl (ord d) (st d)).1 i := by
  unfold rowsOf
  rw [show (8 * d + i) / 8 = d by omega, show (8 * d + i) % 8 = i by omega]
  exact ite_eq_left hi

theorem rowsOf_high (ord st : ℕ → ℕ → ℕ) (pl : ℕ → Part) {d i : ℕ} (hi : i < 4) : rowsOf ord st pl (8 * d + (4 + i)) = nibbleRowsW (lowHighW pl (ord d) (st d)).2 i := by
  unfold rowsOf
  rw [show (8 * d + (4 + i)) / 8 = d by omega, show (8 * d + (4 + i)) % 8 = 4 + i by omega]
  refine (ite_eq_right (by omega)).trans ?_
  rw [Nat.add_sub_cancel_left]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
