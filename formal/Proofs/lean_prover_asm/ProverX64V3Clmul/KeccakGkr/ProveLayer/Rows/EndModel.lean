module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Model
public import ProverAsm.Model.KeccakGkr.Layer.Final
import ProverAsm.Heavy

/-!
# The next claim's weights, turn by turn (the model)

What the loops at the end of `prove_layer` have in memory after some of their turns, as functions of a position:

- `chF`: the weights that `chi_weights` has scattered after `n` positions; `chF_succ` a position, `chF_end` all;
- `trF`: the weights before θ, π and ρ: `transposeG`; `clF`: the column sums after `n` positions; `ltF`: the next claim's weights.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open ProverAsm.Model.KeccakGkr.Layer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- `f` with the value `y` at `i`. -/
def upd (f : Nat → E) (i : Nat) (y : E) (n : Nat) : E := if n = i then y else f n

/-- `chi_weights`' array after `n` positions, `q` the equality weights. -/
def chA (q : Array E) (b : E) (n : Nat) : Array E :=
  (List.range n).foldl (fun (out : Array E) j ↦
    let e := q.getD j 0
    let out := out.modify j (· + e)
    let out := out.modify (keccakAlong j 1) (· + b * e)
    out.modify (keccakAlong j 2) (· + b * b * e))
    (Array.replicate keccakBits 0)

def chF (q : Array E) (b : E) (n i : Nat) : E := (chA q b n).getD i 0

/-- The weights before the linear layer, `w` the ones after it. -/
def trF (w : Nat → E) (i : Nat) : E := w (64 * keccakPi (i / 64) + (i % 64 + keccakRho.getD (i / 64) 0) % 64)

/-- The column sums after `n` positions. -/
def clA (g : Nat → E) (n : Nat) : Array E := (List.range n).foldl (fun (c : Array E) j ↦ c.modify (64 * (j / 64 % 5) + j % 64) (· + g j)) (Array.replicate 320 0)

def clF (g : Nat → E) (n i : Nat) : E := (clA g n).getD i 0

/-- The next claim's weights, from those before θ and their column sums. -/
def ltF (g c : Nat → E) (i : Nat) : E := g i + c (64 * ((i / 64 % 5 + 1) % 5) + i % 64) + c (64 * ((i / 64 % 5 + 4) % 5) + (i % 64 + 1) % 64)

end

public section

theorem upd_at (f : Nat → E) (i : Nat) (y : E) : upd f i y i = y := ite_eq_left rfl

theorem upd_ne (f : Nat → E) {i n : Nat} (y : E) (h : n ≠ i) : upd f i y n = f n := ite_eq_right h

/-- An entry changed. -/
theorem getD_upd {a : Array E} {i : Nat} (hi : i < a.size) (g : E → E) : (fun n ↦ (a.modify i g).getD n 0) = upd (fun n ↦ a.getD n 0) i (g (a.getD i 0)) := funext fun n ↦ by
  show (a.modify i g).getD n 0 = _
  rw [getD_modify]
  unfold upd
  by_cases h : n = i
  · subst h; rw [ite_eq_left ⟨rfl, hi⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h' ↦ h h'.1.symm), ite_eq_right h]

theorem chA_size (q : Array E) (b : E) (n : Nat) : (chA q b n).size = 1600 := size_chiWeightsLoop q b n

theorem chF_zero (q : Array E) (b : E) (i : Nat) : chF q b 0 i = 0 := by
  show (Array.replicate keccakBits (0 : E)).getD i 0 = 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **A position of `chi_weights`.** -/
theorem chF_succ (q : Array E) (b : E) {n : Nat} (hn : n < 1600) : chF q b (n + 1) =
    upd (upd (upd (chF q b n) n (chF q b n n + q.getD n 0)) (keccakAlong n 1) (upd (chF q b n) n (chF q b n n + q.getD n 0) (keccakAlong n 1) + b * q.getD n 0)) (keccakAlong n 2)
      (upd (upd (chF q b n) n (chF q b n n + q.getD n 0)) (keccakAlong n 1) (upd (chF q b n) n (chF q b n n + q.getD n 0) (keccakAlong n 1) + b * q.getD n 0) (keccakAlong n 2) + b * b * q.getD n 0) := by
  have h1 := along_lt hn 1
  have h2 := along_lt hn 2
  have hs := chA_size q b n
  have e : chA q b (n + 1) = (((chA q b n).modify n (· + q.getD n 0)).modify (keccakAlong n 1) (· + b * q.getD n 0)).modify (keccakAlong n 2) (· + b * b * q.getD n 0) := by
    unfold chA
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have a1 := getD_upd (a := chA q b n) (i := n) (by omega) (· + q.getD n 0)
  have a2 := getD_upd (a := (chA q b n).modify n (· + q.getD n 0)) (i := keccakAlong n 1) (by rw [Array.size_modify]; omega) (· + b * q.getD n 0)
  have a3 := getD_upd (a := ((chA q b n).modify n (· + q.getD n 0)).modify (keccakAlong n 1) (· + b * q.getD n 0)) (i := keccakAlong n 2) (by rw [Array.size_modify, Array.size_modify]; omega) (· + b * b * q.getD n 0)
  show (fun i ↦ (chA q b (n + 1)).getD i 0) = _
  rw [e, a3]
  have c2 : ∀ m, (((chA q b n).modify n (· + q.getD n 0)).modify (keccakAlong n 1) (· + b * q.getD n 0)).getD m 0 = _ := fun m ↦ congrFun a2 m
  have c1 : ∀ m, ((chA q b n).modify n (· + q.getD n 0)).getD m 0 = _ := fun m ↦ congrFun a1 m
  rw [c2, a2, c1, a1]
  rfl

/-- **After all positions** they are the next claim's batch weights. -/
theorem chF_end (q : Array E) (b : E) (i : Nat) : (chiWeights q b).getD i 0 = chF q b 1600 i := rfl

theorem clA_size (g : Nat → E) (n : Nat) : (clA g n).size = 320 := by
  induction n with
  | zero => exact Array.size_replicate
  | succ n ih =>
    unfold clA at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_modify, ih]

theorem clF_zero (g : Nat → E) (i : Nat) : clF g 0 i = 0 := by
  show (Array.replicate 320 (0 : E)).getD i 0 = 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem clF_succ (g : Nat → E) (n : Nat) : clF g (n + 1) = upd (clF g n) (64 * (n / 64 % 5) + n % 64) (clF g n (64 * (n / 64 % 5) + n % 64) + g n) := by
  have e : clA g (n + 1) = (clA g n).modify (64 * (n / 64 % 5) + n % 64) (· + g n) := by
    unfold clA
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  show (fun i ↦ (clA g (n + 1)).getD i 0) = _
  rw [e, getD_upd (by rw [clA_size]; omega)]
  rfl

/-- **The next claim's weights.** -/
theorem lt_get (w : Array E) : linearTranspose w = (List.range 1600).map (ltF (trF fun i ↦ w.getD i 0) (clF (trF fun i ↦ w.getD i 0) 1600)) := by
  have hg : ∀ j < 1600, (transposeG w).getD j 0 = trF (fun i ↦ w.getD i 0) j := fun j hj ↦ ofFn_get (fun j ↦ w.getD (64 * keccakPi (j / 64) + (j % 64 + keccakRho.getD (j / 64) 0) % 64) 0) hj
  have hc : ∀ n ≤ 1600, (List.range n).foldl (fun (c : Array E) j ↦ c.modify (64 * (j / 64 % 5) + j % 64) (· + (transposeG w).getD j 0)) (Array.replicate 320 0) = clA (trF fun i ↦ w.getD i 0) n := fun n hn ↦ by
    induction n with
    | zero => unfold clA; rw [List.range_zero, List.foldl_nil, List.foldl_nil]
    | succ n ih =>
      unfold clA at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih (by omega), hg n (by omega)]
  unfold linearTranspose columnSums
  simp only [show keccakBits = 1600 from rfl, hc 1600 (Nat.le_refl _)]
  apply List.map_congr_left
  intro j hj
  rw [hg j (List.mem_range.mp hj)]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.chF_succ
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.lt_get
