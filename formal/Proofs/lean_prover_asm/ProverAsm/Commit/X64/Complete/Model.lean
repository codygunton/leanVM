module

public import ProverAsm.Model.Merkle.Complete.Stage

/-!
# `MerkleBuilder::complete`'s model, step by step

What the machine proof of `complete` reads off the model `Builder.complete` one step at a time:

- `climbLevel_nodes`: one level of a climb, node by node: the parents `first / 2 ..` of level `j + 1`, each
  the hash of its children (unwritten if one is), every other node as it was;
- `climb_succ`: a climb one level further, its last level `climbLevel`;
- `Fuel`: the fuel `complete` needs from a group below the whole level: one per level left to the root,
  and one more for a group under four nodes, which arrives at its own level (`fuel_next`).
-/

@[expose] public section

namespace ProverAsm.Commit.X64.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

variable {π : KeccakState → KeccakState}

/-- A parent from its children: unwritten if either is. -/
def parentOf (π : KeccakState → KeccakState) (st : Builder) (j i : Nat) : Option Digest256 := do
  let l ← st.nodes j (2 * i)
  let r ← st.nodes j (2 * i + 1)
  pure (hashPair π l r)

/-- `climbLevel`'s loop writes level `j + 1` only. -/
theorem climbSteps_level (j first : Nat) :
    ∀ (ts : List Nat) (s : Builder), (ts.foldl (climbStep π j first) s).nodes j = s.nodes j
  | [], _ => rfl
  | t :: ts, s => by
    rw [List.foldl_cons, climbSteps_level j first ts]
    funext i
    simp only [climbStep, setNode]
    rw [ite_eq_right (by omega)]

/-- **One level of a climb, node by node.** -/
theorem climbLevel_nodes (st : Builder) (j first n j' i : Nat) :
    (st.climbLevel π j first n).nodes j' i =
      if j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + n / 2 then parentOf π st j i else st.nodes j' i := by
  rw [climbLevel_eq]
  suffices key : ∀ m, ((List.range m).foldl (climbStep π j first) st).nodes j' i =
      if j' = j + 1 ∧ first / 2 ≤ i ∧ i < first / 2 + m then parentOf π st j i else st.nodes j' i from key _
  intro m
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil]; split <;> first | rfl | omega
  | succ m ih =>
    have hj := climbSteps_level (π := π) j first (List.range m) st
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (climbStep π j first) st = s at ih hj
    simp only [climbStep, setNode]
    by_cases hq : j' = j + 1 ∧ i = first / 2 + m
    · obtain ⟨rfl, rfl⟩ := hq
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, by omega, by omega⟩]
      simp only [parentOf, hj]
    · rw [ite_eq_right hq, ih]
      split <;> split <;> first | rfl | omega

/-- **A climb one level further**: the level `level + t`'s nodes `first >>> t ..`, `n >>> t` of them. -/
theorem climb_succ : ∀ (t : Nat) (st : Builder) (level first n : Nat),
    st.climb π level first n (t + 1) =
      (st.climb π level first n t).climbLevel π (level + t) (first >>> t) (n >>> t)
  | 0, _, _, _, _ => rfl
  | t + 1, st, level, first, n => by
    show (st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) (t + 1) =
      ((st.climbLevel π level first n).climb π (level + 1) (first / 2) (n / 2) t).climbLevel π
        (level + (t + 1)) (first >>> (t + 1)) (n >>> (t + 1))
    rw [climb_succ t, show level + 1 + t = level + (t + 1) by omega, Nat.shiftRight_succ_inside,
      Nat.shiftRight_succ_inside, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

/-! ## The fuel -/

/-- The fuel `complete` needs from `n` nodes of `level` below the whole level of a tree of height `h`:
one per level to the root, one more under four nodes. -/
def Fuel (h level n fuel : Nat) : Prop := h - level + 1 + (if n < 8 then 1 else 0) ≤ fuel

end ProverAsm.Commit.X64.Complete

end
