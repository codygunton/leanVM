module

public import ProverAsm.Whir.Open.Terms.Edit
import ProverAsm.Heavy

/-!
# The patterns with other claims in one of them

`claims_perm`: the blocks of the patterns, that of pattern `i`'s claims first. `patterns_claims`: the patterns after a change of the `Vec` of pattern `i`'s claims.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen

@[expose] public section

/-- The blocks of a `Pattern` but that of its claims. -/
def unclaimed (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) := vecBlock d a 32 ++ vecBlock d (off a 48) 192 ++ vecBlock d (off a 72) 192 ++ vecBlock d (off a 96) 1

/-- The blocks of `n` patterns but those of the patterns' buffer and of pattern `i`'s claims. -/
def claimsRest (d : DataMem) (v : BitVec 64) (i n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun j ↦ if j = i then unclaimed d (elemAt d v j) else patternBlocks d (elemAt d v j)

end

public section

variable {d d' : DataMem} {v p : BitVec 64} {ps : List Pattern} {i : Nat}

/-- One entry of a `flatMap` gives `x` more, in any order. -/
theorem flatMap_perm_one {α : Type} [BEq α] [LawfulBEq α] {f g : Nat → List α} {x : List α} {i : Nat} (hi : (f i).Perm (x ++ g i)) (hj : ∀ j, j ≠ i → f j = g j) :
    ∀ n, i < n → ((List.range n).flatMap f).Perm (x ++ (List.range n).flatMap g)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
    by_cases hn : i = n
    · subst hn
      rw [List.flatMap_congr fun j hj' ↦ hj j (Nat.ne_of_lt (List.mem_range.mp hj'))]
      exact (hi.append_left _).trans (perm_swap _ _ _)
    · rw [hj n (Ne.symm hn), ← List.append_assoc]
      exact (flatMap_perm_one hi hj n (by omega)).append_right _

theorem claims_perm (d : DataMem) (v : BitVec 64) {i n : Nat} (hi : i < n) :
    (patternsBlocks d v n).Perm (vecBlock d (off (elemAt d v i) 24) 8 ++ (vecBlock d v 120 ++ claimsRest d v i n)) := by
  unfold patternsBlocks claimsRest
  refine (List.Perm.append_left _ (flatMap_perm_one (x := vecBlock d (off (elemAt d v i) 24) 8) ?_ (fun j hj ↦ ?_) n hi)).trans (perm_swap _ _ _)
  · rw [ite_eq_left rfl]
    unfold patternBlocks unclaimed
    simp only [List.append_assoc]
    exact perm_swap _ _ _
  · rw [ite_eq_right hj]

/-- **The patterns with other claims in pattern `i`**: its `Vec` of them is another, the other bytes of the patterns' buffer and the other blocks are the same. -/
theorem patterns_claims (h : VecOfAt d v p 120 8 (PatternAt d) ps) (hi : i < ps.length) (he : Eqs d d' v 24) (hb : Hole d d' p (120 * ps.length) (120 * i + 24) (120 * i + 48))
    (ho : OwnSame (claimsRest d v i ps.length) d d') {cs : List Nat} (ha : ∃ q, VecOfAt d' (off (elemAt d v i) 24) q 8 8 (UsizeAt d') cs) :
    VecOfAt d' v p 120 8 (PatternAt d') (ps.set i { ps[i] with claims := cs }) ∧ claimsRest d' v i ps.length = claimsRest d v i ps.length := by
  have mem : ∀ j < ps.length, ∀ b ∈ (if j = i then unclaimed d (elemAt d v j) else patternBlocks d (elemAt d v j)), b ∈ claimsRest d v i ps.length := fun j hj b hb ↦
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩
  have eo : ∀ j < ps.length, j ≠ i → Eqs d d' (elemAt d v j) 120 := fun j hj hn ↦ by
    rw [h.base j rfl]
    exact hb.eqs (by omega) (by omega)
  have ei : Eqs d d' (elemAt d v i) 24 := by
    rw [h.base i rfl]
    exact hb.eqs (by omega) (by omega)
  have et : ∀ o k, 48 ≤ o → o + k ≤ 120 → Eqs d d' (off (elemAt d v i) o) k := fun o k h1 h2 ↦ by
    rw [h.base i rfl, off_off]
    exact hb.eqs (by omega) (by omega)
  obtain ⟨⟨cap, h0, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := id h
  refine ⟨⟨⟨cap, (he.mono (by omega)).usize h0, by rw [List.length_set]; exact h1, h2⟩, (he.sub (by omega)).usize h3, by rw [List.length_set]; exact (he.sub (by omega)).usize h4, h5, h6,
    by rw [List.length_set]; exact h7, fun j hj ↦ ?_⟩, ?_⟩
  · rw [List.length_set] at hj
    rw [← h.base j rfl, List.getElem_set]
    have hx := h8 j hj
    rw [← h.base j rfl] at hx
    by_cases e : i = j
    · subst e
      rw [ite_eq_left rfl]
      have o4 : OwnSame (unclaimed d (elemAt d v i)) d d' := ho.sub fun b hb ↦ mem i hj b (by rw [ite_eq_left rfl]; exact hb)
      simp only [unclaimed, ownSame_append] at o4
      obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := o4
      obtain ⟨⟨p1, x1⟩, -, x3, x4, ⟨p5, x5⟩⟩ := hx
      exact ⟨⟨p1, vec_keep_plain x1 ei o1 fun _ _ h hx ↦ factorAt_keep h hx⟩, ha, x3.keep (planar8_length _) (et 48 24 (by omega) (by omega)) o2, x4.keep (pairs8_length _) (et 72 24 (by omega) (by omega)) o3,
        ⟨p5, vec_keep_plain x5 (et 96 24 (by omega) (by omega)) o4 fun _ _ h hx ↦ boolAt_keep h hx⟩⟩
    · rw [ite_eq_right e]
      exact hx.keep (eo j hj (Ne.symm e)) (ho.sub fun b hb ↦ mem j hj b (by rw [ite_eq_right (Ne.symm e)]; exact hb))
  · unfold claimsRest
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj := List.mem_range.mp hj
    rw [elemAt_same he]
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold unclaimed
      rw [vecBlock_same ei, vecBlock_same (et 48 24 (by omega) (by omega)), vecBlock_same (et 72 24 (by omega) (by omega)), vecBlock_same (et 96 24 (by omega) (by omega))]
    · rw [ite_eq_right e, ite_eq_right e, patternBlocks_same (eo j hj e)]

end

#guard_axioms claims_perm
#guard_axioms patterns_claims

end ProverAsm.Whir.Open
