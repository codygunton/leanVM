module

public import ProverAsm.Whir.Open.Terms.Keep
import ProverAsm.Heavy

/-!
# The terms with one part replaced

Each step of the opening that builds the terms changes one `Vec` of them. For that `Vec`, `…Rest` are the blocks of the other parts.

- `gammaRest`, `rangesRest`, `patternsRest`, `ringsRest`, with the lemmas `…_perm`: the blocks of the terms are those of the part and the rest.
- `TermsAt.set_gamma`, `set_ranges`, `set_patterns`, `set_rings`: the terms in a memory where the part's 24 bytes and its blocks changed and the rest did not.
- `vec_snoc`: a `Vec` with one more element. `patternsBlocks_succ`, `ringsBlocks_succ`: the blocks then.
- `patterns_active`: the patterns with the active blocks of one replaced. `activeRest`, `active_perm`: the blocks without that one's.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The `n` bytes from `a` are the same but those from `lo` to `hi`. -/
def Hole (d d' : DataMem) (a : BitVec 64) (n lo hi : Nat) : Prop := ∀ i < n, ¬ (lo ≤ i ∧ i < hi) → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

def gammaRest (d : DataMem) (a : BitVec 64) (np nr : Nat) : List (BitVec 64 × Nat) := vecBlock d (off a 24) 16 ++ (patternsBlocks d (off a 48) np ++ (ringsBlocks d (off a 72) nr ++ vecBlock d (off a 96) 1))
def rangesRest (d : DataMem) (a : BitVec 64) (np nr : Nat) : List (BitVec 64 × Nat) := vecBlock d a 24 ++ (patternsBlocks d (off a 48) np ++ (ringsBlocks d (off a 72) nr ++ vecBlock d (off a 96) 1))
def patternsRest (d : DataMem) (a : BitVec 64) (nr : Nat) : List (BitVec 64 × Nat) := vecBlock d a 24 ++ (vecBlock d (off a 24) 16 ++ (ringsBlocks d (off a 72) nr ++ vecBlock d (off a 96) 1))
def ringsRest (d : DataMem) (a : BitVec 64) (np : Nat) : List (BitVec 64 × Nat) := vecBlock d a 24 ++ (vecBlock d (off a 24) 16 ++ (patternsBlocks d (off a 48) np ++ vecBlock d (off a 96) 1))

/-- The blocks of the pattern at `a` but its active blocks. -/
def quietBlocks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) := vecBlock d a 32 ++ vecBlock d (off a 24) 8 ++ vecBlock d (off a 48) 192 ++ vecBlock d (off a 72) 192

/-- The blocks of `n` patterns in the `Vec` at `v`, without the `Vec`'s and the active blocks of pattern `i`. -/
def activeRest (d : DataMem) (v : BitVec 64) (i n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun j ↦ if j = i then quietBlocks d (elemAt d v j) else patternBlocks d (elemAt d v j)

end

public section

section
variable {d d' : DataMem} {a : BitVec 64} {T : Terms}

theorem Hole.eqs {n lo hi o k : Nat} (h : Hole d d' a n lo hi) (ho : o + k ≤ n) (hc : o + k ≤ lo ∨ hi ≤ o) : Eqs d d' (off a o) k := fun i hi ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) (by omega)

theorem off_zero (x : BitVec 64) : off x 0 = x := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem Hole.eqs0 {n lo hi k : Nat} (h : Hole d d' a n lo hi) (ho : k ≤ n) (hc : k ≤ lo) : Eqs d d' a k := fun i hi ↦ h i (by omega) (by omega)

theorem perm_swap {α : Type} [BEq α] [LawfulBEq α] (x y z : List α) : (x ++ (y ++ z)).Perm (y ++ (x ++ z)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

theorem gamma_perm (d : DataMem) (a : BitVec 64) (np nr : Nat) : (termsBlocks d a np nr).Perm (vecBlock d a 24 ++ gammaRest d a np nr) := termsBlocks_perm d a np nr

theorem ranges_perm (d : DataMem) (a : BitVec 64) (np nr : Nat) : (termsBlocks d a np nr).Perm (vecBlock d (off a 24) 16 ++ rangesRest d a np nr) :=
  (termsBlocks_perm d a np nr).trans (perm_swap _ _ _)

theorem patterns_perm (d : DataMem) (a : BitVec 64) (np nr : Nat) : (termsBlocks d a np nr).Perm (patternsBlocks d (off a 48) np ++ patternsRest d a nr) :=
  (termsBlocks_perm d a np nr).trans (((perm_swap _ _ _).append_left _).trans (perm_swap _ _ _))

theorem rings_perm (d : DataMem) (a : BitVec 64) (np nr : Nat) : (termsBlocks d a np nr).Perm (ringsBlocks d (off a 72) nr ++ ringsRest d a np) :=
  (termsBlocks_perm d a np nr).trans ((((perm_swap _ _ _).append_left _).append_left _).trans (((perm_swap _ _ _).append_left _).trans (perm_swap _ _ _)))

/-- **Another `gamma`.** -/
theorem _root_.ProverAsm.Contract.Whir.TermsAt.set_gamma (h : TermsAt d a T) (he : Hole d d' a 136 0 24) (ho : OwnSame (gammaRest d a T.patterns.length T.rings.length) d d') {g : Array E}
    (hg : VecEOf d' a g.toList) : TermsAt d' a { T with gamma := g } ∧ gammaRest d' a T.patterns.length T.rings.length = gammaRest d a T.patterns.length T.rings.length := by
  obtain ⟨-, ⟨p2, h2⟩, ⟨p3, h3⟩, ⟨p4, h4⟩, ⟨p5, h5⟩, h6, h7⟩ := h
  simp only [gammaRest, ownSame_append] at ho ⊢
  obtain ⟨o2, o3, o4, o5⟩ := ho
  have e2 := he.eqs (o := 24) (k := 24) (by omega) (by omega)
  have e5 := he.eqs (o := 96) (k := 24) (by omega) (by omega)
  obtain ⟨k3, b3⟩ := patterns_keep h3 (he.eqs (by omega) (by omega)) o3
  obtain ⟨k4, b4⟩ := rings_keep h4 (he.eqs (by omega) (by omega)) o4
  refine ⟨⟨hg, ⟨p2, vec_keep_plain h2 e2 o2 fun _ _ h hx ↦ rangeAt_keep h hx⟩, ⟨p3, k3⟩, ⟨p4, k4⟩, ⟨p5, vec_keep_plain h5 e5 o5 fun _ _ h hx ↦ boolAt_keep h hx⟩,
    (he.eqs (by omega) (by omega)).usize h6, (he.eqs (by omega) (by omega)).usize h7⟩, ?_⟩
  rw [vecBlock_same e2, b3, b4, vecBlock_same e5]

/-- **Other ranges.** -/
theorem _root_.ProverAsm.Contract.Whir.TermsAt.set_ranges (h : TermsAt d a T) (he : Hole d d' a 136 24 48) (ho : OwnSame (rangesRest d a T.patterns.length T.rings.length) d d') {rs : List (Nat × Nat)}
    (hr : ∃ ptr, VecOfAt d' (off a 24) ptr 16 8 (fun p r ↦ UsizeAt d' p r.1 ∧ UsizeAt d' (off p 8) r.2) rs) :
    TermsAt d' a { T with ranges := rs } ∧ rangesRest d' a T.patterns.length T.rings.length = rangesRest d a T.patterns.length T.rings.length := by
  obtain ⟨h1, -, ⟨p3, h3⟩, ⟨p4, h4⟩, ⟨p5, h5⟩, h6, h7⟩ := h
  simp only [rangesRest, ownSame_append] at ho ⊢
  obtain ⟨o1, o3, o4, o5⟩ := ho
  have e1 := he.eqs0 (k := 24) (by omega) (by omega)
  have e5 := he.eqs (o := 96) (k := 24) (by omega) (by omega)
  obtain ⟨k3, b3⟩ := patterns_keep h3 (he.eqs (by omega) (by omega)) o3
  obtain ⟨k4, b4⟩ := rings_keep h4 (he.eqs (by omega) (by omega)) o4
  refine ⟨⟨h1.keep e1 o1, hr, ⟨p3, k3⟩, ⟨p4, k4⟩, ⟨p5, vec_keep_plain h5 e5 o5 fun _ _ h hx ↦ boolAt_keep h hx⟩,
    (he.eqs (by omega) (by omega)).usize h6, (he.eqs (by omega) (by omega)).usize h7⟩, ?_⟩
  rw [vecBlock_same e1, b3, b4, vecBlock_same e5]

/-- **Other patterns.** -/
theorem _root_.ProverAsm.Contract.Whir.TermsAt.set_patterns (h : TermsAt d a T) (he : Hole d d' a 136 48 72) (ho : OwnSame (patternsRest d a T.rings.length) d d') {ps : List Pattern}
    (hr : ∃ ptr, VecOfAt d' (off a 48) ptr 120 8 (PatternAt d') ps) : TermsAt d' a { T with patterns := ps } ∧ patternsRest d' a T.rings.length = patternsRest d a T.rings.length := by
  obtain ⟨h1, ⟨p2, h2⟩, -, ⟨p4, h4⟩, ⟨p5, h5⟩, h6, h7⟩ := h
  simp only [patternsRest, ownSame_append] at ho ⊢
  obtain ⟨o1, o2, o4, o5⟩ := ho
  have e1 := he.eqs0 (k := 24) (by omega) (by omega)
  have e2 := he.eqs (o := 24) (k := 24) (by omega) (by omega)
  have e5 := he.eqs (o := 96) (k := 24) (by omega) (by omega)
  obtain ⟨k4, b4⟩ := rings_keep h4 (he.eqs (by omega) (by omega)) o4
  refine ⟨⟨h1.keep e1 o1, ⟨p2, vec_keep_plain h2 e2 o2 fun _ _ h hx ↦ rangeAt_keep h hx⟩, hr, ⟨p4, k4⟩, ⟨p5, vec_keep_plain h5 e5 o5 fun _ _ h hx ↦ boolAt_keep h hx⟩,
    (he.eqs (by omega) (by omega)).usize h6, (he.eqs (by omega) (by omega)).usize h7⟩, ?_⟩
  rw [vecBlock_same e1, vecBlock_same e2, b4, vecBlock_same e5]

/-- **Other rings.** -/
theorem _root_.ProverAsm.Contract.Whir.TermsAt.set_rings (h : TermsAt d a T) (he : Hole d d' a 136 72 96) (ho : OwnSame (ringsRest d a T.patterns.length) d d') {rs : List Ring}
    (hr : ∃ ptr, VecOfAt d' (off a 72) ptr 120 8 (RingAt d') rs) : TermsAt d' a { T with rings := rs } ∧ ringsRest d' a T.patterns.length = ringsRest d a T.patterns.length := by
  obtain ⟨h1, ⟨p2, h2⟩, ⟨p3, h3⟩, -, ⟨p5, h5⟩, h6, h7⟩ := h
  simp only [ringsRest, ownSame_append] at ho ⊢
  obtain ⟨o1, o2, o3, o5⟩ := ho
  have e1 := he.eqs0 (k := 24) (by omega) (by omega)
  have e2 := he.eqs (o := 24) (k := 24) (by omega) (by omega)
  have e5 := he.eqs (o := 96) (k := 24) (by omega) (by omega)
  obtain ⟨k3, b3⟩ := patterns_keep h3 (he.eqs (by omega) (by omega)) o3
  refine ⟨⟨h1.keep e1 o1, ⟨p2, vec_keep_plain h2 e2 o2 fun _ _ h hx ↦ rangeAt_keep h hx⟩, ⟨p3, k3⟩, hr, ⟨p5, vec_keep_plain h5 e5 o5 fun _ _ h hx ↦ boolAt_keep h hx⟩,
    (he.eqs (by omega) (by omega)).usize h6, (he.eqs (by omega) (by omega)).usize h7⟩, ?_⟩
  rw [vecBlock_same e1, vecBlock_same e2, b3, vecBlock_same e5]

end

/-! ## One more element -/

section
variable {α : Type} {d : DataMem} {a p : BitVec 64} {size align : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} {x : α}

theorem vec_snoc {cap : Nat} (h0 : UsizeAt d a cap) (hc : xs.length < cap) (hc' : cap < 2 ^ 63) (h8 : UsizeAt d (off a 8) p.toNat) (h16 : UsizeAt d (off a 16) (xs.length + 1)) (hp : p ≠ 0)
    (ha : p.toNat % align = 0) (hw : NoWrap p (size * (xs.length + 1))) (ho : ∀ i (hi : i < xs.length), elem (off p (size * i)) xs[i]) (hx : elem (off p (size * xs.length)) x) :
    VecOfAt d a p size align elem (xs ++ [x]) := by
  refine ⟨⟨cap, h0, by simpa using hc, hc'⟩, h8, by simpa using h16, hp, ha, by simpa using hw, fun i hi ↦ ?_⟩
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact ho i h
  · obtain rfl : i = xs.length := by simp at hi; omega
    rw [List.getElem_concat_length rfl]
    exact hx

theorem patternsBlocks_succ (d : DataMem) (v : BitVec 64) (n : Nat) : patternsBlocks d v (n + 1) = patternsBlocks d v n ++ patternBlocks d (elemAt d v n) := by
  unfold patternsBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

theorem ringsBlocks_succ (d : DataMem) (v : BitVec 64) (n : Nat) : ringsBlocks d v (n + 1) = ringsBlocks d v n ++ ringBlocks d (elemAt d v n) := by
  unfold ringsBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

end

/-! ## The active blocks of one pattern -/

section
variable {d d' : DataMem} {v p : BitVec 64} {ps : List Pattern} {i : Nat}

/-- One entry of a `flatMap` gives `x` more. -/
theorem flatMap_one {α : Type} [BEq α] [LawfulBEq α] {f g : Nat → List α} {x : List α} {i : Nat} (hi : f i = g i ++ x) (hj : ∀ j, j ≠ i → f j = g j) :
    ∀ n, i < n → ((List.range n).flatMap f).Perm (x ++ (List.range n).flatMap g)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
    by_cases hn : i = n
    · subst hn
      rw [hi, List.flatMap_congr fun j hj' ↦ hj j (Nat.ne_of_lt (List.mem_range.mp hj')), ← List.append_assoc]
      exact List.perm_append_comm
    · rw [hj n (Ne.symm hn), ← List.append_assoc]
      exact (flatMap_one hi hj n (by omega)).append_right _

theorem active_perm (d : DataMem) (v : BitVec 64) {i n : Nat} (hi : i < n) :
    (patternsBlocks d v n).Perm (vecBlock d v 120 ++ (vecBlock d (off (elemAt d v i) 96) 1 ++ activeRest d v i n)) := by
  unfold patternsBlocks activeRest
  refine List.Perm.append_left _ (flatMap_one ?_ (fun j hj ↦ ?_) n hi)
  · rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hj]

/-- **The patterns with other active blocks in pattern `i`**: its `Vec` of them is another, the other bytes of the patterns' buffer and the other blocks are the same. -/
theorem patterns_active (h : VecOfAt d v p 120 8 (PatternAt d) ps) (hi : i < ps.length) (he : Eqs d d' v 24) (hb : Hole d d' p (120 * ps.length) (120 * i + 96) (120 * i + 120))
    (ho : OwnSame (activeRest d v i ps.length) d d') {act : Array Bool} (ha : ∃ q, VecOfAt d' (off (elemAt d v i) 96) q 1 1 (BoolAt d') act.toList) :
    VecOfAt d' v p 120 8 (PatternAt d') (ps.set i { ps[i] with active := act }) ∧ activeRest d' v i ps.length = activeRest d v i ps.length := by
  have mem : ∀ j < ps.length, ∀ b ∈ (if j = i then quietBlocks d (elemAt d v j) else patternBlocks d (elemAt d v j)), b ∈ activeRest d v i ps.length := fun j hj b hb ↦
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩
  have eo : ∀ j < ps.length, j ≠ i → Eqs d d' (elemAt d v j) 120 := fun j hj hn ↦ by
    rw [h.base j rfl]
    exact hb.eqs (by omega) (by omega)
  have ei : Eqs d d' (elemAt d v i) 96 := by
    rw [h.base i rfl]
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
      have o4 : OwnSame (quietBlocks d (elemAt d v i)) d d' := ho.sub fun b hb ↦ mem i hj b (by rw [ite_eq_left rfl]; exact hb)
      simp only [quietBlocks, ownSame_append] at o4
      obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := o4
      obtain ⟨⟨p1, x1⟩, ⟨p2, x2⟩, x3, x4, -⟩ := hx
      exact ⟨⟨p1, vec_keep_plain x1 (ei.mono (by omega)) o1 fun _ _ h hx ↦ factorAt_keep h hx⟩, ⟨p2, vec_keep_plain x2 (ei.sub (by omega)) o2 fun _ _ h hx ↦ h.usize hx⟩,
        x3.keep (planar8_length _) (ei.sub (by omega)) o3, x4.keep (pairs8_length _) (ei.sub (by omega)) o4, ha⟩
    · rw [ite_eq_right e]
      exact hx.keep (eo j hj (Ne.symm e)) (ho.sub fun b hb ↦ mem j hj b (by rw [ite_eq_right (Ne.symm e)]; exact hb))
  · unfold activeRest
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj := List.mem_range.mp hj
    rw [elemAt_same he]
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold quietBlocks
      rw [vecBlock_same (ei.mono (by omega)), vecBlock_same (ei.sub (o := 24) (by omega)), vecBlock_same (ei.sub (o := 48) (by omega)), vecBlock_same (ei.sub (o := 72) (by omega))]
    · rw [ite_eq_right e, ite_eq_right e, patternBlocks_same (eo j hj e)]

end

#guard_axioms TermsAt.set_ranges
#guard_axioms patterns_active

end

end ProverAsm.Whir.Open
