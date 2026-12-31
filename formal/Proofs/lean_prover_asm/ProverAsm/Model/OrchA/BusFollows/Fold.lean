module

public import ProverAsm.Model.OrchA.BusFollows.Sizes
public import ProverAsm.Model.Bus.Balance.Equiv
import Mathlib.Tactic.IntervalCases

/-!
# The three sides' forms, from the walks

`Rel s F V` (`Side.lean`): the Rust's forms agree with the verifier's on side `s`. Here: the
verifier's folds of `vstep` keep the shape and the other sides (`vfold_shape`, `vfold_other`); fresh
forms agree with fresh forms (`rel_init`); one side's two walks end in agreeing forms (`rel_side`),
for the push, pull and count sides alike; and three agreeing sides are `busRelA`'s clauses on
forms (`busRelA_of`).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Orch

@[expose] public section

theorem tables_length : tables.length = 6 := by rfl

/-- The verifier's forms: six tables, three sides each. -/
def Shape (V : List (List Form)) : Prop := V.length = 6 ∧ ∀ t < 6, (V.getD t []).length = 3

theorem vfold_shape (s : Nat) (w : List E) (β : E) :
    ∀ (L : List (E × BusBlock)) (V : List (List Form)), Shape V → Shape (L.foldl (vstep s w β) V)
  | [], _, h => h
  | p :: L, V, h => vfold_shape s w β L _
      ⟨by rw [length_vstep]; exact h.1, fun t ht ↦ by rw [vstep_row_length]; exact h.2 t ht⟩

theorem vfold_other (s s' : Nat) (hs : s ≠ s') (w : List E) (β : E) :
    ∀ (L : List (E × BusBlock)) (V : List (List Form)) (t : Nat),
      ((L.foldl (vstep s w β) V).getD t []).getD s' {} = (V.getD t []).getD s' {}
  | [], _, _ => rfl
  | p :: L, V, t => by
    rw [List.foldl_cons, vfold_other s s' hs w β L _ t, vstep_other s s' hs]

/-- Agreement moves to forms of the same shape that agree on the side. -/
theorem rel_congr {s : Nat} {F : Array Bus.Balance.BusForm} {V V' : List (List Form)} (h : Rel s F V)
    (hV' : Shape V') (heq : ∀ t, (V'.getD t []).getD s {} = (V.getD t []).getD s {}) : Rel s F V' :=
  ⟨h.1, hV'.1, hV'.2, fun t ht ↦ by rw [heq t]; exact h.2.2.2 t ht⟩

theorem bev_new (col : Nat → E) (n : Nat) : bev col (Bus.Balance.BusForm.new n) = 0 := by
  have : ∀ (l : List E) (k : Nat), (∀ x ∈ l, x = 0) →
      ((l.zipIdx k).map fun ci ↦ ci.1 * col ci.2).sum = 0 := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro k h
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih _ fun y hy ↦ h y (by simp [hy]),
        h x (by simp)]
      simp
  rw [bev_eq]
  simp only [Bus.Balance.BusForm.new, List.map_nil, List.sum_nil, add_zero, zero_add]
  exact this _ _ fun x hx ↦ (List.mem_replicate.1 (by simpa using hx)).2

theorem wd_new (n : Nat) : Wd n (Bus.Balance.BusForm.new n) := by
  simp [Wd, Bus.Balance.BusForm.new]

/-- Fresh forms agree with forms empty on the side. -/
theorem rel_init (s : Nat) (V : List (List Form)) (hV : Shape V) (h0 : ∀ t, (V.getD t []).getD s {} = {}) :
    Rel s (Bus.Balance.tableSpans.map fun t ↦ Bus.Balance.BusForm.new t.2).toArray V := by
  have hl : Bus.Balance.tableSpans.length = 6 := by rfl
  refine ⟨by simp [hl], hV.1, hV.2, fun t ht ↦ ?_⟩
  have ht6 : t < 6 := by simpa [hl] using ht
  have hw : (Bus.Balance.tableSpans[t]'(by omega)).2 = widthOf t := by
    interval_cases t <;> rfl
  simp only [List.getElem_toArray, List.getElem_map, hw]
  exact ⟨wd_new _, fun col ↦ by rw [bev_new, h0, evaluate_empty]⟩

/-! ## One side -/

/-- A side's forms after `decompose_prove`'s walk over `blocks`, from `forms`. -/
def walkForms (lay : Bus.Balance.LeafLayout) (zeta w : List E) (beta : E)
    (owners : List (Option (Nat × Nat))) (claims : List LeanVM.Protocol.Verifier.ColumnClaim)
    (blocks : List Bus.Balance.Block) (forms : Array Bus.Balance.BusForm) : Array Bus.Balance.BusForm :=
  (blocks.zipIdx.foldl (Bus.Balance.decomposeStep lay zeta w beta owners claims) (forms, [])).1

/-- **One side's two walks**: the Rust's `decompose_prove` over the framework's blocks, then the
tables' (the framework's blocks own nothing, `ownersOf n`), and the verifier's `accumulateSide`
over the side's table blocks, end in forms that agree, from forms that agree. The layout `lay` is
the one `stackOffsets` makes of the side's log-sizes, of the GKR point's depth. -/
theorem rel_side (s : Nat) (hs : s < 3) (n : Nat) (fw : List Bus.Balance.Block) (hfw : fw.length = n)
    (fwLogs : List Nat) (hfwLogs : fwLogs.length = n) (blocks : List BusBlock)
    (hb : ∀ b ∈ blocks, BlockOK b) (lay : Bus.Balance.LeafLayout) (zeta w wV : List E)
    (hw : ∀ i, w.getD i 0 = wV.getD i 0) (beta : E) (claims : List LeanVM.Protocol.Verifier.ColumnClaim)
    (hoff : lay.offsets = (stackOffsets (sideLogs fwLogs blocks)).1) (hmu : lay.mu = zeta.length)
    (F0 : Array Bus.Balance.BusForm) (V : List (List Form)) (hV : Rel s F0 V)
    (fps : List E) (tv : E) :
    Rel s (walkForms lay zeta w beta (Bus.Balance.ownersOf n blocks) claims
        (fw ++ blocks.map Bus.Balance.tableBlock) F0)
      (accumulateSide V s blocks (busLayout fwLogs blocks) fps wV beta zeta tv).1 := by
  rw [accumulateSide_fst, walkForms, List.zipIdx_append, List.foldl_append, hfw, Nat.zero_add]
  refine rel_fold s hs lay zeta w wV hw beta _ claims blocks n _ _ V hb
    (by simp [length_tables_busLayout]) (fun k hk ↦ ownersOf_tbl n blocks k hk) (fun k hk ↦ ?_) ?_
  · have := eqAbove_tables fwLogs blocks zeta k hk
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [this]
    rw [hfwLogs, eqHiOf, hoff, hmu]
    simp only [List.getD_eq_getElem?_getD]
  · rw [fold_framework lay zeta w beta _ claims fw 0 (F0, []) fun k hk ↦ ownersOf_fw n blocks k (hfw ▸ hk)]
    exact hV

/-! ## The three sides -/

theorem rel_out {s : Nat} {F : Array Bus.Balance.BusForm} {V : List (List Form)} (h : Rel s F V)
    (t : Nat) (ht : t < tables.length) :
    (∀ col, busFormEval ((F.toList.map busFormOf).getD t default) col =
        ((V.getD t []).getD s {}).evaluate col) ∧
      ((F.toList.map busFormOf).getD t default).coeffs.length = (tables.getD t default).width ∧
        ∀ p ∈ ((F.toList.map busFormOf).getD t default).prods,
          p.1 < (tables.getD t default).width ∧ p.2.1 < (tables.getD t default).width := by
  have ht' : t < F.size := by rw [h.1, ← tables_length]; exact ht
  obtain ⟨hw, hev⟩ := h.2.2.2 t ht'
  have e : (F.toList.map busFormOf).getD t default = busFormOf F[t] := by
    simp [List.getD_eq_getElem?_getD, ht']
  rw [e]
  exact ⟨hev, by have := hw.1; simp only [widthOf] at this; simpa [busFormOf] using this,
    fun p hp ↦ hw.2 p hp⟩

/-- **The relation on the three sides' forms**, from the three sides' agreements. -/
theorem busRelA_of (a : BusResult) (p : Bus.Balance.BusProof) (hc : p.claims = a.claims)
    (hp : p.point = a.point) (F0 F1 F2 : Array Bus.Balance.BusForm) (hF : p.forms = [F0, F1, F2])
    (r0 : Rel 0 F0 a.forms) (r1 : Rel 1 F1 a.forms) (r2 : Rel 2 F2 a.forms) :
    busRelA a (busProofOf p) := by
  refine ⟨by simp [busProofOf, hc], hp, fun s hs t ht col ↦ ?_, fun s hs t ht ↦ ?_⟩
  · have hs3 : s < 3 := hs
    interval_cases s
    · simpa [busProofOf, hF] using (rel_out r0 t ht).1 col
    · simpa [busProofOf, hF] using (rel_out r1 t ht).1 col
    · simpa [busProofOf, hF] using (rel_out r2 t ht).1 col
  · have hs3 : s < 3 := hs
    interval_cases s
    · simpa [busProofOf, hF] using (rel_out r0 t ht).2
    · simpa [busProofOf, hF] using (rel_out r1 t ht).2
    · simpa [busProofOf, hF] using (rel_out r2 t ht).2

end

end ProverAsm.Model.OrchA.BusFollows
