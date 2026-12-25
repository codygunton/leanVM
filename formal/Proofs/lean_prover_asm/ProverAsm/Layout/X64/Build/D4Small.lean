module

public import ProverAsm.Layout.X64.Build.D4Walks
public import ProverAsm.Layout.X64.Build.D4Panic
public import ProverAsm.Layout.X64.Build.EdgeGen

/-!
# D4's walks: their leaves

`leafD4_cases`: a leaf `leafD4Ok` accepts is a stop at a panic's conditions, an edge `edgeGen` accepts with its
aliases (`alOk`), or a call. `leafD4_path`: a leaf of the small fill is a stop, an edge taking one of `alt4`'s ways
(its conditions holding, its ghosts the way's), or a leaf of D4's start under `bigC` at the dispatch's head. `leafD4_slots`: a leaf of
`cG4` holds the four slots' writes.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **A leaf of D4**: a stop carrying one of `panicsD4 A`'s conditions, an edge to D4's cut `B` that `edgeGen` and
`alOk` accept, or a call back at `A.ret` that `callD4` accepts. -/
theorem leafD4_cases {A : Cut2} {lf : Leaf} (h : leafD4Ok A lf = true) :
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧ stopPanic (panicsD4 A) lf = true) ∨
    (∃ j B, lf.stop = .at j ∧ cutD4 j = some B ∧ edgeGen A B lf.S = true ∧ alOk A B lf.S = true) ∨
    (∃ l r, lf.stop = .call l r ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ r = A.ret ∧ callD4 A l r lf.S = true) := by
  simp only [leafD4Ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg, hal⟩, hp⟩, -⟩, -⟩ := h
  rcases leafGen_cases hg with ⟨j, hj, hst, hr⟩ | ⟨j, B, hj, hB, he⟩ | ⟨l, r, hj, hr, hra, hc⟩ | ⟨j, -, hd⟩
  · exact .inl ⟨j, hj, hst, hr, hp⟩
  · refine .inr (.inl ⟨j, B, hj, hB, he, ?_⟩)
    simp only [alEdge, hj, hB] at hal
    exact hal
  · exact .inr (.inr ⟨l, r, hj, hr, hra, hc⟩)
  · cases hd

/-- A leaf `leafD4Ok` accepts passes `leafGen`. -/
theorem leafD4_gen {A : Cut2} {lf : Leaf} (h : leafD4Ok A lf = true) : leafGen cutD4 callD4 [] A lf = true := by
  simp only [leafD4Ok, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- **A leaf of the small fill** (`leafD4Ok` from one of its cuts): of D4's start under `bigC` at the dispatch's
head (`cH4`, 2174) writing only `lim4`, a stop, or an edge to D4's cut `B` taking one of `alt4`'s ways `p` (its
conditions among the leaf's, its ghosts `σE`'s), from D4's start writing only `lim4`. -/
theorem leafD4_path {A : Cut2} {lf : Leaf} (h : leafD4Ok A lf = true) (hA : A.i ∈ smallSrc) :
    (A.i = 2158 ∧ bigC ∈ lf.conds ∧ lf.stop = .at 2174 ∧ writesWithin lf.S lim4 = true) ∨
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites) ∨
    ∃ j B p, lf.stop = .at j ∧ cutD4 j = some B ∧ p ∈ alt4 A.i j ∧ (∀ c ∈ p.1, c ∈ lf.conds) ∧
      (∀ q ∈ p.2, sv (σE A B lf.S) q.1 = q.2) ∧ (A.i = 2158 → writesWithin lf.S lim4 = true) := by
  simp only [leafD4Ok, Bool.and_eq_true] at h
  have hb := h.1.2
  have hA' : smallSrc.contains A.i = true := List.contains_iff_mem.mpr hA
  simp only [pathOk, hA', Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · exact .inl ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
  · revert hb
    cases hst : lf.stop with
    | «at» j =>
      intro hb
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hb
      rcases hb with hb | hb
      · exact .inr (.inl ⟨j, rfl, hb⟩)
      · revert hb
        cases hB : cutD4 j with
        | none => intro hb; cases hb
        | some B =>
          intro hb
          simp only [wayOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.contains_iff_mem,
            beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
          obtain ⟨⟨p, hp, hc, hg⟩, hw⟩ := hb
          refine .inr (.inr ⟨j, B, p, rfl, hB, hp, hc, hg, fun h0 => ?_⟩)
          rcases hw with hw | hw
          · exact absurd h0 hw
          · exact hw
    | _ => intro hb; simp at hb

/-- **A leaf of `cG4` holds the slots' writes** (`slots4`). -/
theorem leafD4_slots {lf : Leaf} (h : leafD4Ok cG4 lf = true) :
    ∀ q ∈ slots4, ∀ i < 8, findWrite q.1 i lf.S.mem = some (q.2, i) := by
  simp only [leafD4Ok, Bool.and_eq_true] at h
  have hs := h.2
  simp only [slotsOk4, show cG4.i = 2370 from rfl, bne_self_eq_false, Bool.false_or, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hs
  exact hs

/-- **A ghost an edge gives as a value** is that value in the source's environment. -/
theorem gOf_of_sv [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : sv σ j = v) (env : Env) :
    gOf σ env j = v.eval env := by
  unfold gOf
  rw [h]

end

end ProverAsm.Layout.X64.Build
