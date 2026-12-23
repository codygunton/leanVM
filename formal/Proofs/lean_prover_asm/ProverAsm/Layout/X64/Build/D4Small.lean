module

public import ProverAsm.Layout.X64.Build.D4Walks
public import ProverAsm.Layout.X64.Build.D4Panic
public import ProverAsm.Layout.X64.Build.EdgeGen

/-!
# D4's walks: their leaves

`leafD4_cases`: a leaf `leafD4Ok` accepts is a stop at a panic's conditions, an edge `edgeGen` accepts with its
aliases (`alOk`) and the small fill's ghosts (`smallOk`), or a call. `walkD4`: a walk of D4 reduces to them.
`gx4_val`: the ghosts an edge of the small fill gives, one of `gx4`'s values each.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **A leaf of D4**: a stop carrying one of `panicsD4 A`'s conditions, an edge to D4's cut `B` that `edgeGen`, `alOk`
and `smallOk` accept, or a call back at `A.ret` that `callD4` accepts. -/
theorem leafD4_cases {A : Cut2} {lf : Leaf} (h : leafD4Ok A lf = true) :
    (∃ j, lf.stop = .at j ∧ j ∈ stopSites ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧ stopPanic (panicsD4 A) lf = true) ∨
    (∃ j B, lf.stop = .at j ∧ cutD4 j = some B ∧ edgeGen A B lf.S = true ∧ alOk A B lf.S = true ∧
      smallOk cutD4 A lf = true) ∨
    (∃ l r, lf.stop = .call l r ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ r = A.ret ∧ callD4 A l r lf.S = true) := by
  simp only [leafD4Ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, hal⟩, hp⟩, hs⟩ := h
  rcases leafGen_cases hg with ⟨j, hj, hst, hr⟩ | ⟨j, B, hj, hB, he⟩ | ⟨l, r, hj, hr, hra, hc⟩ | ⟨j, -, hd⟩
  · exact .inl ⟨j, hj, hst, hr, hp⟩
  · refine .inr (.inl ⟨j, B, hj, hB, he, ?_, hs⟩)
    simp only [alEdge, hj, hB] at hal
    exact hal
  · exact .inr (.inr ⟨l, r, hj, hr, hra, hc⟩)
  · cases hd

/-- **The ghosts an edge of the small fill gives**: from D4's start or a cut of the small fill to one, each ghost
`gx4` lists is one of its values in the source's environment. -/
theorem gx4_val [Kraken.Labels] {A B : Cut2} {lf : Leaf} {j : Nat} (hj : lf.stop = .at j) (hB : cutD4 j = some B)
    (hs : smallOk cutD4 A lf = true) (hA : A.i = 2158 ∨ A.i ∈ smallCuts) (hjs : j ∈ smallCuts) (env : Env) :
    (∀ q ∈ gx4 A B, ∃ v ∈ q.2, gOf (σE A B lf.S) env q.1 = v.eval env) ∧
      (A.i = 2158 → writesWithin lf.S lim4 = true) := by
  simp only [smallOk, hj, hB] at hs
  have hc : ((A.i == 2158 || smallCuts.contains A.i) && smallCuts.contains j) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact ⟨hA, hjs⟩
  rw [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
  obtain ⟨hall, hw⟩ := hs
  refine ⟨fun q hq => ⟨_, List.contains_iff_mem.mp (List.all_eq_true.mp hall q hq), rfl⟩, fun h0 => ?_⟩
  simp only [h0, bne_self_eq_false, Bool.false_or] at hw
  exact hw

end

end ProverAsm.Layout.X64.Build
