module

public import Spec.Prover.Execute

/-!
# The program's table does not depend on the order of its hints

`Exec.Ctx.of` writes each hint at its `pc` (`setIfInBounds`); writes at distinct indices commute, so
two advices whose hints are permutations of each other, at pairwise distinct `pc`s, give the same table
(`ctxOf_perm`). The prover's hint map iterates its hints in bucket order, a permutation of the
statement's (`HintPerm`): this lemma lets the program it passes stand for the statement's.
-/

public section

namespace LeanVM.Prover.Exec

open LeanVM.Semantics

/-- Two members of a list whose `pc`s are pairwise distinct, if different, have different `pc`s. -/
private theorem fst_ne {α : Type} {l : List (Nat × α)} (h : l.Pairwise (fun a b ↦ a.1 ≠ b.1))
    {x y : Nat × α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : x.1 ≠ y.1 := by
  induction h with
  | nil => cases hx
  | @cons a l ha _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · exact ha _ hy'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact fun e ↦ ha _ hx' e.symm
      · exact ih hx' hy'

/-- **The program's table does not depend on the order of its hints** at distinct `pc`s: each
hint is written at its own `pc` (`setIfInBounds`), and writes at distinct indices commute. -/
theorem ctxOf_perm {prog : LeanIsaProgram} {adv adv' : Advice} (_hm : adv'.mainFrame = adv.mainFrame)
    (hs : adv'.streams = adv.streams) (hp : adv'.hints.Perm adv.hints)
    (hn : (adv.hints.map (·.1)).Nodup) : Ctx.of prog adv' = Ctx.of prog adv := by
  have h1 : (adv'.hints.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.2 hn
  have hn' : adv'.hints.Pairwise (fun a b ↦ a.1 ≠ b.1) := List.pairwise_map.1 h1
  have hfold : adv'.hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h)
      (Array.replicate (2 ^ prog.logSize) []) =
      adv.hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h) (Array.replicate (2 ^ prog.logSize) []) := by
    refine hp.foldl_eq' (fun x hx y hy z ↦ ?_) _
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨px, ex⟩ := x
      obtain ⟨py, ey⟩ := y
      exact Array.setIfInBounds_comm _ _ (fst_ne hn' hx hy hxy)
  unfold Ctx.of
  simp only [hs, hfold]

end LeanVM.Prover.Exec

end
