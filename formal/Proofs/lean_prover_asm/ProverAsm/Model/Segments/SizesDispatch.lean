module

public import ProverAsm.Model.Segments.SizesBy
public import ProverAsm.Model.Segments.StepBound
import ProverAsm.Heavy

/-!
# A merged dispatch keeps the bounds of the executor's lists

`sizesBy_dispatch`: `SizesBy` at a pass's head gives it at the merged run's end: the links by the segments' links and
events (`linksBy_dispatch`), the unwritten reads because no merge records one (`dispatch_reads`), the Keccak steps by
the segments' own (`ks_dispatch`). `RowsBy.loops`: the rows of a run with segments are one for each step.
-/

namespace ProverAsm.Model.Segments

open LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan GPowTable readBumps)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan}

/-- A merged dispatch takes no step back. -/
theorem dispatch_steps_le {p : Prediction Arg} {bs : List Nat} {v w : WalkState T} {reach : Nat}
    (hd : Dispatch (segMachine plan) p bs ((execDriver plan).prepare v reach) (some w)) :
    v.2.1.steps ≤ w.2.1.steps := by
  generalize hx : (some w : Option (WalkState T)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    have h1 : s'.2 = v.2 := (runSegs_get hr).1
    have h2 := (mergeAll_ks hm).2
    rw [h1] at h2
    exact (Nat.le_add_right _ _).trans (Nat.le_of_eq h2.symm)

/-- **A merged dispatch keeps the bounds.** -/
theorem sizesBy_dispatch {threads : Nat} {s v yp w : WalkState T} {p : Prediction Arg} {n : Nat} {bs : List Nat}
    (hs : SizesBy s) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hy : yp = (execDriver plan).prepare v (reach p n)) (hd : Dispatch (segMachine plan) p bs yp (some w)) :
    SizesBy w := by
  obtain ⟨u, -, h1, h2, -⟩ := prep_ready hq
  have hv : SizesBy v := SizesBy.reaches (plan := plan) (h1.trans h2) hs
  obtain ⟨hl, hst⟩ := linksBy_dispatch hs.links hs.steps hq hy hd
  subst hy
  refine ⟨hl, ?_, ks_dispatch hv.ks hd, hst⟩
  rw [dispatch_reads hd]
  exact hv.reads.trans (Nat.mul_le_mul_left _ (dispatch_steps_le hd))

/-- **The rows of a run with segments** stay within its steps. -/
theorem RowsBy.loops {prog : LeanIsaProgram} {threads : Nat} {es : List Trace.Emit} {x y : WalkState T}
    {rows : List Trace.CountRow} (hx : RowsBy es x) (h : LoopsRows plan prog threads x y rows) :
    RowsBy (es ++ rows.map (·.emit)) y := by
  have h1 : es.length ≤ _ := hx
  have h2 := h.steps
  show (es ++ rows.map (·.emit)).length ≤ _
  rw [List.length_append, List.length_map]
  omega

end

#guard_axioms sizesBy_dispatch
#guard_axioms RowsBy.loops

end ProverAsm.Model.Segments
