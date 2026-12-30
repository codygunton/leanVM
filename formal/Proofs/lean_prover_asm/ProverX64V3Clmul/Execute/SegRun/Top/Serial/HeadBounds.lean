module

public import ProverAsm.Model.Segments.SizesDispatch
public import ProverX64V3Clmul.Execute.ExecOnce.CallObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
import ProverAsm.Heavy

/-!
# What each pass of `segments::run`'s loop starts with (x86-64): the counts and the lists' lengths

`LoopBy x`: the counts (`CountsBy`) and the lengths of the links' lists, the unwritten reads and the Keccak rows
(`SizesBy`) are bounded by the steps that `x` has taken.

- `LoopBy.call`: `execute_once`'s call of `segments::run` has it;
- `LoopBy.pass`: a pass that comes back to the loop's head keeps it, by `continue` or by a merged dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

/-- **The bounds by the steps taken**, at the loop's head. -/
public structure LoopBy (x : WalkState GPow) : Prop where
  counts : CountsBy x
  sizes : SizesBy x

public section

variable {plan : Plan} {threads : Nat} {s y w : WalkState GPow}

/-- **A serial piece keeps them.** -/
theorem LoopBy.reaches (h : Reaches (execInterp plan) s y) (hs : LoopBy s) : LoopBy y :=
  ⟨hs.counts.reaches h, hs.sizes.reaches h⟩

/-- **A pass that goes on keeps them.** -/
theorem LoopBy.pass (hw : Walk (execInterp plan) .first s (.ok (true, y)))
    (hb : body (execDriver plan) (segMachine plan) threads y (.cont w)) (hs : LoopBy s) : LoopBy w := by
  have hy := hs.reaches hw.reaches
  obtain ⟨q, hq, ho⟩ := hb
  match q, hq, ho with
  | .exit _, hq, ho =>
    subst ho
    exact hy.reaches (prep_serial hq)
  | .ready p n v, hq, ho =>
    obtain ⟨d, hd, ho⟩ := ho
    match d, hd, ho with
    | some w', hd, ho =>
      cases ho
      exact ⟨Merge.countsBy_dispatch hy.counts hq rfl hd, sizesBy_dispatch hy.sizes hq rfl hd⟩

/-- **`execute_once`'s call has them**: no step, no count, no link, no read, no Keccak row. -/
theorem LoopBy.call {x : ExecOnce.PCx} {mf nc : Nat} {v0 v1 : LeanVM.Parameters.E} :
    LoopBy (ExecOnce.callState x mf nc v0 v1) where
  counts := ⟨fun k ↦ by
    have h : ((ExecOnce.callState x mf nc v0 v1).1.cells k).count = 0 := by
      show (ExecOnce.pubCells v0 v1 k).count = 0
      simp only [ExecOnce.pubCells, ExecOnce.putC]
      split
      · rfl
      · split <;> rfl
    omega, Nat.zero_le _⟩
  sizes := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

end

#guard_axioms LoopBy.pass
#guard_axioms LoopBy.call

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
