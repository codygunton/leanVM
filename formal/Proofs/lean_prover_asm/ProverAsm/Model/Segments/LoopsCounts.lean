module

public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Count

/-!
# The rows of a run with segments, with their counts

`LoopsRows`: the rows of a run with segments (`segments::run`, `Loops`) as `finish` leaves them,
over `Nat` (`Trace.CountRow`): each serial piece's as `walk::<Mem>` pushes them (`serialRow`: its
reads' counts from memory's, its pc's bytecode count), and each merged dispatch's segments' rows,
each made serial by its merge's deltas and the bytecode counts before its segment
(`SegsCountRows`), in order.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex maxSteps StRelG MemRel walkStep walkHead walkEmits stepEmit GInj PlanRel)
open ProverAsm.Model.Trace (CountRow cntBump esCnt esBc readCountsN)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-! ## A serial pass -/

/-! ## The rows of a run with segments -/

/-- **The rows of a run with segments** (`segments::run`, `Loops`) from `s` that returns `y`, as
`finish` leaves them: each serial piece's, as `walk::<Mem>` pushes them (`serialRow`), and each
merged dispatch's segments' rows made serial (`SegsCountRows`), in order. -/
inductive LoopsRows (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) :
    WalkState T → WalkState T → List CountRow → Prop
  /-- The walk to a marked pc halts. -/
  | done {s y : WalkState T} {rs : List CountRow} :
      Walk (execInterp plan) .first s (.ok (false, y)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      LoopsRows plan prog threads s y rs
  /-- It stops at a marked pc, and the tests before a dispatch walk on to the program's end. -/
  | brk {s t u : WalkState T} {rs rs' : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.brk u)) →
      WalkRows (execInterp plan) (serialRow plan prog) .never t rs' →
      LoopsRows plan prog threads s u (rs ++ rs')
  /-- It stops at a marked pc, the tests go on to `u` without a dispatch, and the run goes on. -/
  | cont {s t u y : WalkState T} {rs rs' rs'' : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.cont u)) →
      ReachRows (execInterp plan) (serialRow plan prog) t u rs' →
      LoopsRows plan prog threads u y rs'' → LoopsRows plan prog threads s y (rs ++ rs' ++ rs'')
  /-- It stops at a marked pc, the tests go on to a dispatch from `v`, whose segments' runs leave
  `s'` and outs `gs`, which merges into `w`, and the run goes on from `w`. -/
  | dispatch {s t v w y s' : WalkState T} {p : Prediction Arg} {n : Nat} {gs : List SegOut}
      {rs rs' rs'' rows : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.ready p n v) →
      ReachRows (execInterp plan) (serialRow plan prog) t v rs' →
      Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
        ((execDriver plan).prepare v (reach p n)) (some w) →
      RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
        ((execDriver plan).prepare v (reach p n)) (some (s', gs)) →
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
        ((execDriver plan).prepare v (reach p n)) s' (fun _ ↦ 0) rows →
      LoopsRows plan prog threads w y rs'' →
      LoopsRows plan prog threads s y (rs ++ rs' ++ rows ++ rs'')

end

end ProverAsm.Model.Segments
