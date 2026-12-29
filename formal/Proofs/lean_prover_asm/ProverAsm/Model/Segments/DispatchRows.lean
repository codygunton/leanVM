module

public import ProverAsm.Model.Segments.SegCounts
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Execute.EmitM
public import ProverAsm.Model.Execute.MemFacts
public import ProverAsm.Model.Execute.EmitMatch

/-!
# A dispatch's rows made serial

`SegsCountRows`: each segment's rows (`SegRows`), from its start, in serial order, with the counts that `finish` gives them: each count plus
its cell's delta of the merge (`fixRow`, `mergeFix`), each bytecode count plus the counts before its segment.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex StRelG MemRel)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

variable [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan} {threads : Nat}

/-! ## The rows made serial -/

/-- **A dispatch's rows made serial** (`finish`, `segments.rs:448`): from segment `c`, which starts
at `s`, with the merges at `m` and the earlier segments' bytecode counts `acc`, each segment's rows
from its start, each made serial (`fixRow`) by its merge's deltas (`mergeFix`) and by the bytecode
counts before it, memory's and the earlier segments' (`RowSet::append`'s offsets), in serial order.
-/
inductive SegsCountRows (plan : Plan) (prog : LeanIsaProgram) (p : Prediction Arg) (bs : List Nat)
    (segs : Nat) : Nat → WalkState T → WalkState T → (Nat → Nat) → List Trace.CountRow → Prop
  | done {c : Nat} {s m : WalkState T} {acc : Nat → Nat} : bs.length ≤ c + 1 →
      SegsCountRows plan prog p bs segs c s m acc []
  | ran {c : Nat} {s s1 m m' : WalkState T} {acc : Nat → Nat} {g : SegOut}
      {r : Except ExecError (Bool × (WalkState T × SegOut))} {rs : List Execute.PassRow}
      {rest : List Trace.CountRow} :
      c + 1 < bs.length →
      Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) r →
      segOut (segMachine plan) r = some (s1, g) →
      SegRows plan prog (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) rs →
      segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some m' →
      SegsCountRows plan prog p bs segs (c + 1) s1 m' (fun i ↦ acc i + g.1.bytecodeCount i) rest →
      SegsCountRows plan prog p bs segs c s m acc
        (rs.map (fixRow (mergeFix m g (Nat.beq (c + 1) segs)) fun i ↦
          m.2.1.bytecodeCount i + acc i) ++ rest)

end

end ProverAsm.Model.Segments
