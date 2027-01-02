module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Run
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Piece
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Head
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Next
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Back
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Disp
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Err
public import ProverX64V3Clmul.Runtime.Ghost.OnceCfg

/-!
# `walk::<Segment>` under a run meets `SegWalkE`, from its arms (x86-64)

`walk_specE`: under a run `E` that keeps its memory (`RunCfg.Full`), the walk meets its contract, given its 22 handlers (`HandlerOk`), `ExecError::new`
(`ExecErrorNewE`) and the laws of the heap and of the shared reads. The loop's own code is proved: the prologue (`entry_piece`), the head, the hint loop, the
dispatch, the back edge, the write-back with the drop of the empty `RowSet` (`rowsDrop_spec`) and the error exit. `walk_once`: the same for the run of one claim that
may publish the table (`onceCfg`). The callees have `S - (walkFrame + 8)` bytes of stack.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun

public section
variable [Host] {E : RunCfg} {k : Nat} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **The loop's pieces under the run `E`**, given the laws of the heap and of the shared reads, and `ExecError::new`. -/
theorem pieces_ofE {kD : Nat} (hR : E.Ok) (hF : E.Full) (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hpD : NativeRustcX64.Placed TraceRowSetRowSet.code kD)
    (HL : HeapLaws K LK) (SL : SharedLaws K LK) (hb : E.rt.budget ≤ S - (walkFrame + 8)) (h40 : 40 ≤ S - (walkFrame + 8))
    (hE : ExecErrorNewE E rt (S - (walkFrame + 8))) : Pieces E K LK rt S k where
  entry := entry_piece hR HL SL hpl
  head := head_piece hR hF hE hpl
  top := fun _ _ _ _ _ _ hCI h ↦ (top_piece hR hCI hpl h).monoR fun _ ↦ .inl
  next := fun _ _ _ _ _ _ hCI h ↦ next_piece hR hCI hpl h
  disp := fun _ _ _ _ _ hCI h ↦ (disp_piece hR hCI hpl h).monoR fun _ ↦ .inl
  back := fun _ _ _ _ _ hCI h ↦ back_piece hR hCI hpl h
  exit := by
    rintro c a st ⟨rfl, rfl, rfl, rfl⟩ hCI h
    exact exit_main hpl HL (rowsDrop_spec hR hpD h40) hR hb hCI h
  err := err_piece hpl HL hR hb

/-- **`walk::<Segment>` meets its contract under the run `E`**, its code at `k` and the drop's at `kD`, given its handlers and `ExecError::new`. -/
theorem walk_specE {kD : Nat} (hR : E.Ok) (hF : E.Full) (hpl : NativeRustcX64.Placed SegmentsSegment.code k)
    (hpD : NativeRustcX64.Placed TraceRowSetRowSet.code kD) (hS : walkFrame + 8 + 40 ≤ S) (HL : HeapLaws K LK) (SL : SharedLaws K LK)
    (hb : E.rt.budget ≤ S - (walkFrame + 8)) (hE : ExecErrorNewE E rt (S - (walkFrame + 8))) (hok : ∀ h, HandlerOk E K LK rt S h) : SegWalkE E K rt S :=
  walk_spec_of_pieces hpl (by omega) (pieces_ofE hR hF hpl hpD HL SL hb (by omega) hE) hok

/-- **`walk::<Segment>` in the run of one claim that may publish the table** (`onceCfg`), which stops only where an allocation fails; `once_ok` gives `hR`. -/
theorem walk_once {kD : Nat} {O : OnceCell} {F : List (BitVec 64 × Nat)} {rt0 : Runtime} {S0 : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m0 : MachineData}
    (hR : (onceCfg O F rt0 S0 tb R W m0).Ok) (hpl : NativeRustcX64.Placed SegmentsSegment.code k)
    (hpD : NativeRustcX64.Placed TraceRowSetRowSet.code kD) (hS : walkFrame + 8 + 40 ≤ S) (HL : HeapLaws K LK) (SL : SharedLaws K LK)
    (hb : (onceCfg O F rt0 S0 tb R W m0).rt.budget ≤ S - (walkFrame + 8)) (hE : ExecErrorNewE (onceCfg O F rt0 S0 tb R W m0) rt (S - (walkFrame + 8)))
    (hok : ∀ h, HandlerOk (onceCfg O F rt0 S0 tb R W m0) K LK rt S h) : SegWalkE (onceCfg O F rt0 S0 tb R W m0) K rt S :=
  walk_specE hR once_full hpl hpD hS HL SL hb hE hok

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_once
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_specE

end ProverX64V3Clmul.Execute.SegWalk.Loop
