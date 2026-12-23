module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Piece
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Next
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Back
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Disp
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Err
public import ProverAsm.Heavy

/-!
# `walk::<Segment>` meets `SegWalkSpec`, from its pieces

`walk_spec`: `walk_spec_of_pieces` (`Run.lean`) with the loop's pieces proved:

| `Pieces` field | proof | callee contracts |
|---|---|---|
| `entry` | `entry_piece` (`Entry/Piece.lean`) | `HeapLaws`, `SharedLaws` |
| `head` | hypothesis `HeadOk` | `ExecErrorNewSpec` |
| `top` | `top_piece` (`Pieces/Top.lean`) | |
| `next` | `next_piece` (`Pieces/Next.lean`) | |
| `disp` | `disp_piece` (`Pieces/Disp.lean`) | |
| `back` | `back_piece` (`Pieces/Back.lean`) | |
| `exit` | `exit_main` (`Ends/Exit.lean`) | `HeapLaws`, `Glue.RowSetDropSpec` |
| `err` | `err_piece` (`Ends/Err.lean`) | `HeapLaws`, `FreeSpec` |

The head is the one piece left as a hypothesis (`HeadOk`, `Pieces.head`'s obligation), given
`ExecErrorNewSpec`, which its error paths call. The handlers stay `HandlerOk`. The callees run on
the stack below the walk's frame and its return slot, `S - (walkFrame + 8)` bytes (`Ctx.hS`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun

public section
variable [Host] {k : Nat} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **The loop's head** (`Pieces.head`'s obligation): from the head of pass `n`, the exit, the
error exit, a stop entry, or the pass's first hint or its dispatch. -/
def HeadOk (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S k : Nat) : Prop :=
  ∀ (c : Ctx) a n st, c.Is K LK rt S → HeadSt k c a n st →
    Eventually (step1 Host.exe) (fun st ↦ ExitSt k c a st ∨ ErrSt k c a st ∨ AtStop st ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k c a s0 0 st ∨ DispSt k c a s0 st)) st

/-- **The loop's pieces**, given the head (`HeadOk`), the heap's and the shared objects' laws, and
the contracts of `drop_glue::<RowSet>` and `free`. -/
theorem pieces_of (hpl : Placed SegmentsSegment.code k) (HL : HeapLaws K LK)
    (SL : SharedLaws K LK) (hdrop : WalkMem.Glue.RowSetDropSpec rt (S - (walkFrame + 8)))
    (hfree : FreeSpec rt (S - (walkFrame + 8))) (hhead : HeadOk K LK rt S k) :
    Pieces K LK rt S k where
  entry := entry_piece HL SL hpl
  head := hhead
  top := fun _ _ _ _ _ _ h ↦ top_piece hpl h
  next := fun _ _ _ _ _ _ h ↦ next_piece hpl h
  disp := fun _ _ _ _ _ h ↦ disp_piece hpl h
  back := fun _ _ _ _ _ h ↦ back_piece hpl h
  exit := by
    rintro c a st ⟨rfl, rfl, rfl, rfl⟩ h
    exact exit_main hpl HL hdrop h
  err := err_piece hpl HL hfree

/-- **`walk::<Segment>` meets its contract**, its code at `k` and its stack holding the frame and a
callee's return slot, given the loop's head (`HeadOk`, from `ExecError::new`'s contract), the
handlers (`HandlerOk`), the heap's and the shared objects' laws (`HeapLaws`, `SharedLaws`), and the
contracts of `drop_glue::<RowSet>`, `free` and `ExecError::new`. -/
theorem walk_spec (hpl : Placed SegmentsSegment.code k) (hS : walkFrame + 8 ≤ S)
    (HL : HeapLaws K LK) (SL : SharedLaws K LK)
    (hdrop : WalkMem.Glue.RowSetDropSpec rt (S - (walkFrame + 8)))
    (hfree : FreeSpec rt (S - (walkFrame + 8)))
    (hE : ExecErrorNewSpec rt (S - (walkFrame + 8)))
    (hhead : ExecErrorNewSpec rt (S - (walkFrame + 8)) → HeadOk K LK rt S k)
    (hok : ∀ h, HandlerOk K LK rt S h) : SegWalkSpec K rt S :=
  walk_spec_of_pieces hpl hS (pieces_of hpl HL SL hdrop hfree (hhead hE)) hok

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.pieces_of
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_spec

end ProverX64V3Clmul.Execute.SegWalk.Loop
