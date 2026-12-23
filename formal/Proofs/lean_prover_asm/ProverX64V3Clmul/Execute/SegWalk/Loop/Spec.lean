module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Piece
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Head
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Next
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Back
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Disp
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Err
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverAsm.Heavy

/-!
# `walk::<Segment>` meets `SegWalkSpec`, from its pieces

`walk_spec`: `walk_spec_of_pieces` (`Run.lean`) with the loop's pieces proved:

| `Pieces` field | proof | callee contracts |
|---|---|---|
| `entry` | `entry_piece` (`Entry/Piece.lean`) | `HeapLaws`, `SharedLaws` |
| `head` | `head_piece` (`Pieces/Head.lean`) | `ExecErrorNewSpec` |
| `top` | `top_piece` (`Pieces/Top.lean`) | |
| `next` | `next_piece` (`Pieces/Next.lean`) | |
| `disp` | `disp_piece` (`Pieces/Disp.lean`) | |
| `back` | `back_piece` (`Pieces/Back.lean`) | |
| `exit` | `exit_main` (`Ends/Exit.lean`) | `HeapLaws`, `Glue.RowSetDropSpec` |
| `err` | `err_piece` (`Ends/Err.lean`) | `HeapLaws`, `FreeSpec` |

The handlers stay `HandlerOk`. The callees run on the stack below the walk's frame and its return
slot, `S - (walkFrame + 8)` bytes (`Ctx.hS`). `walk_spec` proves `ExecErrorNewSpec` there by
`ErrNew.execErrorNew_spec`, from the contracts of `malloc`, `memcpy` and `format_inner`
(`SiteFormatSpec`) with `144` bytes fewer, `ExecError::new`'s frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun

public section
variable [Host] {k : Nat} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **The loop's pieces**, given the heap's and the shared objects' laws, and the contracts of
`drop_glue::<RowSet>`, `free` and `ExecError::new`. -/
theorem pieces_of (hpl : Placed SegmentsSegment.code k) (HL : HeapLaws K LK)
    (SL : SharedLaws K LK) (hdrop : WalkMem.Glue.RowSetDropSpec rt (S - (walkFrame + 8)))
    (hfree : FreeSpec rt (S - (walkFrame + 8))) (hE : ExecErrorNewSpec rt (S - (walkFrame + 8))) :
    Pieces K LK rt S k where
  entry := entry_piece HL SL hpl
  head := head_piece hE hpl
  top := fun _ _ _ _ _ _ h ↦ top_piece hpl h
  next := fun _ _ _ _ _ _ h ↦ next_piece hpl h
  disp := fun _ _ _ _ _ h ↦ disp_piece hpl h
  back := fun _ _ _ _ _ h ↦ back_piece hpl h
  exit := by
    rintro c a st ⟨rfl, rfl, rfl, rfl⟩ h
    exact exit_main hpl HL hdrop h
  err := err_piece hpl HL hfree

/-- **`walk::<Segment>` meets its contract**, its code at `k` and `ExecError::new`'s at `kE`, its
stack holding the frame, a callee's return slot and `ExecError::new`'s frame, given the handlers
(`HandlerOk`), the heap's and the shared objects' laws (`HeapLaws`, `SharedLaws`), and the
contracts of `drop_glue::<RowSet>` and `free`, and of `malloc`, `memcpy` and `format_inner`
(`SiteFormatSpec`) for `ExecError::new`. -/
theorem walk_spec {kE : Nat} (hpl : Placed SegmentsSegment.code k)
    (hpE : Placed ExecErrorNew.code kE) (hS : walkFrame + 8 + 144 ≤ S)
    (HL : HeapLaws K LK) (SL : SharedLaws K LK)
    (hdrop : WalkMem.Glue.RowSetDropSpec rt (S - (walkFrame + 8)))
    (hfree : FreeSpec rt (S - (walkFrame + 8)))
    (hmal : MallocSpec rt (S - (walkFrame + 8) - 144)) (hmcp : MemcpySpec (S - (walkFrame + 8) - 144))
    (hfmt : SegWalk.SiteFormatSpec rt (S - (walkFrame + 8) - 144))
    (hok : ∀ h, HandlerOk K LK rt S h) (hB : ∀ c a, OpBounds c a) : SegWalkSpec K rt S := by
  have hE : ExecErrorNewSpec rt (S - (walkFrame + 8)) := by
    have := ErrNew.execErrorNew_spec hpE hmal hmcp hfmt
    rwa [Nat.sub_add_cancel (by omega)] at this
  exact walk_spec_of_pieces hpl (by omega) (pieces_of hpl HL SL hdrop hfree hE) hok hB

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.pieces_of
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_spec

end ProverX64V3Clmul.Execute.SegWalk.Loop
