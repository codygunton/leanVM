module

public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Path
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.StepFrames
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.LoopLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the loop's obligation

`hintOk`: hint `1` (`AllocFrames`) meets `Loop.HintOk`, given `ExecError::new`, the cache's
insert, `over`, the events' `grow_one`, `spread` and `GPow::find` (on its stack `T` below its
frame) on the callees' stack below the walk's frame. From the loop's `HintPre`, the handler's
precondition (`AllocKit.Pre`: `HintPre.toHandler`, `HintPre.locals2`, `next_free` at `524(%rsp)`)
and the hint's fields (`LoopKit.hintAt_allocFrames`), then the handler's contract
(`frames_spec`), lifted by `AllocKit.hint_post_alloc` with the exits `framesExits`. The model:
`runHintS` of the hint is `framesE` (`frames_step`), which keeps the rows, the pending counts and
the bumps (`framesE_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`framesE` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem framesE_keeps {s : SegMem GPow} {fp nf ptr size stop tail nf' : Nat}
    {si : LeanVM.Parameters.K} {s' : SegMem GPow}
    (h : AllocKit.framesE s fp nf ptr size stop si tail = .ok (nf', s')) : SegKeeps s s' :=
  AllocKit.cellThen_keeps (fun _ _ _ _ h1 ↦ by
    split at h1
    · cases h1
    · exact AllocKit.logThen_keeps (fun _ _ _ _ h2 ↦ by
        split at h2
        · exact AllocKit.allocE_keeps h2
        · cases h2) h1) h

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **`AllocFrames` meets the loop's obligation** (`HintOk`, hint `1`), given `ExecError::new`,
the cache's insert, `over`, the events' `grow_one`, `spread` and `GPow::find` (on `T`,
`T + findFrame` the callees') on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hI : CacheInsertE E rt (S - (walkFrame + 8))) (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8))) (hFd : FindE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 1 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨ptr, size, stop, si, tail, rfl⟩ :
      ∃ ptr size stop si tail, h = .allocFrames ptr size stop si tail := by
    cases h with
    | allocFrames ptr size stop si tail => exact ⟨ptr, size, stop, si, tail, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hh : AllocKit.FramesAt m.dmem (hintAddr hp i) ptr size stop si tail :=
    c.LK.hintAt_allocFrames _ _ _ _ _ _ _ P.hint.2
  have Pre : AllocKit.Pre (c.hctx s (hintAddr hp i) sid m) s.r.nextFree :=
    { P.toHandler with locals2 := P.locals2, nfW := P.on.held.nextFree }
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 760)⟩ : MachineState)
  refine AllocKit.hint_post_alloc hR hL P (exits := AllocKit.framesExits)
    (fun e he ↦ by simp only [AllocKit.framesExits, List.mem_cons, List.not_mem_nil, or_false] at he
                   rcases he with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun e he ↦ by
      simp only [AllocKit.framesExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact Arith.exits_ok hR hpl 9660 (by simp [Arith.errExits])
      · exact exit_10190 hR hpl
      · exact Arith.exits_ok hR hpl 9807 (by simp [Arith.errExits])
      · exact exit_9580 hR hpl
      · exact exit_9593 hR hpl)
    (AllocKit.frames_step _ _ _ _ _ _ _ _) (fun _ _ h ↦ framesE_keeps h)
    (frames_spec hOn (hroom.mono (show 2 ≤ 1 + 6 by decide) (by decide)) hE hI hL.cache hO hG hSp hFd Pre hh)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.AllocFrames.hintOk

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
