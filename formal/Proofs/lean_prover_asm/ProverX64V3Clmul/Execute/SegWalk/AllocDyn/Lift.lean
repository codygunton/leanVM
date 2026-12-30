module

public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Path
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.StepDyn
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.LoopLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocDyn` handler (x86-64): the loop's obligation

`hintOk`: hint `3` (`AllocDyn`) meets `Loop.HintOk`, given `ExecError::new`, the cache's insert,
`over`, the events' `grow_one`, `spread` and `GPow::find` (on its stack `T` below its frame) on
the callees' stack below the walk's frame. From the loop's `HintPre`, the handler's precondition
(`AllocKit.Pre`: `HintPre.toHandler`, `HintPre.locals2`, `next_free` at `524(%rsp)`) and the
hint's fields (`LoopKit.hintAt_allocDyn`), then the handler's contract (`dyn_spec`), lifted by
`AllocKit.hint_post_alloc` with the exits `9896`, `9593`, `9580`. The model: `runHintS` of the
hint is `dynE` (`dyn_step`), which keeps the rows, the pending counts and the bumps
(`dynE_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocDyn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`dynE` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem dynE_keeps {s : SegMem GPow} {fp nf ptr size nf' : Nat} {s' : SegMem GPow}
    (h : AllocKit.dynE s fp nf ptr size = .ok (nf', s')) : SegKeeps s s' :=
  AllocKit.cellThen_keeps (fun _ _ _ _ h1 ↦
    AllocKit.logThen_keeps (fun _ _ _ _ h2 ↦ AllocKit.allocE_keeps h2) h1) h

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **`AllocDyn` meets the loop's obligation** (`HintOk`, hint `3`), given `ExecError::new`, the
cache's insert, `over`, the events' `grow_one`, `spread` and `GPow::find` (on `T`,
`T + findFrame` the callees') on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hI : CacheInsertE E rt (S - (walkFrame + 8))) (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8))) (hFd : FindE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 3 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨ptr, size, rfl⟩ : ∃ ptr size, h = .allocDyn ptr size := by
    cases h with
    | allocDyn ptr size => exact ⟨ptr, size, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hh : AllocKit.DynAt m.dmem (hintAddr hp i) ptr size :=
    c.LK.hintAt_allocDyn _ _ _ _ P.hint.2
  have Pre : AllocKit.Pre (c.hctx s (hintAddr hp i) sid m) s.r.nextFree :=
    { P.toHandler with locals2 := P.locals2, nfW := P.on.held.nextFree }
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 557)⟩ : MachineState)
  refine AllocKit.hint_post_alloc hR hL P (exits := AllocKit.dynExits)
    (fun e he ↦ by simp only [AllocKit.dynExits, List.mem_cons, List.not_mem_nil, or_false] at he
                   rcases he with rfl | rfl | rfl <;> decide)
    (fun e he ↦ by
      simp only [AllocKit.dynExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact exit_9896 hR hpl
      · exact exit_9593 hR hpl
      · exact exit_9580 hR hpl)
    (AllocKit.dyn_step _ _ _ _ _) (fun _ _ h ↦ dynE_keeps h)
    (dyn_spec hOn (hroom.mono (show 2 ≤ 1 + 6 by decide) (by decide)) hE hI hL.cache hO hG hSp hFd Pre hh)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.AllocDyn.hintOk

end ProverX64V3Clmul.Execute.SegWalk.AllocDyn
