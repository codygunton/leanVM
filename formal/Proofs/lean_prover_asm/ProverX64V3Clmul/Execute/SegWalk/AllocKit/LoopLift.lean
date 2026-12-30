module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocFrames`, `AllocDyn` and `AllocArm` hints (x86-64): the loop's side

`hint_post_alloc` lifts a handler's end as `AllocKit.Spec` states it to the loop's `HintPost`, by
`hint_postNF` (the handlers move `next_free`): given that `runHintS` of the hint is the outcome
`out` with the run's `next_free` moved (`withNf`), that a machine `out` succeeds with keeps the
rows, the pending counts and the bumps, and that each exit is `ExitOk`. `errRes_stored`: the
error as an exit leaves it (`ErrRes`) is the loop's (`ErrStoredAt` at `errOff e`, `ErrExitRegs`).

The outcomes' parts keep the rows, the pending counts and the bumps: `cellThen_keeps`,
`logThen_keeps` (`g_log_below`'s machine, its result generalized first so that no check
evaluates it), `allocE_keeps`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverAsm.Model.Execute (Fault Run RHint runHintS maxCells inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

public section

/-! ## What the outcomes keep -/

/-- **`cellThen` keeps the rows, the pending counts and the bumps** where its continuation
does. -/
theorem cellThen_keeps {s : SegMem GPow} {fp a nf : Nat} {s' : SegMem GPow}
    {then_ : K → SegMem GPow → Except Fault (Nat × SegMem GPow)}
    (hthen : ∀ x s1 nf' s'', then_ x s1 = .ok (nf', s'') → SegKeeps s1 s'')
    (h : cellThen s fp a then_ = .ok (nf, s')) : SegKeeps s s' := by
  unfold cellThen at h
  split at h
  · split at h
    · exact (observe_segKeeps s _).trans (hthen _ _ _ _ h)
    · cases h
  · cases h

/-- **`logThen` keeps the rows, the pending counts and the bumps** where its continuation does:
`g_log_below`'s machine keeps them. -/
theorem logThen_keeps {N : Nat} {s : SegMem GPow} {x : K} {nf : Nat} {s' : SegMem GPow}
    {then_ : Nat → SegMem GPow → Except Fault (Nat × SegMem GPow)}
    (hthen : ∀ n s2 nf' s'', then_ n s2 = .ok (nf', s'') → SegKeeps s2 s'')
    (h : logThen N s x then_ = .ok (nf, s')) : SegKeeps s s' := by
  have hk : SegKeeps s (s.gLogBelow x N).2 :=
    ⟨gLogBelow_rows s x N, gLogBelow_pending s x N, gLogBelow_nbump s x N⟩
  unfold logThen at h
  generalize hq : s.gLogBelow x N = q at h hk
  obtain ⟨o, s2⟩ := q
  cases o with
  | none => cases h
  | some n => exact hk.trans (hthen n s2 nf s' h)

/-- **`allocE` keeps the rows, the pending counts and the bumps** (`allocTail_seg`). -/
theorem allocE_keeps {s : SegMem GPow} {fp nf ptr size nf' : Nat} {s' : SegMem GPow}
    (h : allocE s fp nf ptr size = .ok (nf', s')) : SegKeeps s s' := by
  unfold allocE at h
  split at h
  · split at h
    · cases h
      exact Alloc.allocTail_seg _ _ _ _
    · cases h
  · cases h

/-! ## The error exits -/

/-- **The error as exit `e` leaves it is the loop's**: stored at `errOff e` with its tag, and the
registers the exit copies from. -/
theorem errRes_stored {c : HCtx} {oc : OpCtx} (hR : oc.R = c.R) {e : Nat}
    (he : e ∈ [9593, 9660, 9896, 9580, 10190, 9807, 9874]) {tag : Nat} {eb : List Region}
    {m : MachineData} (h : ErrRes c e tag eb m) :
    ErrStoredAt c (errOff e) tag eb m ∧ ErrExitRegs oc e m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hs, h192, h200⟩ := h
    exact ⟨hs, by rw [hR]; exact h192, by rw [hR]; exact h200⟩
  · obtain ⟨hs, h192, h200⟩ := h
    exact ⟨hs, by rw [hR]; exact h192, by rw [hR]; exact h200⟩
  · obtain ⟨hs, h848, h856⟩ := h
    exact ⟨hs, by rw [hR]; exact h848, by rw [hR]; exact h856⟩
  · exact ⟨h, trivial⟩
  · exact ⟨h, trivial⟩
  · exact ⟨h, trivial⟩
  · exact ⟨h, trivial⟩

/-! ## The frame's writes -/

/-- The handlers' frame writes (`fw` but the return slot), offsets from `R`. -/
def fwRs : List (Nat × Nat) :=
  [(24, 28), (192, errBytes), (524, 52), (848, 16), (1092, 4), (1536, 48), (528, 104), (848, 104)]

/-- The handlers' frame writes touch of the loop's only `next_free`. -/
theorem fw_free : FwFreeIn hintKeepOffsNF fwRs = true := by decide

/-- **The frame's bytes the handlers write are, of those the loop keeps, `next_free`'s.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) :
    ∀ p, fw (c.hctx s q sid m) p → HintKeep c p → InRange (c.slot 524) 4 p := fun p hp hk ↦ by
  have hw : SegWalk.frameW (c.opc s m) fwRs p := by
    rcases hp with (hp | hp | hp | hp | hp | hp | hp) | hp | hp
    · exact .inl hp
    · exact .inr ⟨(24, 28), by simp [fwRs], hp⟩
    · exact .inr ⟨(192, errBytes), by simp [fwRs], hp⟩
    · exact .inr ⟨(524, 52), by simp [fwRs], hp⟩
    · exact .inr ⟨(848, 16), by simp [fwRs], hp⟩
    · exact .inr ⟨(1092, 4), by simp [fwRs], hp⟩
    · exact .inr ⟨(1536, 48), by simp [fwRs], hp⟩
    · exact .inr ⟨(528, 104), by simp [fwRs], hp⟩
    · exact .inr ⟨(848, 104), by simp [fwRs], hp⟩
  exact hintFwNF_free (oc := c.opc s m) rfl fw_free hnw hw hk

/-! ## The lift -/

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- **An allocation handler's end lifted to the loop's** (`HintPost`): from its entry at
directive `entry`, `AllocKit.Spec` of the outcome `out` with `next_free` the run's, `runHintS`
of the hint `out` with the run's `next_free` moved, `out`'s machine keeping the rows, the pending
counts and the bumps, and each exit `ExitOk`. -/
theorem hint_post_alloc (hR : E.Ok) (hL : LoopIn E c s m) (P : HintPre c s i n hp sp h sid m) {entry : Nat} {exits : List Nat}
    (hexs : ∀ e ∈ exits, e ∈ [9593, 9660, 9896, 9580, 10190, 9807, 9874])
    (hex : ∀ e ∈ exits, ExitOk E k e [])
    {out : Except Fault (Nat × SegMem GPow)} (hrun : runHintS s.r h sid s.mem = out.map (withNf s.r))
    (hkeep : ∀ nf' s', out = .ok (nf', s') → SegKeeps s.mem s')
    (H : Spec E k entry exits (c.hctx s (hintAddr hp i) sid m) out) :
    Eventually E.tr (HintPost E c k s h sid m) ⟨m, Host.addrOf (k + entry)⟩ := by
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  refine Eventually.bindR H fun st hst ↦
    hint_postNF hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (fw_keep hnw s (hintAddr hp i) sid m) (exits := exits) (sc := []) (by decide) hex ?_
  unfold HintOutNF
  rcases hst with ⟨hpc, nf', s', hout, hN, hNF⟩ | ⟨e, he, hpc, f, tag, s', hout, hrows, hO⟩ | hs
  · exact .inl ⟨hpc, { s.r with nextFree := nf' }, s', by rw [hrun, hout]; rfl, hN, hNF,
      ⟨rfl, rfl, rfl, rfl⟩, hkeep nf' s' hout⟩
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, hres⟩ := hO.err
    exact .inr (.inl ⟨e, he, hpc, f, tag, s', by rw [hrun, hout]; rfl,
      hO.mono fun _ h ↦ (errRes_stored (oc := c.opc s m) rfl (hexs e he) h).1,
      (errRes_stored (oc := c.opc s m) rfl (hexs e he) hres).2, hrows⟩)
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.AllocKit.hint_post_alloc

end ProverX64V3Clmul.Execute.SegWalk.AllocKit
