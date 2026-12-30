module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the loop's obligation

`hintOk`: hint `5` (`CellAddress`) meets `Loop.HintOk`, given `ExecError::new`, `over`, the events'
`grow_one` and `spread` on the callees' stack below the walk's frame. From the loop's `HintPre`,
the handler's precondition (`HintPre.toHandler`) and the hint's fields
(`LoopKit.hintAt_cellAddress`), then the handler's contract (`spec`), lifted by `hint_post` with
the error exits' `exit_9716` and `exit_9593`. The model: `runHintS` of the hint is
`put(fp + ptr, g^(fp + cell))` after `growPow`, or `OutOfMemory` (`cellAddress_step`);
`growPow` and `put` keep the rows and the pending counts (`step_seg`); the handler writes in its
frame what `FrameAddress` does (`FrameAddress.fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (fw outOfMemoryTag)
open LeanVM.Parameters (ofK)

public section

/-- **`growPow` keeps the rows and the pending counts** (it may give the segment up). -/
theorem growPow_seg (s : SegMem GPow) (c : Nat) :
    (growPow s c).2.seg.rows = s.seg.rows ∧ (growPow s c).2.seg.pending = s.seg.pending ∧
      (growPow s c).2.seg.nbump = s.seg.nbump := by
  unfold growPow; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **`growPow` then `put` keep the rows and the pending counts.** -/
theorem step_seg (s : SegMem GPow) (c p : Nat) :
    ((growPow s c).2.put p (ofK (growPow s c).1)).seg.rows = s.seg.rows ∧
      ((growPow s c).2.put p (ofK (growPow s c).1)).seg.pending = s.seg.pending ∧
      ((growPow s c).2.put p (ofK (growPow s c).1)).seg.nbump = s.seg.nbump :=
  have g := growPow_seg s c
  ⟨(SegMem.put_rows _ _ _).trans g.1, (SegMem.put_pending _ _ _).trans g.2.1,
    (SegMem.put_nbump _ _ _).trans g.2.2⟩

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **`CellAddress` meets the loop's obligation** (`HintOk`, hint `5`), given `ExecError::new`,
`over`, the events' `grow_one` and `spread` on the callees' stack below the walk's frame and its
return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 5 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨ptr, cell, rfl⟩ : ∃ ptr cell, h = .cellAddress ptr cell := by
    cases h with
    | cellAddress ptr cell => exact ⟨ptr, cell, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) ptr cell := c.LK.hintAt_cellAddress _ _ _ _ P.hint.2
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 803)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) ptr cell :=
    spec hOn hE hO hG hSp P.toHandler hh
  refine Eventually.bindR hsp fun st hst ↦
    hint_post hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (FrameAddress.fw_keep hnw s (hintAddr hp i) sid m) (exits := [9716, 9593]) (sc := [])
      (by decide) (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact exit_9716 hR hpl
        · exact exit_9593 hR hpl) ?_
  unfold HintOut
  rcases hst with ⟨hpc, hc, hp', hN⟩ | ⟨hpc, hge, hO'⟩ | ⟨hpc, hc, hge, hO'⟩ | hs
  · refine .inl ⟨hpc, s.r, _, ?_, hN, ⟨rfl, rfl, rfl, rfl, rfl⟩, step_seg _ _ _⟩
    have hc' : s.r.fp + cell < maxCells := hc
    have hp'' : s.r.fp + ptr < maxCells := hp'
    simp only [cellAddress_step, hc', hp'', ↓reduceIte]
    rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    refine .inr (.inl ⟨9716, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, ?_,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, rfl⟩)
    have hge' : ¬ s.r.fp + cell < maxCells := by
      have : maxCells ≤ s.r.fp + cell := hge
      omega
    simp only [cellAddress_step, hge', ↓reduceIte]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    refine .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, _, ?_,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, (growPow_seg s.mem _).1⟩)
    have hc' : s.r.fp + cell < maxCells := hc
    have hge' : ¬ s.r.fp + ptr < maxCells := by
      have : maxCells ≤ s.r.fp + ptr := hge
      omega
    simp only [cellAddress_step, hc', hge', ↓reduceIte]
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.CellAddress.hintOk

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
