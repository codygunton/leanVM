module

public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the loop's obligation

`hintOk`: hint `14` (`Inverse`) meets `Loop.HintOk`, given `ExecError::new`, `over`, the events'
`grow_one`, `spread` and `F64::inv` on the callees' stack below the walk's frame. From the loop's
`HintPre`, the handler's precondition (`HintPre.toHandler`), the hint's fields
(`LoopKit.hintAt_inverse`) and the program and the pc's other copies (`HintPre.locals2`), then the
handler's contract (`spec`), lifted by `hint_post` with the error exit `exit_9593`. The model:
`runHintS` of the hint is `put(fp + dst, v⁻¹ or 0)` after `observe(fp + value)`, or
`OutOfMemory` (`inverse_step`); `observe` and `put` keep the rows and the pending counts
(`step_seg`); the handler's frame writes miss the loop's (`fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (outOfMemoryTag)

public section

/-- **`observe` then `put` keep the rows and the pending counts.** -/
theorem step_seg (s : SegMem GPow) (a p : Nat) :
    ((s.observe a).2.put p (invOr0 (s.observe a).1.word)).seg.rows = s.seg.rows ∧
      ((s.observe a).2.put p (invOr0 (s.observe a).1.word)).seg.pending = s.seg.pending ∧
      ((s.observe a).2.put p (invOr0 (s.observe a).1.word)).seg.nbump = s.seg.nbump :=
  have o := Arith.Back.observe_keeps s a
  ⟨(SegMem.put_rows _ _ _).trans o.2.2.1, (SegMem.put_pending _ _ _).trans o.2.2.2.1,
    (SegMem.put_nbump _ _ _).trans o.1⟩

/-- The handler's frame writes (`fw`: the return slot, the inverse's lanes, the error, the
fault's tag) miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

omit [Host] in
/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun _ hp hk ↦ hintFw_free (oc := c.opc s m) rfl fw_free hnw hp hk

/-- **`Inverse` meets the loop's obligation** (`HintOk`, hint `14`), given `ExecError::new`,
`over`, the events' `grow_one`, `spread` and `F64::inv` on the callees' stack below the walk's
frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8)))
    (hInv : InvE E) (hIS : Field.Inv.invStack ≤ S - (walkFrame + 8)) :
    Loop.HintOk E K LK rt S 14 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨value, dst, rfl⟩ : ∃ value dst, h = .inverse value dst := by
    cases h with
    | inverse value dst => exact ⟨value, dst, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) value dst := c.LK.hintAt_inverse _ _ _ _ P.hint.2
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 310)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) value dst :=
    spec hOn (hroom.mono (show 2 ≤ 1 + 6 by decide) (by decide)) hE hO hG hSp hInv hIS P.toHandler P.locals2 hh
  refine Eventually.bindR hsp fun st hst ↦
    hint_post hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (fw_keep hnw s (hintAddr hp i) sid m) (exits := [9593]) (sc := [])
      (by decide) (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact exit_9593 hR hpl) ?_
  unfold HintOut
  rcases hst with ⟨hpc, hv, hd, hN⟩ | ⟨hpc, hge, hO'⟩ | ⟨hpc, hv, hge, hO'⟩ | hs
  · refine .inl ⟨hpc, s.r, _, ?_, hN, ⟨rfl, rfl, rfl, rfl, rfl⟩, step_seg _ _ _⟩
    have hv' : s.r.fp + value < maxCells := hv
    have hd' : s.r.fp + dst < maxCells := hd
    simp only [inverse_step, hv', hd', ↓reduceIte]
    rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    refine .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, ?_,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, rfl⟩)
    have hge' : ¬ s.r.fp + value < maxCells := by
      have : maxCells ≤ s.r.fp + value := hge
      omega
    simp only [inverse_step, hge', ↓reduceIte]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    refine .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, _, ?_,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, (Arith.Back.observe_keeps s.mem _).2.2.1⟩)
    have hv' : s.r.fp + value < maxCells := hv
    have hge' : ¬ s.r.fp + dst < maxCells := by
      have : maxCells ≤ s.r.fp + dst := hge
      omega
    simp only [inverse_step, hv', hge', ↓reduceIte]
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Inverse.hintOk

end ProverX64V3Clmul.Execute.SegWalk.Inverse
