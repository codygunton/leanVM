module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Alloc` handler (x86-64): the loop's obligation

`hintOk`: hint `2` (`Alloc`) meets `Loop.HintOk`, given `ExecError::new`, the cache's insert,
`over`, the events' `grow_one` and `spread` on the callees' stack below the walk's frame. From
the loop's `HintPre`, the handler's precondition (`HintPre.toHandler`), the hint's fields
(`LoopKit.hintAt_alloc`), the program and the pc's other copies (`HintPre.locals2`) and
`next_free` at `524(%rsp)` (`Held.nextFree`), then the handler's contract (`spec`), lifted by
`hint_postNF` (the handler moves `next_free`) with the error exits' `exit_9593` and `exit_9580`.
The model: `runHintS` of the hint is `allocateS` (`allocate_step`), whose `allocTail` keeps the
rows and the pending counts (`allocTail_seg`); the handler's frame writes touch of the loop's
only `next_free` (`fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells allocateS runHintS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`allocTail` keeps the rows and the pending counts**: `g_grow`, `g_note`, `ensure` and
`g_pow` may only give the segment up or note a cell, and `put` records no row. -/
theorem allocTail_seg (s : SegMem GPow) (nf nf' cell : Nat) :
    (allocTail s nf nf' cell).seg.rows = s.seg.rows ∧
      (allocTail s nf nf' cell).seg.pending = s.seg.pending ∧
      (allocTail s nf nf' cell).seg.nbump = s.seg.nbump := by
  have hG : (s.gGrow nf').seg.rows = s.seg.rows ∧ (s.gGrow nf').seg.pending = s.seg.pending ∧
      (s.gGrow nf').seg.nbump = s.seg.nbump := by
    unfold SegMem.gGrow; split <;> exact ⟨rfl, rfl, rfl⟩
  have hN := FrameAddress.gNote_seg (s.gGrow nf') nf
  set s0 := (s.gGrow nf').gNote nf
  set s1 := if nf < nf' then s0.ensure (nf' - 1) else s0 with hs1
  have hE : s1.seg.rows = s0.seg.rows ∧ s1.seg.pending = s0.seg.pending ∧
      s1.seg.nbump = s0.seg.nbump := by
    rw [hs1]; split <;> exact ⟨rfl, rfl, rfl⟩
  have hP : (s1.gPow nf).2.seg.rows = s1.seg.rows ∧
      (s1.gPow nf).2.seg.pending = s1.seg.pending ∧ (s1.gPow nf).2.seg.nbump = s1.seg.nbump := by
    unfold SegMem.gPow; split <;> exact ⟨rfl, rfl, rfl⟩
  have e : allocTail s nf nf' cell =
      (s1.gPow nf).2.put cell (LeanVM.Parameters.ofK (s1.gPow nf).1) := rfl
  rw [e]
  exact ⟨(SegMem.put_rows _ _ _).trans (hP.1.trans (hE.1.trans (hN.1.trans hG.1))),
    (SegMem.put_pending _ _ _).trans (hP.2.1.trans (hE.2.1.trans (hN.2.1.trans hG.2.1))),
    (SegMem.put_nbump _ _ _).trans (hP.2.2.trans (hE.2.2.trans (hN.2.2.trans hG.2.2)))⟩

/-- The handler's frame writes (`fw` but the return slot) touch of the loop's only
`next_free`. -/
theorem fw_free : FwFreeIn hintKeepOffsNF
    [(24, 28), (192, errBytes), (524, 52), (848, 16), (1092, 4), (1536, 48)] = true := by decide

/-- **The frame's bytes the handler writes are, of those the loop keeps, `next_free`'s.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) :
    ∀ p, fw (c.hctx s q sid m) p → HintKeep c p → InRange (c.slot 524) 4 p := fun p hp hk ↦ by
  have hw : SegWalk.frameW (c.opc s m)
      [(24, 28), (192, errBytes), (524, 52), (848, 16), (1092, 4), (1536, 48)] p := by
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr ⟨(24, 28), by simp, hp⟩
    · exact .inr ⟨(192, errBytes), by simp, hp⟩
    · exact .inr ⟨(524, 52), by simp, hp⟩
    · exact .inr ⟨(848, 16), by simp, hp⟩
    · exact .inr ⟨(1092, 4), by simp, hp⟩
    · exact .inr ⟨(1536, 48), by simp, hp⟩
  exact hintFwNF_free (oc := c.opc s m) rfl fw_free hnw hw hk

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **`Alloc` meets the loop's obligation** (`HintOk`, hint `2`), given `ExecError::new`, the
cache's insert, `over`, the events' `grow_one` and `spread` on the callees' stack below the walk's
frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hI : CacheInsertE E rt (S - (walkFrame + 8))) (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 2 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨ptr, size, rfl⟩ : ∃ ptr size, h = .alloc ptr size := by
    cases h with
    | alloc ptr size => exact ⟨ptr, size, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) ptr size := c.LK.hintAt_alloc _ _ _ _ P.hint.2
  have hnf : WordAt m.dmem (c.R + 524#64) 4 s.r.nextFree := P.on.held.nextFree
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 507)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) ptr size s.r.nextFree :=
    spec hOn hE hI hL.cache hO hG hSp P.toHandler hh P.locals2 hnf
  have hrun : runHintS (M := SegMem GPow) s.r (.alloc ptr size) sid s.mem =
      allocateS (M := SegMem GPow) s.r ptr size s.mem := rfl
  refine Eventually.bindR hsp fun st hst ↦
    hint_postNF hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (fw_keep hnw s (hintAddr hp i) sid m) (exits := [9593, 9580]) (sc := [])
      (by decide) (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact exit_9593 hR hpl
        · exact exit_9580 hR hpl) ?_
  unfold HintOutNF
  rcases hst with ⟨hpc, hlt, hle, hN, hNF⟩ | ⟨hpc, hge, hO'⟩ | ⟨hpc, hlt, hgt, hO'⟩ | hs
  · have hlt' : s.r.fp + ptr < maxCells := hlt
    have hle' : s.r.nextFree + size ≤ maxCells := hle
    refine .inl ⟨hpc, { s.r with nextFree := s.r.nextFree + size }, _, ?_, hN, hNF,
      ⟨rfl, rfl, rfl, rfl⟩, allocTail_seg _ _ _ _⟩
    rw [hrun, allocate_step]
    simp only [hlt', hle', ↓reduceIte]
    rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    refine .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, ?_,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, rfl⟩)
    have hge' : ¬ s.r.fp + ptr < maxCells := by
      have : maxCells ≤ s.r.fp + ptr := hge
      omega
    rw [hrun, allocate_step]
    simp only [hge', ↓reduceIte]
  · have hlt' : s.r.fp + ptr < maxCells := hlt
    have hgt' : ¬ s.r.nextFree + size ≤ maxCells := by
      have : maxCells < s.r.nextFree + size := hgt
      omega
    refine .inr (.inl ⟨9580, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, ?_, hO',
      trivial, rfl⟩)
    rw [hrun, allocate_step]
    simp only [hlt', hgt', ↓reduceIte]
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Alloc.hintOk

end ProverX64V3Clmul.Execute.SegWalk.Alloc
