module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the loop's obligation

`hintOk`: hint `0` (`FrameAddress`) meets `Loop.HintOk`, given the cache's insert and
`ExecError::new` on the callees' stack below the walk's frame. From the loop's `HintPre`, the
handler's precondition (`HintPre.toHandler`) and the hint's offset (`LoopKit.hintAt_frameAddress`),
then the handler's contract (`spec`), lifted by `hint_post` with the error exit's `exit_9716`. The
model: `runHintS` of the hint is `g_note(fp + o)` or `OutOfMemory` (`frameAddress_step`); `g_note`
keeps the rows and the pending counts (`gNote_seg`); the handler's frame writes miss the loop's
(`fw_free`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`g_note` keeps the rows and the pending counts.** -/
theorem gNote_seg (s : SegMem GPow) (k : Nat) :
    (s.gNote k).seg.rows = s.seg.rows ∧ (s.gNote k).seg.pending = s.seg.pending ∧
      (s.gNote k).seg.nbump = s.seg.nbump := by
  cases hc : s.mem.g.covers k
  · rw [gNote_uncovered hc]
    exact ⟨rfl, rfl, rfl⟩
  · rw [gNote_covered hc]
    exact ⟨rfl, rfl, rfl⟩

/-- The handler's frame writes (`fw`: the return slot, the error, the fault's tag) miss the
loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs [(192, errBytes), (528, 4)] = true := by decide

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

omit [Host] in
/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun p hp hk ↦ by
    have hw : SegWalk.frameW (c.opc s m) [(192, errBytes), (528, 4)] p := by
      rcases hp with hp | hp | hp
      · exact .inl hp
      · exact .inr ⟨_, List.mem_cons_self, hp⟩
      · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩
    exact hintFw_free (oc := c.opc s m) rfl fw_free hnw hw hk

/-- **`FrameAddress` meets the loop's obligation** (`HintOk`, hint `0`), given the cache's insert
and `ExecError::new` on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hI : CacheInsertE E rt (S - (walkFrame + 8)))
    (hE : ExecErrorNewE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 0 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨o, rfl⟩ : ∃ o, h = .frameAddress o := by
    cases h with
    | frameAddress o => exact ⟨o, rfl⟩
    | _ => simp [hintTag] at htag
  have hI' : CacheInsertE E c.rt c.hS := by
    subst hrt hS
    exact hI
  have hE' : ExecErrorNewE E c.rt c.hS := by
    subst hrt hS
    exact hE
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) o := c.LK.hintAt_frameAddress _ _ _ P.hint.2
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 269)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) o := spec hpl hR hF (hL.hctx hroom _ _) (hL.at P.hintReads.2) hI' hL.cache hE' P.toHandler hh
  refine Eventually.bindR hsp fun st hst ↦
    hint_post hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (fw_keep hnw s (hintAddr hp i) sid m) (exits := [9716]) (sc := []) (by decide)
      (fun e he ↦ by rw [List.mem_singleton.1 he]; exact exit_9716 hR hpl) ?_
  unfold HintOut
  rcases hst with ⟨hpc, hlt, hN⟩ | ⟨hpc, hge, hO, hR⟩ | hs
  · refine .inl ⟨hpc, s.r, s.mem.gNote (s.r.fp + o), ?_, hN, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      gNote_seg _ _⟩
    have hlt' : s.r.fp + o < maxCells := hlt
    simp only [frameAddress_step, hlt', ↓reduceIte]
  · refine .inr (.inl ⟨9716, List.mem_singleton_self _, hpc, .outOfMemory, outOfMemoryTag, s.mem,
      ?_, hO, hR, rfl⟩)
    have hge' : ¬ s.r.fp + o < maxCells := by
      have : maxCells ≤ s.r.fp + o := hge
      omega
    simp only [frameAddress_step, hge', ↓reduceIte]
  · exact .inr (.inr (.inr hs))

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.FrameAddress.hintOk

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
