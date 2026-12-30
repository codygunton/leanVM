module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64): the loop's obligation

`hintOk`: hint `8` (`Log2Ceil`) meets `Loop.HintOk`, under a run `ρ` that is well-formed and full, given `ExecError::new`, `over`, the events'
`grow_one`, `spread` and `heap_base` on the callees' stack below the walk's frame. From the loop's
`HintPre`, the handler's precondition (`HintPre.toHandler`), the hint's fields
(`LoopKit.hintAt_log2Ceil`), the program and the pc's other copies (`HintPre.locals2`) and
`nbits ≤ 128` (`HintPre.wf`, the plan's `hintWF`), then the handler's contract (`spec`), lifted
by `hint_post_hspec`. The model: `runHintS` of the hint is `log2CeilM` (`log2Ceil_step`), whose
bits' base, reads (`log2Word`) and `put` keep the rows, the pending counts and the bumps
(`log2CeilM_keeps`); the handler's frame writes miss the loop's (`fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (cellAt bitsBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

public section

/-- **The read loop keeps the rows, the pending counts and the bumps**: each read is an
`observe`. -/
theorem log2Word_keeps (s : SegMem GPow) (b : Nat) : ∀ n, SegKeeps s (log2Word s b n).2
  | 0 => SegKeeps.rfl' s
  | j + 1 => by
    rw [log2Word_succ]
    exact (log2Word_keeps s b j).trans (observe_segKeeps _ _)

/-- **`log2CeilM` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem log2CeilM_keeps {fp dst nbits floor : Nat} {bits : Exec.BitsDest} {s s' : SegMem GPow}
    (h : log2CeilM fp bits dst nbits floor s = .ok s') : SegKeeps s s' := by
  unfold log2CeilM at h
  rcases hb : bitsBaseS (M := SegMem GPow) fp bits nbits s with f | ⟨b, s1⟩
  · simp [hb, bind, Except.bind] at h
  · rcases hc : cellAt fp dst with f | c
    · simp [hb, hc, bind, Except.bind] at h
    · simp [hb, hc, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact (bitsBase_keeps hb).trans ((log2Word_keeps s1 b nbits).trans (put_segKeeps _ _ _))

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS)
    (q : BitVec 64) (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun _ hp hk ↦ hintFw_free (oc := c.opc s m) rfl fw_free hnw hp hk

variable [Host] {ρ : RunCfg} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **`Log2Ceil` meets the loop's obligation** (`HintOk`, hint `8`), under a run `ρ` that is well-formed and full, given `ExecError::new`,
`over`, the events' `grow_one`, `spread` and `heap_base` on the callees' stack below the walk's
frame and its return slot. -/
theorem hintOk (hR : ρ.Ok) (hF : ρ.Full) (hE : ExecErrorNewE ρ rt (S - (walkFrame + 8)))
    (hO : OverE ρ rt (S - (walkFrame + 8)))
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE ρ rt (S - (walkFrame + 8))) (hHB : HeapBaseE ρ rt (S - (walkFrame + 8))) :
    Loop.HintOk ρ K LK rt S 8 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hI hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨bits, dst, nbits, floor, rfl⟩ :
      ∃ bits dst nbits floor, h = .log2Ceil bits dst nbits floor := by
    cases h with
    | log2Ceil bits dst nbits floor => exact ⟨bits, dst, nbits, floor, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hf : WalkMem.log2CeilFields m.dmem (hintAddr hp i) bits dst nbits floor :=
    c.LK.hintAt_log2Ceil _ _ _ _ _ _ P.hint.2
  have hh : HintAt m.dmem (hintAddr hp i) bits dst nbits floor :=
    ⟨by cases bits <;> exact hf.2.2.2, hf.1, hf.2.1, hf.2.2.1⟩
  have hnb : nbits ≤ 128 := P.wf
  show Eventually ρ.tr _ (⟨m, Host.addrOf (k + 1076)⟩ : MachineState)
  have hsp : Spec ρ k (c.hctx s (hintAddr hp i) sid m) bits dst nbits floor :=
    spec (c := c.hctx s (hintAddr hp i) sid m) ⟨hpl, hR, hF, hI.hctx hroom _ _, hI.at P.hintReads.2⟩
      (hroom.mono (show nbits + 2 ≤ nbits + ProverAsm.Model.Execute.destReads bits + 6 by omega) (by decide)) hE hO hG hSp hHB hI.cache P.toHandler P.locals2 hh hnb
  exact hint_post_hspec hR hI hpl P (fw_keep hnw s (hintAddr hp i) sid m)
    (log2Ceil_step s.r bits dst nbits floor sid s.mem) (fun _ hs' ↦ log2CeilM_keeps hs') hsp

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.hintOk

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil
