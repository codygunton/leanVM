module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64): the loop's obligation

`hintOk`: hint `9` (`BitDecompose`) meets `Loop.HintOk`, under a run `ρ` that is well-formed and full, given `ExecError::new`, `over`, the
events' `grow_one`, `spread` and `heap_base` on the callees' stack below the walk's frame. From the
loop's `HintPre`, the handler's precondition (`HintPre.toHandler`), the hint's fields
(`LoopKit.hintAt_bitDecompose`) and the program and the pc's other copies (`HintPre.locals2`),
then the handler's contract (`spec`), lifted by `hint_post_hspec`. The model: `runHintS` of the
hint is `bitDecomposeM` (`bitDecompose_step`), whose `observe`, bits' base and `putEachSeg` keep
the rows, the pending counts and the bumps (`bitDecomposeM_keeps`); the handler's frame writes
miss the loop's (`fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (cellAt bitsBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

public section

/-- **`bitDecomposeM` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem bitDecomposeM_keeps {fp value nbits : Nat} {bits : Exec.BitsDest} {s s' : SegMem GPow}
    (h : bitDecomposeM fp value bits nbits s = .ok s') : SegKeeps s s' := by
  unfold bitDecomposeM at h
  rcases hc : cellAt fp value with f | c
  · simp [hc, bind, Except.bind] at h
  · rcases hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe c).2 with f | ⟨bb, s1⟩
    · simp [hc, hb, bind, Except.bind] at h
    · simp [hc, hb, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact (observe_segKeeps s c).trans ((bitsBase_keeps hb).trans (putEachSeg_keeps _ _ _ _))

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS)
    (q : BitVec 64) (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun _ hp hk ↦ hintFw_free (oc := c.opc s m) rfl fw_free hnw hp hk

variable [Host] {ρ : RunCfg} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **`BitDecompose` meets the loop's obligation** (`HintOk`, hint `9`), under a run `ρ` that is well-formed and full, given `ExecError::new`,
`over`, the events' `grow_one`, `spread` and `heap_base` on the callees' stack below the walk's
frame and its return slot. -/
theorem hintOk (hR : ρ.Ok) (hF : ρ.Full) (hE : ExecErrorNewE ρ rt (S - (walkFrame + 8)))
    (hO : OverE ρ rt (S - (walkFrame + 8)))
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE ρ rt (S - (walkFrame + 8))) (hHB : HeapBaseE ρ rt (S - (walkFrame + 8))) :
    Loop.HintOk ρ K LK rt S 9 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hI hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨value, bits, nbits, rfl⟩ : ∃ value bits nbits, h = .bitDecompose value bits nbits := by
    cases h with
    | bitDecompose value bits nbits => exact ⟨value, bits, nbits, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hf : WalkMem.bitDecomposeFields m.dmem (hintAddr hp i) value bits nbits :=
    c.LK.hintAt_bitDecompose _ _ _ _ _ P.hint.2
  have hh : HintAt m.dmem (hintAddr hp i) value bits nbits :=
    ⟨hf.1, by cases bits <;> exact hf.2.2, hf.2.1⟩
  have hnb : nbits ≤ 192 := P.wf
  show Eventually ρ.tr _ (⟨m, Host.addrOf (k + 467)⟩ : MachineState)
  exact hint_post_hspec hR hI hpl P (fw_keep hnw s (hintAddr hp i) sid m)
    (bitDecompose_step _ _ _ _ _ _) (fun _ hs' ↦ bitDecomposeM_keeps hs')
    (spec ⟨hpl, hR, hF, hI.hctx hroom _ _, hI.at P.hintReads.2⟩
      (hroom.mono (Nat.le_trans (by decide : 3 ≤ 6) (Nat.le_add_left 6 _)) (by decide)) hE hO hG hSp hHB hI.cache P.toHandler P.locals2 hh hnb)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.BitDecompose.hintOk

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose
