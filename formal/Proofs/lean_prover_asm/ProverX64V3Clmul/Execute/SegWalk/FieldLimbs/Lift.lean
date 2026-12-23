module

public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): the loop's obligation

`hintOk`: hint `13` (`FieldLimbs`) meets `Loop.HintOk`, given `ExecError::new`, `over`, the
events' `grow_one` and `spread` on the callees' stack below the walk's frame. From the loop's
`HintPre`, the handler's precondition (`HintPre.toHandler`), the hint's fields
(`LoopKit.hintAt_fieldLimbs`) and the program and the pc's other copies (`HintPre.locals2`), then
the handler's contract (`spec`), lifted by `hint_post_hspec`. The model: `runHintS` of the hint is
`fieldLimbsM` (`fieldLimbs_step`), whose `observe` and `putEachSeg` keep the rows, the pending
counts and the bumps (`fieldLimbsM_keeps`); the handler's frame writes miss the loop's
(`fw_keep`).

The handler's `len - 1 ≥ 3` (`len` zero or past the word's three limbs) is the program's bounds
panic (`.LBB520_1683`, 10582), a stop entry of `spec`: an internal panic (`HANDLERS.md`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (cellAt runAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`fieldLimbsM` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem fieldLimbsM_keeps {fp value base len : Nat} {s s' : SegMem GPow}
    (h : fieldLimbsM fp value base len s = .ok s') : SegKeeps s s' := by
  unfold fieldLimbsM at h
  rcases hc : cellAt fp value with f | c
  · simp [hc, bind, Except.bind] at h
  · rcases hb : runAt fp base len with f | b
    · simp [hc, hb, bind, Except.bind] at h
    · simp [hc, hb, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact (observe_segKeeps s c).trans (putEachSeg_keeps _ _ _ _)

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS)
    (q : BitVec 64) (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun _ hp hk ↦ hintFw_free (oc := c.opc s m) rfl fw_free hnw hp hk

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **`FieldLimbs` meets the loop's obligation** (`HintOk`, hint `13`), given `ExecError::new`,
`over`, the events' `grow_one` and `spread` on the callees' stack below the walk's frame and its
return slot. -/
theorem hintOk (hE : ExecErrorNewSpec rt (S - (walkFrame + 8)))
    (hO : OverSpec rt (S - (walkFrame + 8)))
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadSpec rt (S - (walkFrame + 8))) :
    Loop.HintOk K LK rt S 13 := by
  intro k hpl c s i n hp sp h sid m hIs htag P
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨value, base, len, rfl⟩ : ∃ value base len, h = .fieldLimbs value base len := by
    cases h with
    | fieldLimbs value base len => exact ⟨value, base, len, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) value base len :=
    c.LK.hintAt_fieldLimbs _ _ _ _ _ P.hint.2
  show Eventually (step1 Host.exe) _ (⟨m, Host.addrOf (k + 843)⟩ : MachineState)
  exact hint_post_hspec hpl P (fw_keep hnw s (hintAddr hp i) sid m)
    (fieldLimbs_step _ _ _ _ _ _) (fun _ hs' ↦ fieldLimbsM_keeps hs')
    (spec hpl hE hO hG hSp P.toHandler P.locals2 hh)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.hintOk

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
