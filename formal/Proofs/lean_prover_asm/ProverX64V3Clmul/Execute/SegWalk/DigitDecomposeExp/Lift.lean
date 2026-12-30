module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64): the loop's obligation

`hintOk`: hint `11` (`DigitDecomposeExp`) meets `Loop.HintOk`, under a run `ρ` that is well-formed and full, given `ExecError::new`, `over`, the
events' `grow_one`, `spread`, `heap_base` and `bounded_dlog` (on its stack `Sd` below its frame)
on the callees' stack below the walk's frame. From the loop's `HintPre`, the handler's
precondition (`HintPre.toHandler`), the hint's fields (`LoopKit.hintAt_digitDecomposeExp`), the
program and the pc's other copies (`HintPre.locals2`) and `nbits < 81`, `digitBits ≤ 64`
(`HintPre.wf`, the plan's `hintWF`), then the handler's contract (`spec`), lifted by
`hint_post_hspec`. The model: `runHintS` of the hint is `digitDecomposeExpM`
(`digitDecomposeExp_step`), whose `observe`s, start, bits' base and `putEachSeg` keep the rows, the
pending counts and the bumps (`digitDecomposeExpM_keeps`); the handler's frame writes miss the
loop's (`fw_keep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (cellAt bitsBaseS inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

public section

/-- **The start keeps the rows, the pending counts and the bumps** where it succeeds: none, or the
start cell's `observe`. -/
theorem startOf_keeps {fp start st : Nat} {startCell : Option Nat} {s s' : SegMem GPow}
    (h : startOf fp start startCell s = .ok (st, s')) : SegKeeps s s' := by
  cases startCell with
  | none =>
    simp only [startOf, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ SegKeeps.rfl' s
  | some cs =>
    unfold startOf at h
    rcases hc : cellAt fp cs with f | c
    · simp [hc, bind, Except.bind] at h
    · rcases hk : inK (s.observe c).1.word with f | x
      · simp [hc, hk, bind, Except.bind] at h
      · rcases hd : LeanVM.Prover.Exec.boundedDlog x 7 with _ | n
        · simp [hc, hk, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        · simp [hc, hk, hd, bind, Except.bind, pure, Except.pure] at h
          exact h.2 ▸ observe_segKeeps s c

/-- **`digitDecomposeExpM` keeps the rows, the pending counts and the bumps** where it succeeds. -/
theorem digitDecomposeExpM_keeps {fp value nbits ndigits digitBits start : Nat}
    {dst : Exec.BitsDest} {startCell : Option Nat} {s s' : SegMem GPow}
    (h : digitDecomposeExpM fp value dst nbits ndigits digitBits start startCell s = .ok s') :
    SegKeeps s s' := by
  unfold digitDecomposeExpM at h
  rcases hc : cellAt fp value with f | c
  · simp [hc, bind, Except.bind] at h
  · rcases hk : inK (s.observe c).1.word with f | x
    · simp [hc, hk, bind, Except.bind] at h
    · rcases hd : LeanVM.Prover.Exec.boundedDlog x nbits with _ | n
      · simp [hc, hk, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      · rcases hst : startOf fp start startCell (s.observe c).2 with f | ⟨st, s1⟩
        · simp [hc, hk, hd, hst, bind, Except.bind] at h
        · rcases hb : bitsBaseS (M := SegMem GPow) fp dst ndigits s1 with f | ⟨bb, s2⟩
          · simp [hc, hk, hd, hst, hb, bind, Except.bind] at h
          · simp [hc, hk, hd, hst, hb, bind, Except.bind, pure, Except.pure] at h
            subst h
            exact (observe_segKeeps s c).trans ((startOf_keeps hst).trans
              ((bitsBase_keeps hb).trans (putEachSeg_keeps _ _ _ _)))

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS)
    (q : BitVec 64) (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun _ hp hk ↦ hintFw_free (oc := c.opc s m) rfl fw_free hnw hp hk

/-- **The hint's fields as the handler reads them** (`HintAt`), from `LoopKit`'s
(`WalkMem.digitDecomposeExpFields`): the same words, the start cell's at `36` (`32 + 4`). -/
theorem hintAt_of_fields {d : DataMem} {a : BitVec 64} {value nbits ndigits digitBits start : Nat}
    {dst : Exec.BitsDest} {startCell : Option Nat}
    (hf : WalkMem.digitDecomposeExpFields d a value dst nbits ndigits digitBits start startCell) :
    HintAt d a value dst nbits ndigits digitBits start startCell := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
  refine ⟨h1, by cases dst <;> exact h6, h2, h3, h4, h5, ?_⟩
  cases startCell with
  | none => exact h7
  | some x =>
    have e : a + 36#64 = a + 32#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨h7.1, e ▸ h7.2⟩

variable [Host] {ρ : RunCfg} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}

/-- **`DigitDecomposeExp` meets the loop's obligation** (`HintOk`, hint `11`), given
`ExecError::new`, `over`, the events' `grow_one`, `spread`, `heap_base` and `bounded_dlog` (on the
stack `Sd`, `Sd + dlogFrame` the callees') on the callees' stack below the walk's frame and its
return slot. -/
theorem hintOk (hR : ρ.Ok) (hF : ρ.Full) (hE : ExecErrorNewE ρ rt (S - (walkFrame + 8)))
    (hO : OverE ρ rt (S - (walkFrame + 8)))
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE ρ rt (S - (walkFrame + 8))) (hHB : HeapBaseE ρ rt (S - (walkFrame + 8)))
    (hD : BoundedDlogE ρ rt (S - (walkFrame + 8))) :
    Loop.HintOk ρ K LK rt S 11 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hI hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨value, dst, nbits, ndigits, digitBits, start, startCell, rfl⟩ :
      ∃ value dst nbits ndigits digitBits start startCell,
        h = .digitDecomposeExp value dst nbits ndigits digitBits start startCell := by
    cases h with
    | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      exact ⟨value, dst, nbits, ndigits, digitBits, start, startCell, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hh : HintAt m.dmem (hintAddr hp i) value dst nbits ndigits digitBits start startCell :=
    hintAt_of_fields (c.LK.hintAt_digitDecomposeExp _ _ _ _ _ _ _ _ _ P.hint.2)
  have hwf : nbits < 81 ∧ digitBits ≤ 64 := P.wf
  show Eventually ρ.tr _ (⟨m, Host.addrOf (k + 347)⟩ : MachineState)
  exact hint_post_hspec hR hI hpl P (fw_keep hnw s (hintAddr hp i) sid m)
    (digitDecomposeExp_step _ _ _ _ _ _ _ _ _ _) (fun _ hs' ↦ digitDecomposeExpM_keeps hs')
    (spec ⟨hpl, hR, hF, hI.hctx hroom _ _, hI.at P.hintReads.2⟩
      (hroom.mono (Nat.le_trans (by decide : 4 ≤ 6) (Nat.le_add_left 6 _)) (by decide)) hE hO hG hSp hHB hI.cache hD P.toHandler P.locals2 hh hwf.1 hwf.2)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.hintOk

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp
