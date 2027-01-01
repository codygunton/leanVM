module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Loop.WitnessLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the loop's obligation

`hintOk`: hint `6` (`WitnessStack`) meets `Loop.HintOk`, given `ExecError::new`, `over`, the
events' `grow_one`, `spread`, `Stream::pop` (its success, `Pop.pop_spec`'s contract, with its frame
within the callees' stack, and its failure, `PopFailOk`) on the callees' stack below the walk's
frame. From the loop's `HintPre`: the handler's precondition (`HintPre.toWitness`, the run's
streams in the taken streams' `Vec`) and the hint's fields (`LoopKit.hintAt_witnessStack`); then
the handler's contract (`spec`), lifted by `hint_post`: the next hint after the pop (its cursor
written, `popStream_next`), the pop's failure at 9849 (`exit_9849`), `OutOfMemory` at 9593
(`exit_9593`), or a stop. The model: `runHintS` of the hint (`Witness.witnessStack_step`), whose
`putRunSeg` keeps the rows, the pending counts and the bumps (`putRunSeg_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (outOfMemoryTag)

public section

/-- The handler's frame writes, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(192, errBytes), (528, 4), (24, 16), (48, 8), (144, 8), (2312, 72)]

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun p hp hk ↦ by
    have hw : SegWalk.frameW (c.opc s m) fwRs p := by
      rcases hp with (hp | hp | hp) | hp | hp | hp | hp
      · exact .inl hp
      · exact .inr ⟨(192, errBytes), by simp [fwRs], hp⟩
      · exact .inr ⟨(528, 4), by simp [fwRs], hp⟩
      · exact .inr ⟨(24, 16), by simp [fwRs], hp⟩
      · exact .inr ⟨(48, 8), by simp [fwRs], hp⟩
      · exact .inr ⟨(144, 8), by simp [fwRs], hp⟩
      · exact .inr ⟨(2312, 72), by simp [fwRs], hp⟩
    exact hintFw_free (oc := c.opc s m) rfl fw_free hnw hw hk

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **From the contract's ends to the loop's `HintPost`.** -/
theorem post_of_spec (hR : E.Ok) {k : Nat} (hpl : NativeRustcX64.Placed SegmentsSegment.code k) {c : Ctx} {s : LS} {i n : Nat} {hp sp : BitVec 64} {sid : Nat}
    {m : MachineData} {nm : String} {base len : Nat} (P : Loop.HintPre c s i n hp sp (.witnessStack nm base len) sid m) (hL : LoopIn E c s m)
    {st : MachineState} (hst : SpecPost E k (c.hctx s (hintAddr hp i) sid m) s.r s.hs.ptr s.ent base len st) :
    Eventually E.tr (Loop.HintPost E c k s (.witnessStack nm base len) sid m) st := by
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  refine hint_post hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := kept) (by simp [kept])
      (fw_keep hnw s (hintAddr hp i) sid m) (exits := [9849, 9593]) (sc := [])
      (by decide) (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact exit_9849 hR hpl
        · exact exit_9593 hR hpl) ?_
  unfold HintOut
  rcases hst with ⟨hpc, hle, vs, st', hpop', hN⟩ | ⟨hpc, hle, f, hpop', hE'⟩ |
    ⟨hpc, hgt, hO'⟩ | hs
  · -- the pop: the next hint, the stream's cursor written
    have hpop'' : ProverAsm.Model.Execute.popStream s.r.streams sid len = .ok (vs, st') := hpop'
    obtain ⟨hsid, hsz, hnx⟩ := popStream_next hpop''
    have hrun : ProverAsm.Model.Execute.runHintS s.r (.witnessStack nm base len) sid s.mem =
        .ok ({ s.r with streams := st' }, Witness.putRunSeg s.mem (s.r.fp + base) vs) := by
      rw [Witness.witnessStack_step, runAt_ok (base := s.r.fp) hle, hpop'']
    exact .inr (.inr (.inl ⟨hpc, _, _, hrun, hN.toHandlerEnd, hN.step, hsid, hN.streams, hnx,
      ⟨rfl, rfl, hsz, rfl, rfl⟩, putRunSeg_keeps _ _ _⟩))
  · -- the pop failing: the error exit 9849
    have hrun : ProverAsm.Model.Execute.runHintS s.r (.witnessStack nm base len) sid s.mem =
        .error f := by
      have hpop'' : ProverAsm.Model.Execute.popStream s.r.streams sid len = .error f := hpop'
      rw [Witness.witnessStack_step, runAt_ok (base := s.r.fp) hle, hpop'']
    exact .inr (.inl ⟨9849, by simp, hpc, f, faultTag f, s.mem, hrun, hE', trivial, rfl⟩)
  · -- `OutOfMemory`: the error exit 9593
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    have hrun : ProverAsm.Model.Execute.runHintS s.r (.witnessStack nm base len) sid s.mem =
        .error .outOfMemory := by
      rw [Witness.witnessStack_step, runAt_err (base := s.r.fp) hgt]
    exact .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, hrun,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, rfl⟩)
  · exact .inr (.inr (.inr hs))

/-- **`WitnessStack` meets the loop's obligation** (`HintOk`, hint `6`), given `ExecError::new`,
`over`, the events' `grow_one`, `spread` and `Stream::pop` (`Pop.pop_spec`'s contract within the
stack, `PopFailOk`) on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8)))
    (hpop : PopE E) (hps : Pop.popFrame + 8 ≤ S - (walkFrame + 8))
    (hfail : PopFailE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 6 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨nm, base, len, rfl⟩ : ∃ nm base len, h = .witnessStack nm base len := by
    cases h with
    | witnessStack nm base len => exact ⟨nm, base, len, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hh : HintAt m.dmem (hintAddr hp i) base len :=
    c.LK.hintAt_witnessStack _ _ _ _ _ P.hint.2
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  have hW : WitnessStack.WOn E k (c.hctx s (hintAddr hp i) sid m) c.K.reads s.hs.ptr := witness_on P hOn hL (P.stream rfl)
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 886)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) s.r s.hs.ptr s.ent base len :=
    spec hW hE hO hG hSp hpop hps hfail P.toWitness (P.stream rfl) hh
  exact Eventually.bindR hsp fun _ hst ↦ post_of_spec hR hpl P hL hst

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.WitnessStack.hintOk

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
