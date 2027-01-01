module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Proof
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the loop's obligation

`hintOk`: hint `7` (`WitnessHeap`) meets `Loop.HintOk`, given `WitnessStack`'s callees and
`heap_base` on the callees' stack below the walk's frame. As `WitnessStack.hintOk`: the handler's
precondition (`HintPre.toWitness`) and the hint's fields (`LoopKit.hintAt_witnessHeap`); the
handler's contract (`spec`) lifted by `hint_post`: the next hint after the pop, the pop's failure
(`exit_9849`), the pointer's cell past `MAX_CELLS` (`exit_10079`), `heap_base`'s fault
(`exit_9580`), the run past `MAX_CELLS` (`exit_9593`), or a stop. The model: `runHintS` of the hint
(`Witness.witnessHeap_step`); `heap_base` and `putRunSeg` keep the rows, the pending counts and the
bumps (`heapBase_keeps`, `putRunSeg_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverAsm.Model.Execute (maxCells cellAt runHintS popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (outOfMemoryTag)

public section

/-- The handler's frame writes, offsets from `R`. -/
def fwRs : List (Nat × Nat) :=
  [(192, errBytes), (528, 4), (24, 16), (48, 8), (144, 8), (2312, 72), (2384, 72), (2672, 72)]

/-- The handler's frame writes miss the loop's. -/
theorem fw_free : FwFreeIn hintKeepOffs fwRs = true := by decide

/-- **The frame's bytes the handler writes are none the loop keeps.** -/
theorem fw_keep {c : Ctx} (hnw : NoWrap (c.R - 8#64) frameRegBytes) (s : LS) (q : BitVec 64)
    (sid : Nat) (m : MachineData) : ∀ p, fw (c.hctx s q sid m) p → ¬ HintKeep c p :=
  fun p hp hk ↦ by
    have hw : SegWalk.frameW (c.opc s m) fwRs p := by
      rcases hp with ((hp | hp | hp) | hp | hp | hp | hp) | hp | hp
      · exact .inl hp
      · exact .inr ⟨(192, errBytes), by simp [fwRs], hp⟩
      · exact .inr ⟨(528, 4), by simp [fwRs], hp⟩
      · exact .inr ⟨(24, 16), by simp [fwRs], hp⟩
      · exact .inr ⟨(48, 8), by simp [fwRs], hp⟩
      · exact .inr ⟨(144, 8), by simp [fwRs], hp⟩
      · exact .inr ⟨(2312, 72), by simp [fwRs], hp⟩
      · exact .inr ⟨(2384, 72), by simp [fwRs], hp⟩
      · exact .inr ⟨(2672, 72), by simp [fwRs], hp⟩
    exact hintFw_free (oc := c.opc s m) rfl fw_free hnw hw hk

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {E : RunCfg} {rt : Runtime} {S : Nat}

/-- **From the contract's ends to the loop's `HintPost`.** -/
theorem post_of_spec (hR : E.Ok) {k : Nat} (hpl : NativeRustcX64.Placed SegmentsSegment.code k) {c : Ctx} {s : LS} {i n : Nat} {hp sp : BitVec 64} {sid : Nat}
    {m : MachineData} {nm : String} {ptr lo len : Nat} (P : Loop.HintPre c s i n hp sp (.witnessHeap nm ptr lo len) sid m) (hL : LoopIn E c s m)
    {st : MachineState} (hst : SpecPost E k (c.hctx s (hintAddr hp i) sid m) s.r s.hs.ptr s.ent ptr lo len st) :
    Eventually E.tr (Loop.HintPost E c k s (.witnessHeap nm ptr lo len) sid m) st := by
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (P.on.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  refine hint_post hR hL P (fw := fw (c.hctx s (hintAddr hp i) sid m)) (kept := WitnessStack.kept)
      (by simp [WitnessStack.kept]) (fw_keep hnw s (hintAddr hp i) sid m)
      (exits := [9849, 10079, 9580, 9593]) (sc := []) (by decide) (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact exit_9849 hR hpl
        · exact exit_10079 hR hpl
        · exact exit_9580 hR hpl
        · exact exit_9593 hR hpl) ?_
  unfold HintOut
  -- The pointer's cell within `MAX_CELLS`.
  have cell_ok : s.r.fp + ptr < maxCells → cellAt s.r.fp ptr = .ok (s.r.fp + ptr) := fun h ↦ by
    unfold cellAt
    exact runAt_ok (by omega)
  rcases hst with ⟨hpc, hc, hb, s1, hhb, hle, vs, st', hpop', hN⟩ |
    ⟨hpc, hc, hb, s1, hhb, hle, f, hpop', hE'⟩ | ⟨hpc, hge, hO'⟩ |
    ⟨hpc, hc, ⟨e, he⟩, s', tag, hrows, -, hE'⟩ | ⟨hpc, hc, hb, s1, hhb, hgt, hO'⟩ | hs
  · -- the pop: the next hint, the stream's cursor written
    have hpop'' : popStream s.r.streams sid len = .ok (vs, st') := hpop'
    have hhb' : ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (s.r.fp + ptr) s.mem =
        .ok (hb, s1) := hhb
    obtain ⟨hsid, hsz, hnx⟩ := popStream_next hpop''
    have hrun : runHintS s.r (.witnessHeap nm ptr lo len) sid s.mem =
        .ok ({ s.r with streams := st' }, Witness.putRunSeg s1 (hb + lo) vs) := by
      simp only [Witness.witnessHeap_step, cell_ok hc, hhb', runAt_ok (base := hb) hle, hpop'']
    exact .inr (.inr (.inl ⟨hpc, _, _, hrun, hN.toHandlerEnd, hN.step, hsid, hN.streams, hnx,
      ⟨rfl, rfl, hsz, rfl, rfl⟩, (heapBase_keeps hhb').trans (putRunSeg_keeps _ _ _)⟩))
  · -- the pop failing: the error exit 9849
    have hpop'' : popStream s.r.streams sid len = .error f := hpop'
    have hhb' : ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (s.r.fp + ptr) s.mem =
        .ok (hb, s1) := hhb
    have hrun : runHintS s.r (.witnessHeap nm ptr lo len) sid s.mem = .error f := by
      simp only [Witness.witnessHeap_step, cell_ok hc, hhb', runAt_ok (base := hb) hle, hpop'']
    exact .inr (.inl ⟨9849, by simp, hpc, f, faultTag f, s1, hrun, hE', trivial,
      (heapBase_keeps hhb').1⟩)
  · -- the pointer's cell past `MAX_CELLS`: the error exit 10079
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    have hrun : runHintS s.r (.witnessHeap nm ptr lo len) sid s.mem = .error .outOfMemory := by
      have hcE : cellAt s.r.fp ptr = .error .outOfMemory := by
        unfold cellAt
        have : maxCells ≤ s.r.fp + ptr := hge
        exact runAt_err (by omega)
      simp only [Witness.witnessHeap_step, hcE]
    exact .inr (.inl ⟨10079, by simp, hpc, .outOfMemory, outOfMemoryTag, s.mem, hrun,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, rfl⟩)
  · -- `heap_base`'s fault: the error exit 9580
    have he' : ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (s.r.fp + ptr) s.mem =
        .error e := he
    have hrun : runHintS s.r (.witnessHeap nm ptr lo len) sid s.mem = .error e := by
      simp only [Witness.witnessHeap_step, cell_ok hc, he']
    exact .inr (.inl ⟨9580, by simp, hpc, e, tag, s', hrun, hE', trivial, hrows⟩)
  · -- the run past `MAX_CELLS`: the error exit 9593
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, h192, h200⟩⟩ := hO'.err
    have hhb' : ProverAsm.Model.Execute.heapBaseS (M := SegMem GPow) (s.r.fp + ptr) s.mem =
        .ok (hb, s1) := hhb
    have hrun : runHintS s.r (.witnessHeap nm ptr lo len) sid s.mem = .error .outOfMemory := by
      simp only [Witness.witnessHeap_step, cell_ok hc, hhb', runAt_err (base := hb) hgt]
    exact .inr (.inl ⟨9593, by simp, hpc, .outOfMemory, outOfMemoryTag, s1, hrun,
      hO'.mono fun _ h ↦ h.1, ⟨h192, h200⟩, (heapBase_keeps hhb').1⟩)
  · exact .inr (.inr (.inr hs))

/-- **`WitnessHeap` meets the loop's obligation** (`HintOk`, hint `7`), given `ExecError::new`,
`heap_base`, `over`, the events' `grow_one`, `spread` and `Stream::pop` (`Pop.pop_spec`'s contract
within the stack, `PopFailOk`) on the callees' stack below the walk's frame and its return slot. -/
theorem hintOk (hR : E.Ok) (hF : E.Full) (hE : ExecErrorNewE E rt (S - (walkFrame + 8)))
    (hHB : HeapBaseE E rt (S - (walkFrame + 8))) (hO : OverE E rt (S - (walkFrame + 8)))
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      rt (S - (walkFrame + 8)))
    (hSp : SpreadE E rt (S - (walkFrame + 8)))
    (hpop : PopE E) (hps : Pop.popFrame + 8 ≤ S - (walkFrame + 8))
    (hfail : PopFailE E rt (S - (walkFrame + 8))) : Loop.HintOk E K LK rt S 7 := by
  intro k hpl c s i n hp sp h sid m hIs htag P hL hroom
  obtain ⟨-, -, hrt, hS⟩ := hIs
  obtain ⟨nm, ptr, lo, len, rfl⟩ : ∃ nm ptr lo len, h = .witnessHeap nm ptr lo len := by
    cases h with
    | witnessHeap nm ptr lo len => exact ⟨nm, ptr, lo, len, rfl⟩
    | _ => simp [hintTag] at htag
  subst hrt hS
  have hh : HintAt m.dmem (hintAddr hp i) ptr lo len :=
    c.LK.hintAt_witnessHeap _ _ _ _ _ _ P.hint.2
  have hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m) := ⟨hpl, hR, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  have hW : WitnessStack.WOn E k (c.hctx s (hintAddr hp i) sid m) c.K.reads s.hs.ptr := witness_on P hOn hL (P.stream rfl)
  show Eventually E.tr _ (⟨m, Host.addrOf (k + 582)⟩ : MachineState)
  have hsp : Spec E k (c.hctx s (hintAddr hp i) sid m) s.r s.hs.ptr s.ent ptr lo len :=
    spec hW (hroom.mono (Nat.le_trans (by decide : 2 ≤ 6) (Nat.le_add_left 6 _)) (by decide)) hE hL.cache hHB hO hG hSp hpop hps hfail P.toWitness (P.stream rfl) hh
  exact Eventually.bindR hsp fun _ hst ↦ post_of_spec hR hpl P hL hst

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.hintOk

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
