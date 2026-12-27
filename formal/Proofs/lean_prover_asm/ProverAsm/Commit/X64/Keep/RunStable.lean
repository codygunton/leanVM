module

public import ProverAsm.Commit.X64.Keep.RunEntry
import ProverAsm.Heavy

/-!
# Another claim's step keeps the boundaries of a sink call, the initializer open or not

The field `stable` for the boundaries `RunAt0` and `RunAt1`. Another claim makes the steps of one of its segments in the
model with the opener (`runLab`, `OtherSteps`). They can have the begin or the publication of the initializer.

- `RunSite`: the facts of the site that the boundaries' proofs use.
- `OtherMove`: what the job gives when another claim has moved: the model's step, the representation after it, this
  claim's stack and rows as before, and the runtime's side: the job's blocks live, no byte of this call or of the job
  taken, new blocks off this call.
- `otherStep_once`: another claim's steps keep flags that are allocated. `runReady_step`: each step keeps this call's
  block ready.
- `RunJob.other`: the job's part of each boundary holds after the move.
- `RunAt0.stable`, `RunAt1.stable`: the two fields. The machine's part of a boundary reads the registers, the program
  counter and the call's stack alone (`ClaimFrame.of_mem`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-! ## The model's step -/

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {first : Nat} {c' : Claim} {s : DataMem × (Claim → RLoc)}

/-- **A step of the model with the opener, without the flags**, is no step or a step of the published model. -/
theorem runLabel_drop {x : RunStep} (hx : x ∈ runLabels cx p base uptr N cut Arena fa first c') :
    dropRun (liftStep c' (x.fn p) s) = dropRun s ∨
      ∃ f ∈ pSteps cx p base uptr N cut Arena fa first c',
        dropRun (liftStep c' (x.fn p) s) = liftStep c' f (dropRun s) := by
  cases x with
  | opens => exact .inl dropRun_opens
  | run f =>
    refine .inr ⟨f, ?_, dropRun_run f⟩
    rw [← runLabels_model]
    exact List.mem_filterMap.mpr ⟨_, hx, rfl⟩
  | publishes f =>
    refine .inr ⟨f, ?_, dropRun_publishes f⟩
    rw [← runLabels_model]
    exact List.mem_filterMap.mpr ⟨_, hx, rfl⟩

end

/-- **A claim's steps leave the other claims' local states.** -/
theorem runSteps_loc_other {Loc : Type} {c c' : Claim} (hne : c' ≠ c) (fs : List (DataMem × Loc → DataMem × Loc)) :
    ∀ s : DataMem × (Claim → Loc), (runSteps (fs.map (liftStep c)) s).2 c' = s.2 c' := by
  induction fs with
  | nil => exact fun _ ↦ rfl
  | cons f fs ih =>
    intro s
    refine (ih (liftStep c f s)).trans ?_
    unfold liftStep
    simp only [hne, ↓reduceIte]

section
variable [Host]

/-- **The steps of the sink's claims in the window `w`**, the model with the opener. -/
noncomputable abbrev runLab (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (c : Claim) : List (DataMem × RLoc → DataMem × RLoc) :=
  (runLabels cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c).map (RunStep.fn (frameAt m0 1344))

/-- **The site's facts**: `commit_keeping`'s precondition, the loaded image, the places of the job's blocks, the
context, and the place `a` of the model's flags. -/
structure RunSite (rt : Runtime) (S Ss : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (m0 : MachineData) (lanes : Nat) (pin : JPins) (cx : Ctx) (a : BitVec 64) : Prop where
  pre : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0
  stack : 8 ≤ S
  frame : Absorb.fsz ≤ Ss
  image : ReadImage m0
  pins : ∃ σp dp, PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp
  ctx : KeepCtx cx T lanes m0 msg
  place : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)

/-- **Another claim has moved** while claim `c` is in the call for block `i`, entered with `m`: memory went from `M` to
`M'`, the ghost state from `γ` to `γ'`, the model from `s` to `s'`.

- `step`, `rep`: steps of another claim, on other blocks, or none; `M'` represents `s'`.
- `same`: this call's stack and rows are as before.
- `live`, `own`, `fresh`: the runtime there. The job's blocks are live, the runtime took no byte of this call or of the
  job, and what it can hand out is in the job's `Fresh`.
- `block`: a new block of the job is off this call's stack and rows. -/
structure OtherMove (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (M : DataMem) (γ : Ghost) (s : DataMem × (Claim → RLoc)) (M' : DataMem) (γ' : Ghost)
    (s' : DataMem × (Claim → RLoc)) : Prop where
  step : OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (runLab cx σ0 T sc lanes m0 pin a w) c s s'
  rep : RunRep rt cx σ0 T sc lanes m0 pin a w M' γ' s'
  same : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
    M'.get? q = M.get? q
  live : ∀ b ∈ readHeap lanes m0 pin M', b ∈ γ'.rt.live
  own : ∀ q, γ'.rt.own q → γ.rt.own q ∨ ¬ (scratchRet m Ss q ∨
    InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨ readJ m0 lanes pin q)
  fresh : RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) γ'.rt M'
  block : ∀ b ∈ readHeap lanes m0 pin M', b ∈ readHeap lanes m0 pin M ∨ ∀ q, InRange b.1 b.2 q →
    ¬ (scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)

variable {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ γ' : Ghost} {s s' : DataMem × (Claim → RLoc)}

/-- Some memory represents the model's state without the flags. -/
theorem RunRep.model (h : RunRep rt cx σ0 T sc lanes m0 pin a w M γ s) :
    ∃ M1, readPRepAt cx σ0 T sc lanes m0 pin a w M1 (dropRun s) := by
  rcases h.2 with h | ⟨c, M0, h⟩
  · exact ⟨M, h.rep⟩
  · exact ⟨M0, h.rep⟩

/-- **The sink's claims keep the flags allocated in the model.** -/
theorem otherStep_once (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) {n : Nat}
    (h : OtherSteps T n (runLab cx σ0 T sc lanes m0 pin a w) c s s') (ho : OnceDone (frameAt m0 1344) s.1) :
    OnceDone (frameAt m0 1344) s'.1 := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  rcases h with rfl | ⟨c', l, -, -, hl, rfl⟩
  · exact ho
  clear hps
  induction l generalizing s with
  | nil => exact ho
  | cons g l ih =>
    refine ih ?_ fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg')
    obtain ⟨σp, dp, hps⟩ := hs.pins
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hl g List.mem_cons_self)
    rcases runLabel_drop (s := s) hx with e | ⟨f, hf, e⟩
    · have e1 := congrArg Prod.fst e
      exact Eq.mpr (congrArg (OnceDone (frameAt m0 1344)) e1) ho
    · have e1 := congrArg Prod.fst e
      exact Eq.mpr (congrArg (OnceDone (frameAt m0 1344)) e1)
        (pSteps_once (layout_of_pin hs.pre hs.stack hps) hf (s := dropRun s) ho)

/-- **The run invariant of the published model** on the window `w`. -/
abbrev RunInv (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (w : Nat) (x : DataMem × (Claim → MLoc)) : Prop :=
  MQP cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) x

/-- What the model says of the call's block: it is ready, not done, and fits. -/
abbrev RunReady (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (msg : List K)
    (pin : JPins) (a : BitVec 64) (w i : Nat) (d : DataMem) : Prop :=
  (readJobP cx σ0 T sc lanes m0 msg pin a).Pre (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) d ∧
    ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done d (callRow cx m0 msg pin w i) ∧
    (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b (callRow cx m0 msg pin w i)
      (callRows cx m0 msg pin w i).length d

/-- **One step of a concurrent claim keeps the block ready** (`mqP_other`), and the run invariant. -/
theorem runReady_step (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) {c' : Claim}
    (hcl : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c') (hcc : Concurrent c c') (hlo : c.start ≤ i)
    (hhi : i < c.stop) (hi : i < 2 ^ (cx.sh.h - cx.sh.b - pin.b)) {g : DataMem × RLoc → DataMem × RLoc}
    (hg : g ∈ runLab cx σ0 T sc lanes m0 pin a w c') (hQ : RunInv cx σ0 T sc lanes m0 pin w (dropRun s))
    (hP : RunReady cx σ0 T sc lanes m0 msg pin a w i s.1) :
    RunInv cx σ0 T sc lanes m0 pin w (dropRun (liftStep c' g s)) ∧
      RunReady cx σ0 T sc lanes m0 msg pin a w i (liftStep c' g s).1 := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hL := layout_of_pin hs.pre hs.stack hps
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  rcases runLabel_drop (s := s) hx with e | ⟨f, hf, e⟩
  · have e1 : (liftStep c' (RunStep.fn (frameAt m0 1344) x) s).1 = s.1 := (congrArg Prod.fst e :)
    rw [e, e1]
    exact ⟨hQ, hP⟩
  · have e1 : (liftStep c' (RunStep.fn (frameAt m0 1344) x) s).1 = (liftStep c' f (dropRun s)).1 :=
      (congrArg Prod.fst e :)
    have hQ' := mqP_step hL (free_of_inv hQ.1) hs.place (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hf hcl.2.1 hQ
    have hap := hcc.2
    obtain ⟨h1, h2, h3⟩ := mqP_other hL (free_of_inv hQ.1) hs.place (by rw [hs.ctx.hh]) (Nat.two_pow_pos _)
      (Nat.dvd_mul_right _ _) hf hQ hQ' (i := i) hi (by omega) (callRow_task hs.pre hps hs.ctx w i) hP.1
    rw [e, e1]
    exact ⟨hQ', h1, h2, h3 _ hP.2.2⟩

/-- **The model's part of a boundary after another claim's steps.** -/
theorem RunJob.model_other (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hstep : OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (runLab cx σ0 T sc lanes m0 pin a w) c s s') :
    mBl (winTask cx pin w) c i (s'.2 c).1 ∧ RunReady cx σ0 T sc lanes m0 msg pin a w i s'.1 := by
  have hloc := otherSteps_loc hstep
  rw [hloc]
  refine ⟨hJ.bl, ?_⟩
  have hP : RunReady cx σ0 T sc lanes m0 msg pin a w i s.1 := ⟨hJ.pre, hJ.notDone, hJ.fits⟩
  obtain ⟨M1, ⟨hQ, -⟩, -⟩ := hJ.rep.model
  have hQ : RunInv cx σ0 T sc lanes m0 pin w (dropRun s) := hQ
  have hlo := hJ.lo
  have hhi := hJ.hi
  have hstop : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := hJ.claim.2.1
  rcases hstep with rfl | ⟨c', l, hcl, hcc, hl, rfl⟩
  · exact hP
  have key : ∀ (l : List (DataMem × RLoc → DataMem × RLoc)) (s₁ : DataMem × (Claim → RLoc)),
      (∀ g ∈ l, g ∈ runLab cx σ0 T sc lanes m0 pin a w c') → RunInv cx σ0 T sc lanes m0 pin w (dropRun s₁) →
        RunReady cx σ0 T sc lanes m0 msg pin a w i s₁.1 →
          RunReady cx σ0 T sc lanes m0 msg pin a w i (runSteps (l.map (liftStep c')) s₁).1 := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h ↦ h
    | cons g l ih =>
      intro s₁ hl hQ hP
      obtain ⟨h1, h2⟩ := runReady_step hs hcl hcc hlo hhi (Nat.lt_of_lt_of_le hhi hstop) (hl g List.mem_cons_self) hQ hP
      exact ih _ (fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg')) h1 h2
  exact key l s hl hQ hP

/-- **The job's part of a boundary holds after another claim's move.** -/
theorem RunJob.other (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s M' γ' s') :
    RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M' γ' s' := by
  obtain ⟨hbl, hpre, hnd, hfit⟩ := hJ.model_other hs h.step
  obtain ⟨hrt, -, -, -, -, -, -, -, hJo, -, -, hrown, -⟩ := id hJ.call
  have hown : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      readJ m0 lanes pin q → ¬ γ.rt.own q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact hrt.2.2.2.1 q hq
    · have hn := hrown _ hq
      unfold off at hn
      rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at hn
    · exact (hJo q hq).1
  have hstk : ∀ q, scratchRet m Ss q → (M'.get? q).isSome := fun q hq ↦ by
    rw [h.same q (.inl hq)]
    exact mapped_of_scratchRet (m := { m with dmem := M }) hrt.1 hq
  exact
    { claim := hJ.claim
      lo := hJ.lo
      hi := hJ.hi
      call := sinkCallAt_change (m := { m with dmem := M }) (M' := M') hJ.call hstk
        (fun q hq ↦ h.same q (.inr hq)) h.rep.1.1 h.live
        (fun q hq ho ↦ (h.own q ho).elim (hown q hq) fun hn ↦ hn hq) h.block
      fresh := h.fresh
      rep := h.rep
      bl := hbl
      pre := hpre
      notDone := hnd
      fits := hfit }

/-! ## The machine's part -/

/-- **`absorb`'s frame is as before in memory with the call's stack as before.** -/
theorem ClaimFrame.of_mem {ka first : Nat} {xs : List K} {rg : Reg64 → BitVec 64} {d d' : DataMem}
    (h : ClaimFrame rt Ss m0 pin cx ka first xs m rg d) (hS : Absorb.fsz ≤ Ss)
    (hs : ∀ q, scratchRet m Ss q → d'.get? q = d.get? q) : ClaimFrame rt Ss m0 pin cx ka first xs m rg d' := by
  obtain ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, h5, h6⟩ := h
  exact ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, h5,
    fun j hj hj' ↦ (hs _ (scratchRet_frame hS hj')).trans (h6 j hj hj')⟩

variable {on : Option OnceRun} {st : MachineState}

/-- **The field `stable` at boundary `0`.** -/
theorem RunAt0.stable (h0 : RunAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s') :
    RunAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc := otherSteps_loc h.step
  have hat : (⟨{ st.data with dmem := M' }, st.pc⟩ : MachineState) =
      ⟨{ m with dmem := M' }, (keepSink m0).entry⟩ := by
    have h1 : st.data = { m with dmem := st.data.dmem } := congrArg Kraken.MachineState.data h0.at_
    have h2 := congrArg Kraken.MachineState.pc h0.at_
    rw [h2]
    exact (congrArg (fun x : MachineData ↦ (⟨{ x with dmem := M' }, (keepSink m0).entry⟩ : MachineState)) h1 :)
  refine ⟨hat, h0.job.other hs h, ?_, h0.shut, (word_same fun _ hj ↦
    h.same _ (.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hj)))).trans h0.ret⟩
  unfold Opens
  rw [hloc]
  exact h0.idle

/-- **The field `stable` at boundary `1`.** -/
theorem RunAt1.stable {ka : Nat} (h1 : RunAt1 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s') :
    RunAt1 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc := otherSteps_loc h.step
  obtain ⟨v, hv, hv0, hL⟩ := h1.load
  refine ⟨h1.job.other hs h, ?_, h1.shut, v, hv, fun e ↦ otherStep_once hs h.step (hv0 e), hL.pc, hL.rax, hL.rsp, hL.df,
    hL.frame.of_mem hs.frame fun q hq ↦ h.same q (.inl hq)⟩
  unfold Opens
  rw [hloc]
  exact h1.idle

end

end

#guard_axioms RunJob.other
#guard_axioms RunAt0.stable
#guard_axioms RunAt1.stable

end ProverAsm.Commit.X64.Keep
