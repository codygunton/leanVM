module

public import ProverAsm.Commit.X64.Keep.RunTail
public import ProverAsm.Commit.X64.Keep.RunSegs
public import ProverAsm.Commit.X64.Keep.PubOpen
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A sink call from its claim on, over the pool's ghost state

From the claim's `xchgb` on the boundaries are those of the published model (`pubCall`, from boundary `2`). At each of
them the flags are allocated, so no claim has the initializer's call open. This module puts these boundaries over the
ghost state.

- `RunLate`: `pubCall` at the state without the flags of the open calls, `RunRep`, and what `SinkSees` says of the ghost
  state's own runtime state.
- `late_next`: a run that writes only the call's stack, the nodes' buffer and the atomic words `sinkL` keeps `RunRep`,
  `SinkSees` and `CallOff`, for a memory that represents the published model's state after the run's steps.
- `LateStable`, `RunLate.stable`: another claim's steps.
- `run_seg5`: the segment from boundary `5` to the claim's `xchgb`. `RunLate.seg`: the segments after it, from the runs
  of the published boundaries under `RunStepIn` (`LateRun`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host]

/-- What the runtime's state `σ` says of the call for block `i`, in the memory `M` (`SinkSees`). -/
abbrev CallSees (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K)
    (pin : JPins) (cx : Ctx) (a : BitVec 64) (w i : Nat) (σ : RtState) (m : MachineData) (M : DataMem) : Prop :=
  SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
    (callRows cx m0 msg pin w i) σ m M

/-- **A boundary from the claim's `xchgb` on**, `b` the number of the published boundary, `2 ≤ b`. -/
structure RunLate (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (b : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop where
  shut : on = none
  idle : ¬Opens s c
  once : OnceDone (frameAt m0 1344) s.1
  rep : RunRep rt cx σ0 T sc 4 m0 pin a w st.data.dmem γ s
  call : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ0 m b st (dropRun s)
  sees : CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m st.data.dmem

/-- **The steps of a call's published segment `b`**, in the model with the opener. -/
noncomputable abbrev lateTo (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (pin : JPins)
    (a : BitVec 64) (w : Nat) (c : Claim) (i b : Nat) (s : DataMem × (Claim → RLoc)) : DataMem × (Claim → RLoc) :=
  runSteps ((((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
    (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
      fun f ↦ RunStep.fn (frameAt m0 1344) (.run f)).map (liftStep c)) s

/-- **The runs of the published boundaries from `2` on, under the machine's steps** (`RunStepIn`), for the
sets `laterRd` and `laterWr`. -/
def LateRun (Stp : MachineState → Prop) (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) : Prop :=
  ∀ (c : Claim) (i : Nat) (m : MachineData) (b : Nat) (st : MachineState) (s : DataMem × (Claim → MLoc))
    (σ₀ : RtState), 2 ≤ b → b < 67 → callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s →
    CallSees rt Ss σ0 T sc m0 msg pin cx a w i σ₀ m st.data.dmem →
    Eventually (RunStepIn Host.exe rt.loose (laterRd Ss m0 msg pin cx w c i σ0 m b s)
        (laterWr Ss m0 msg pin cx w c i σ0 m b s))
      (fun st₁ ↦ Stp st₁ ∨ (b + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧
        AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) ·
            (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st

/-- **Another claim's steps keep the published boundaries from `2` on**, for the steps of a whole
segment of the other claim (`OtherSteps`). Between two steps of a segment the pool has no state, so the premises are on
the memory `M'` after all of them. -/
def LateStable (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) : Prop :=
  ∀ (c : Claim) (i : Nat) (m : MachineData) (b : Nat) (st : MachineState) (s s' : DataMem × (Claim → MLoc))
    (M' : DataMem), 2 ≤ b →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ0 m b st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRepAt cx σ0 T sc 4 m0 pin a w M' s' →
    KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, ProverAsm.Runtime.RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, ProverAsm.Runtime.RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ0 m b ⟨{ st.data with dmem := M' }, st.pc⟩ s'

end

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ γ' : Ghost} {s s' : DataMem × (Claim → RLoc)}

/-! ## The job's part of a boundary, in the published form -/

/-- What the ghost state's runtime state says of the call (`SinkSees`), from the job's part of a boundary. -/
theorem RunJob.sees (hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m M γ s) :
    CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m M := by
  obtain ⟨hrt, -, -, -, -, -, -, -, hJo, hHl, -⟩ := id hJ.call
  refine ⟨hJ.rep.1.1, hHl, hJ.fresh, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | ⟨b, hb, hin⟩
  · exact (hJ.stack_off hq).2
  · exact (hJ.rows_off hq).2.2
  · exact (hJo q hq).1
  · have h := hrt.2.2.1.1 b (hHl b hb) _ hin
    rwa [← ProverAsm.Runtime.eq_add_of_inRange hin] at h

/-- **Boundary `0` of the published model**, at the memory now, if the word is INCOMPLETE or COMPLETE. -/
theorem RunJob.sinkAt0 (hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m M γ s)
    (hC : RunClosed cx σ0 T sc 4 m0 pin a w M γ s) :
    SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i { m with dmem := M } ⟨{ m with dmem := M }, (keepSink m0).entry⟩
      (dropRun s) where
  pc := rfl
  data := rfl
  stack := fun _ _ ↦ rfl
  kept := fun _ _ hq ↦ hq
  claim := hJ.claim
  lo := hJ.lo
  hi := hJ.hi
  call := ⟨γ.rt, hJ.call, hJ.fresh⟩
  rep := hC.rep.1
  bl := hJ.bl
  pre := hJ.pre
  notDone := hJ.notDone
  fits := hJ.fits

/-- The model has the flags allocated: no claim has the call open. -/
theorem RunRep.closed_of_once (h : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (ho : OnceDone (frameAt m0 1344) s.1) :
    RunClosed cx σ0 T sc 4 m0 pin a w M γ s ∧ WordAt M (lockWord m0) 4 0 := by
  rcases h.2 with hC | ⟨_, _, hO⟩
  · refine ⟨hC, hC.word.resolve_left fun hw ↦ ?_⟩
    have h0 : OnceDone (frameAt m0 1344) M := (samePRep_once (J := readJ m0 4 pin) readJ_header hC.rep.1).mpr ho
    exact absurd (hw.2.symm.trans h0) (by decide)
  · exact absurd ho hO.not_done

/-! ## A run from the claim on -/

omit [Host] in
/-- The atomic words depend on memory by the header alone. -/
theorem sinkL_congr {C : List (BitVec 64 × Nat)} (h : ∀ q, Hdr (frameAt m0 1344) q → M'.get? q = M.get? q) :
    sinkL m0 C M' = sinkL m0 C M := by
  unfold sinkL
  rw [merkleHeap_hdr M M' h]

/-- **The bytes that a run may change**: the call's stack, the nodes' buffer, and the atomic words. -/
def LateWr (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (M : DataMem) (q : BitVec 64) : Prop :=
  arriveWr Ss m0 pin m q ∨ InWords (sinkL m0 (ctrWords m0 pin) M) q

/-- These bytes are of the call's stack or of the job, and none is of the header. -/
theorem lateWr_job (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) {len : Nat}
    {x : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc 4 m0 pin w M x) (hoff : CallOff Ss m0 pin len m M)
    {q : BitVec 64} (hq : LateWr Ss m0 pin m M q) :
    (scratchRet m Ss q ∨ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) M q) ∧ ¬Hdr (frameAt m0 1344) q := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  rcases hq with (hq | hq) | hq
  · exact ⟨.inl hq, fun hh ↦ hdr_not_stack hoff.job hh hq⟩
  · exact ⟨.inr (.inl (buffer_job hq)), nodes_not_hdr hs.pre hs.stack hps hq⟩
  · obtain ⟨x, hx, hin⟩ := id hq
    refine ⟨.inr ?_, sinkL_not_hdr hs.pre hs.stack hps (fun _ hq ↦ ctrWords_in hq) hrep (fun _ _ ↦ rfl) hx hin⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      refine .inr ⟨b, readHeap_sub _ _ hb, ?_⟩
      rw [eq_of_sub_lt_one hin]
      exact ProverAsm.Runtime.inRange_add (List.mem_range.mp ht)
    · exact .inl (merkleJ_builder (ctrWords_in ⟨x, hx, hin⟩))

/-- **A run from the claim on keeps the facts of a boundary**: it changed only `LateWr` and unmapped nothing, and memory
represents the published model's state after the steps `l`. -/
theorem late_next (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hrep : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (ho : OnceDone (frameAt m0 1344) s.1)
    (hsees : CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m M)
    (hoff : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m M) (hso : SameOutside M M' (LateWr Ss m0 pin m M))
    (hk : Kept M M') {l : List (DataMem × MLoc → DataMem × MLoc)}
    (hl : ∀ f ∈ l, f ∈ pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c)
    (hrep' : readPRep cx σ0 T sc 4 m0 pin w M' (runSteps (l.map (liftStep c)) (dropRun s))) :
    let s' := runSteps ((l.map fun f ↦ RunStep.fn (frameAt m0 1344) (.run f)).map (liftStep c)) s
    (∀ c', Opens s' c' ↔ Opens s c') ∧ OnceDone (frameAt m0 1344) s'.1 ∧
      RunRep rt cx σ0 T sc 4 m0 pin a w M' γ s' ∧ CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m M' ∧
      CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m M' ∧
      FlagsPlace (frameAt m0 1344) a M' (dropRun s') ∧ dropRun s' = runSteps (l.map (liftStep c)) (dropRun s) := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hL := layout_of_pin hs.pre hs.stack hps
  obtain ⟨hC, hw⟩ := hrep.closed_of_once ho
  obtain ⟨hdrop, hopen⟩ := runRun_drop (p := frameAt m0 1344) (c := c) l s
  intro s'
  have hdrop : dropRun s' = runSteps (l.map (liftStep c)) (dropRun s) := hdrop
  have hW := fun q (hq : LateWr Ss m0 pin m M q) ↦ lateWr_job hs hC.rep.1 hoff hq
  have hhdr : ∀ q, Hdr (frameAt m0 1344) q → M'.get? q = M.get? q := fun q hq ↦ hso q fun h ↦ (hW q h).2 hq
  have hheap := merkleHeap_hdr M M' hhdr
  have hheap4 : readHeap 4 m0 pin M' = readHeap 4 m0 pin M :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail) hheap
  have hown : ∀ q, LateWr Ss m0 pin m M q → ¬γ.rt.own q := fun q hq ↦
    hsees.2.2.2 q ((hW q hq).1.imp_right .inr)
  have hgot : ∀ l ∈ runtimeSyms, ∀ j < 8, ¬LateWr Ss m0 pin m M (gotAddr l + BitVec.ofNat 64 j) :=
    fun l hl j hj hq ↦ by
      rcases (hW _ hq).1 with h | h | ⟨b, hb, h⟩
      · exact hoff.got _ h l hl j hj rfl
      · refine hoff.jobGot _ h l hl j hj ?_
        unfold InRange
        rw [BitVec.sub_self]
        decide
      · exact hoff.heapGot b hb l hl j hj h
  have hG : GhostOk rt T γ M' := ghostOk_frame hrep.1 hk hso hown hgot
  have hw' : WordAt M' (lockWord m0) 4 0 :=
    ProverAsm.Runtime.WordAt.of_agree hw fun j hj ↦
      hhdr _ (hdr_of_sub (o := mbOnce) (n := 4) (by decide) (ProverAsm.Runtime.inRange_add hj))
  have hpl : FlagsPlace (frameAt m0 1344) a M' (dropRun s') := by
    rw [hdrop]
    exact FlagsPlace.run hL hs.place.2 (fun r hr ↦ by rw [hheap]; exact hr) l hl hC.rep.2
  have hrep1 : readPRep cx σ0 T sc 4 m0 pin w M' (dropRun s') := by rw [hdrop]; exact hrep'
  refine ⟨hopen, (samePRep_once (J := readJ m0 4 pin) readJ_header hrep1).mp hw'.2,
    ⟨hG, .inl ⟨fun c' h ↦ hC.idle c' ((hopen c').mp h), .inr hw', ⟨hrep1, hpl⟩, fun b hb ↦
      hC.held b (by rw [← hheap]; exact hb)⟩⟩, ⟨hG.1, ?_, ?_, ?_⟩, hoff.congr hheap4, hpl, hdrop⟩
  · rw [hheap4]
    exact hsees.2.1
  · rintro q (hq | hq | ⟨_, hj, -⟩)
    · exact hsees.2.2.1 q (.inl hq)
    · refine hsees.2.2.1 q (.inr (.inl ?_))
      cases he : M.get? q with
      | none => rfl
      | some _ => exact absurd (hk q (by rw [he]; rfl)) (not_isSome hq)
    · exact absurd hj (Nat.not_lt_zero _)
  · intro q hq
    refine hsees.2.2.2 q (hq.imp_right (Or.imp_right (Or.imp_right ?_)))
    rintro ⟨b, hb, hin⟩
    exact ⟨b, by rw [← hheap4]; exact hb, hin⟩

/-! ## The segments -/

variable {ka ki kq b : Nat} {on : Option OnceRun} {st : MachineState}

/-- **A boundary after the claim, from its published form** and the facts of `late_next`. -/
theorem runLate_mk (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hrep : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (ho : OnceDone (frameAt m0 1344) s.1) (hidle : ¬Opens s c)
    (hsees : CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m M)
    (hoff : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m M)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q) (hlo : c.start ≤ i) (hhi : i < c.stop)
    (hso : SameOutside M st.data.dmem (LateWr Ss m0 pin m M)) (hk : Kept M st.data.dmem)
    (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) st
      (segTo cx σ0 T sc 4 m0 pin a w c i b (dropRun s))) :
    RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) γ none st
      (lateTo cx σ0 T sc m0 pin a w c i b s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := late_next hs hrep ho hsees hoff hso hk
    (fun f hf ↦ pSegs_sub hlo hhi hf) (callAt_rep hA)
  exact ⟨rfl, fun h ↦ hidle ((h1 c).mp h), h2, h3, ⟨⟨by rw [h7]; exact hA, h5⟩, hhole, h6⟩, h4⟩

/-- **What a segment from the claim on gives**: a stop, the atomic instruction that ends it, or a cut. -/
theorem late_run (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hrep : RunRep rt cx σ0 T sc 4 m0 pin a w st.data.dmem γ s) (ho : OnceDone (frameAt m0 1344) s.1)
    (hidle : ¬Opens s c) (hsees : CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m st.data.dmem)
    (hoff : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q) (hlo : c.start ≤ i) (hhi : i < c.stop) {rt' : Runtime}
    {Rd Wr : BitVec 64 → Prop} (hWr : ∀ q, Wr q → arriveWr Ss m0 pin m q) {n : Prop}
    (hrun : Eventually (RunStepIn Host.exe rt' Rd Wr) (fun st₁ ↦ Stp st₁ ∨
      (n ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        _root_.step1 Host.exe st₁ (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) ·
          (segTo cx σ0 T sc 4 m0 pin a w c i b (dropRun s)))) ∨
      callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) st₁
        (segTo cx σ0 T sc 4 m0 pin a w c i b (dropRun s))) st) (wk : Nat) :
    Eventually (RunStepIn Host.exe rt' Rd Wr) (fun st₁ ↦ Stp st₁ ∨
      (n ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        _root_.step1 Host.exe st₁ (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) γ none ·
          (lateTo cx σ0 T sc m0 pin a w c i b s))) ∨
      (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) γ none st₁
          (lateTo cx σ0 T sc m0 pin a w c i b s) ∧ ClaimMove wk γ γ st.data.dmem st₁.data.dmem Wr)) st := by
  obtain ⟨hC, -⟩ := hrep.closed_of_once ho
  refine (run_kept hrun).monoR fun st₁ ⟨hst, hso, hk⟩ ↦ ?_
  have hso' : SameOutside st.data.dmem st₁.data.dmem (LateWr Ss m0 pin m st.data.dmem) :=
    fun q hq ↦ hso q fun h ↦ hq (.inl (hWr q h))
  rcases hst with hst | ⟨hn, hat, hstep⟩ | hst
  · exact .inl hst
  · obtain ⟨x, hx, h4⟩ := atomicAt_word hat hstep
    refine .inr (.inl ⟨hn, hat, step1_mono (step1_and h4 (step1_kept hstep)) fun st₂ ⟨⟨h5, h6⟩, h7⟩ ↦ ?_⟩)
    refine runLate_mk hs hrep ho hidle hsees hoff hhole hlo hhi (fun q hq ↦ ?_) (fun q hq ↦ h7 q (hk q hq)) h5
    refine (h6 q fun h ↦ hq (.inr ⟨x, ?_, h⟩)).trans (hso' q hq)
    rwa [sinkL_congr fun q hh ↦ hso' q fun h ↦ (lateWr_job hs hC.rep.1 hoff h).2 hh] at hx
  · exact .inr (.inr ⟨runLate_mk hs hrep ho hidle hsees hoff hhole hlo hhi hso' hk hst,
      claimMove_same hso (fun q hq hi ↦ (hWr q hq).elim (fun h ↦ absurd hi (hhole q h)) fun h ↦
        prep_mapped hs hC.rep.1 (buffer_job h)) (Kept.toRel hk)⟩)

/-- **The segment from a boundary after the claim** (`2 ≤ b < 67`). -/
theorem RunLate.seg (h : RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hR : LateRun Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w) (hb : 2 ≤ b) (hb' : b < 67) (wk : Nat) :
    Eventually (RunStepIn Host.exe rt.loose (laterRd Ss m0 msg pin cx w c i σ0 m b (dropRun s))
        (laterWr Ss m0 msg pin cx w c i σ0 m b (dropRun s))) (fun st₁ ↦ Stp st₁ ∨
      (b + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧
        AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        _root_.step1 Host.exe st₁ (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) γ none ·
          (lateTo cx σ0 T sc m0 pin a w c i b s))) ∨
      (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) γ none st₁
          (lateTo cx σ0 T sc m0 pin a w c i b s) ∧
        ClaimMove wk γ γ st.data.dmem st₁.data.dmem (laterWr Ss m0 msg pin cx w c i σ0 m b (dropRun s)))) st := by
  have hlh : c.start ≤ i ∧ i < c.stop := (callAt_later hb h.call.base.1).elim (fun h ↦ h.2) fun h ↦ ⟨h.lo, h.hi⟩
  exact late_run hs h.rep h.once h.idle h.sees h.call.base.2 h.call.off hlh.1 hlh.2
    (fun q hq ↦ laterWr_sub c i σ0 m b (dropRun s) q hb hq)
    (hR c i m b st (dropRun s) γ.rt hb hb' h.call.base.1 h.sees) wk

/-- **The segment from boundary `5` to the claim's `xchgb`**, which ends it. The model's step is the claim's. -/
theorem run_seg5 (hP : RunPast rt Ss σ0 T sc 4 m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hSs : Absorb.fsz + 8 ≤ Ss) {rt' : Runtime} (wk : Nat) :
    Eventually (RunStepIn Host.exe rt' (claimRd Ss m0 m) (scratchRet m Ss)) (fun st₁ ↦ Stp st₁ ∨
      (True ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        _root_.step1 Host.exe st₁ (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (1 + 1) γ none ·
          (lateTo cx σ0 T sc m0 pin a w c i 1 s))) ∨
      (RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (1 + 1) γ none st₁
          (lateTo cx σ0 T sc m0 pin a w c i 1 s) ∧
        ClaimMove wk γ γ st.data.dmem st₁.data.dmem (scratchRet m Ss))) st := by
  have hJ := hP.job
  obtain ⟨hC, -⟩ := hJ.rep.closed_of_once hP.once
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have h0 := hJ.sinkAt0 hC
  obtain ⟨d0, x, hR, hst, -, hA, hrun⟩ := runPast_claim (Stp := Stp) hP hs hpa hpi hSs
  -- the model's step
  have hstep : segTo cx σ0 T sc 4 m0 pin a w c i 1 (dropRun s) =
      claimStep cx σ0 T sc 4 m0 pin a c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (dropRun s) :=
    (pSegs_one_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i (dropRun s)).trans
        (congrArg (fun t ↦ claimStep cx σ0 T sc 4 m0 pin a c t (dropRun s)) (callRow_task hs.pre hps hs.ctx w i)).symm
  refine late_run (b := 1) hs hJ.rep hP.once hP.idle hJ.sees (CallOff.of_call hJ.call) hhole hJ.lo hJ.hi
    (fun q hq ↦ .inl hq) ?_ wk
  rw [hstep]
  have hrun' : Eventually (RunStepIn Host.exe rt' (claimRd Ss m0 m) (scratchRet m Ss)) _ _ :=
    (eventually_accFrame hrun).of_imp fun _ _ h' ↦ Or.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono
      (fun q hq ↦ (h0.sets hs.pre hs.stack hs.image hps hs.place q).1.mp hq) (fun _ hq ↦ hq) h'))
  refine hrun'.monoR fun sx ⟨hx, hk⟩ ↦ hx.imp_right fun ⟨hx, hrep, _⟩ ↦ .inl ⟨trivial, ?_,
    claim_sinkAt2 hpa hs.pre hs.stack hs.image hps hs.ctx hs.place hs.frame h0 hkept hP.past.frame.ret hJ.sees hR hst
      hA hx hrep hk⟩
  obtain ⟨k, op, sz, h2, h3, h4, b, hb, h5⟩ := hrep.2.2.2.1
  rw [List.mem_singleton] at hb
  subst hb
  exact ⟨k, op, sz, h2, h3, h4, _, sinkL_flag _ hrep.2.1 _ hrep.2.2.1, h5⟩

/-! ## Another claim's steps -/

/-- **The field `stable` for the boundaries after the claim**, from the published boundaries' (`LateStable`). -/
theorem RunLate.stable
    (h : RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hF : LateStable rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w) (hb : 2 ≤ b)
    (hstep : OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (runLab cx σ0 T sc 4 m0 pin a w) c s s')
    (hrep : RunRep rt cx σ0 T sc 4 m0 pin a w M' γ' s')
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hsame : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q)
    (hlive : ∀ b ∈ readHeap 4 m0 pin M', b ∈ γ'.rt.live)
    (hown : ∀ q, γ'.rt.own q → γ.rt.own q ∨ ¬(scratchRet m Ss q ∨
      InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q))
    (hfresh : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) γ'.rt M')
    (hblock : ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨ ∀ q, InRange b.1 b.2 q →
      ¬(scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b γ' on ⟨{ st.data with dmem := M' }, st.pc⟩
      s' := by
  have ho := otherStep_once hs hstep h.once
  obtain ⟨hC, -⟩ := hrep.closed_of_once ho
  -- the runtime owns none of the call's bytes
  have hno : ∀ q, γ'.rt.own q → ¬(scratchRet m Ss q ∨
      InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q) := fun q hq ↦
    (hown q hq).elim (fun h1 h2 ↦ h.sees.2.2.2 q h2 h1) id
  refine ⟨h.shut, hC.idle c, ho, hrep, ?_, ⟨hrep.1.1, hlive, hfresh, fun q hq hqo ↦ ?_⟩⟩
  · exact hF c i m b st (dropRun s) (dropRun s') M' hb h.call (otherStep_drop hstep) hC.rep hkept hsame
      fun σ₀ _ _ ↦ ⟨γ'.rt, hrep.1.1, hlive, fun q hq ↦ .inr (hno q hq), hfresh, hblock⟩
  · rcases hq with hq | hq | hq | ⟨b, hb, hin⟩
    · exact hno q hqo (.inl hq)
    · exact hno q hqo (.inr (.inl hq))
    · exact hno q hqo (.inr (.inr (.inl hq)))
    · rw [ProverAsm.Runtime.eq_add_of_inRange hin] at hqo
      exact hrep.1.1.2.1.1 b (hlive b hb) _ hin hqo

end

end

#guard_axioms late_next
#guard_axioms late_run
#guard_axioms RunLate.seg
#guard_axioms run_seg5
#guard_axioms RunLate.stable

end ProverAsm.Commit.X64.Keep
