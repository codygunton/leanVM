module

public import ProverAsm.Commit.X64.Keep.RunKnown
public import ProverAsm.Commit.X64.Keep.RunReady
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The Merkle sink's code meets the contract with the initializer's call split

`sinkCodeStepsOnce_read` is `SinkCodeStepsOnce` for the published job `readJobP` on a window, with the boundaries
`RunCallK`, the sets `runRd` and `runWr`, and the segments `runSegs`. It has no premise on the `OnceLock`: the exclusion
of two calls that could both allocate is a theorem here (`runCall_excl`).

- `runCallK_seg`: the segments with the live blocks counted (`RunKnown.lean`). The contract's boundaries are `RunCallK`.
- `RunCode`: where the code is, and the stack that each callee has.
- `runSeg_zero` to `runSeg_five`, `runCall_seg`: the segments, one lemma for each boundary up to the claim.
- `seg_named`: the field `seg` from them. An atomic end names its word. `RunCall.stable`: the field `stable`.

Two premises stay. `LateRun` is the runs from the claim on under the machine's steps. `LateStable` says that these
boundaries hold after a whole segment of another claim.
`word_of_ready`: the `Once` word is INCOMPLETE or COMPLETE at a memory that is ready for the window.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (SinkCodeStepsOnceTo SinkMove HeldBlock OtherSinkSeg)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The sink's code and its stack**: the closure at `kc`, `absorb` at `ka`, `initialize` at `ki`, the initializer's
closure at `kk`. `Sc` bytes are for the initializer's closure. -/
structure RunCode [Host] (rt : Runtime) (Ss Sc kc ka ki kk : Nat) : Prop where
  pc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc
  pa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka
  pi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki
  pk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kk
  budget : rt.budget ≤ Sc
  stack : OnceInit.initStack Sc + Absorb.fsz ≤ Ss

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {kc ka ki kk kq w : Nat}
  {c : Claim} {i : Nat} {m : MachineData} {b : Nat} {γ γ' : Ghost} {on on' : Option OnceRun}
  {st st' : MachineState} {s s' : DataMem × (Claim → RLoc)}

omit [Host] in
/-- The box's 20 bytes are its first 16 and the word. -/
theorem box_split {q : BitVec 64} (hq : InRange (lockAt m0) 20 q) :
    InRange (lockAt m0) 16 q ∨ InRange (lockWord m0) 4 q := by
  have h : (q - lockAt m0).toNat < 20 := hq
  by_cases h1 : (q - lockAt m0).toNat < 16
  · exact .inl h1
  · refine .inr ?_
    have e : q = lockWord m0 + BitVec.ofNat 64 ((q - lockAt m0).toNat - 16) := by
      refine (ProverAsm.Runtime.eq_add_of_inRange hq).trans ?_
      rw [← lockAt_word m0]
      refine Eq.trans ?_ (add_ofNat_add (lockAt m0) 16 ((q - lockAt m0).toNat - 16)).symm
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt h1)]
    rw [e]
    exact ProverAsm.Runtime.inRange_add (by omega)

/-- **A segment that ends up to the claim is at the next boundary**: the bytes off `Fresh` that were data memory at the
entry still are. `W0` is what the segment wrote besides the runtime's bytes: the call's stack and the job's bytes. -/
theorem runCall_next (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) {b : Nat} (hb : b ≤ 5) {M : DataMem}
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem M)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q) (hfresh : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) γ.rt M)
    (h : runLow rt Ss Sc σ0 T sc m0 msg pin cx a ka ki kk w c i m b γ' on' st' s') {wk : Nat} {W0 : BitVec 64 → Prop}
    (hmv : ClaimMove wk γ γ' M st'.data.dmem W0) (hW : ∀ q, W0 q → scratchRet m Ss q ∨ readJ m0 4 pin q) :
    RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ' on' st' s' := by
  have hJ := (runLow_job hb h).1
  refine .inl ⟨hb, h, fun q h1 h2 ↦ ?_, hhole⟩
  have h3 := hkept q h1 h2
  by_cases hq : W0 q
  · exact (hW q hq).elim (hJ.nums.2.2 q) (hJ.mapped hs)
  · rw [hmv.2.1 q fun h ↦ h.elim hq fun h ↦ h.elim (fun h ↦ h1 (hfresh q (.inl h))) fun h ↦ not_isSome h h3]
    exact h3

omit [Host] in
/-- The segment's move in the contract's form. -/
theorem sinkMove_of {wk : Nat} {M M' : DataMem} {W0 Wr : BitVec 64 → Prop} (h : ClaimMove wk γ γ' M M' W0)
    (hW : ∀ q, W0 q → Wr q ∨ InRange (lockWord m0) 4 q) (ht : γ'.tok = γ.tok := by rfl)
    (hz : ∀ q, γ'.gone q → γ.gone q := by exact fun _ h ↦ h) : SinkMove wk (· = lockWord m0) Wr γ γ' M M' :=
  ⟨h.1, ht, hz, h.2.2, fun q hq ↦ h.2.1 q fun h ↦ hq (h.elim
    (fun h ↦ (hW q h).elim .inl fun h ↦ .inr (.inr (.inr ⟨_, rfl, h⟩))) fun h ↦ .inr (h.imp_right .inl))⟩

/-- What a segment's end is, in the contract, with what it says of the live blocks. `ax` is RAX at its start. -/
abbrev RunEnd (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kk kq w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (b : Nat) (γ : Ghost) (M : DataMem) (ax : BitVec 64) (s s' : DataMem × (Claim → RLoc))
    (fr : BitVec 64 → Prop) (on' : Option OnceRun) (st' : MachineState) : Prop :=
  (∀ q, ¬fr q) ∧ ∃ γ', RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s' ∧
    SinkMove c.worker (· = lockWord m0) (runWr Ss σ0 m0 msg pin cx w c i m b s) γ γ' M st'.data.dmem ∧
    RunNew T m0 pin cx c b γ γ' s ax (reg st'.data .rax) st'.data.dmem

/-- **What a segment from boundary `b` to `b + 1` does**: the run within the call's sets, and its end. An atomic end is
as in the published contract. -/
abbrev RunSegAt (Stp : MachineState → Prop) (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kk kq w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (b : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s s' : DataMem × (Claim → RLoc)) (tb : BitVec 64) (oR oW held Sh : BitVec 64 → Prop) : Prop :=
  Eventually (RunStepIn Host.exe rt.loose (runRd Ss σ0 m0 msg pin cx w c i m b s) (runWr Ss σ0 m0 msg pin cx w c i m b s))
    (fun st₁ ↦ Stp st₁ ∨ (5 ≤ b ∧ b + 1 < 71 ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
      _root_.step1 Host.exe st₁ (RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ on · s')) ∨
      SegEnd Host.exe (rt.at γ.rt) tb on (runRd Ss σ0 m0 msg pin cx w c i m b s)
        (runWr Ss σ0 m0 msg pin cx w c i m b s) oR oW held Sh Stp st₁
        (RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ st.data.dmem (reg st.data .rax) s s')) st

section
variable {tb : BitVec 64} {held Sh oR oW : BitVec 64 → Prop}

/-- The segment from boundary `0`: the call's first load of the word. -/
theorem runSeg_zero (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (h0 : RunAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 0 γ on st s s tb oR oW held Sh := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s := h0.job
  have hd : st.data = { m with dmem := st.data.dmem } := congrArg Kraken.MachineState.data h0.at_
  have e1 : reg ({ m with dmem := st.data.dmem } : MachineData) .rdi = frameAt m0 296 := hJ.call.2.1
  have e2 : NativeRustcX64.word st.data.dmem (reg ({ m with dmem := st.data.dmem } : MachineData) .rdi) =
      frameAt m0 1344 := (hJ.lead hs.pre hs.stack hs.image hps hs.ctx hs.place).1
  refine (run_seg0 (Stp := Stp) (rt' := rt.loose) (rt₁ := rt.at γ.rt) (tb := tb) (oR := oR) (oW := oW) (held := held) (Sh := Sh)
    (Rd := runRd Ss σ0 m0 msg pin cx w c i m 0 s)
    (G := RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 0 γ st.data.dmem (reg st.data .rax) s s)
    h0 hs.pre hs.stack hs.image hps hs.ctx hs.place hK.pc hK.pa hs.frame (fun q hq ↦ ?_) hsh
    fun st' h1 hmv ↦ ⟨fun _ h ↦ h, γ, runCall_next hs (b := 1) (by decide) hkept hhole hJ.fresh h1 hmv
      (fun _ hq ↦ .inl hq), sinkMove_of hmv fun _ hq ↦ .inl hq, .same h0.idle⟩).monoR fun _ h ↦ h.imp_right .inr
  have hq : prefixRdO Ss { m with dmem := st.data.dmem } q := by rw [← hd]; exact hq
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · rw [e1] at hq
    exact .inr (.inl hq)
  · have hq : InRange (NativeRustcX64.word st.data.dmem
        (reg ({ m with dmem := st.data.dmem } : MachineData) .rdi)) 328 q ∧
        ¬InRange (off (NativeRustcX64.word st.data.dmem
          (reg ({ m with dmem := st.data.dmem } : MachineData) .rdi)) 288) 24 q := hq
    rw [e2] at hq
    exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- From boundary `1`: up to the entry of the initializer. -/
theorem runSeg_one (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (hlow : RunAt1 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 1 γ on st s s tb oR oW held Sh := by
  have hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s := hlow.job
  exact (run_seg1 (Stp := Stp) (rt' := rt.loose) (rt₁ := rt.at γ.rt) (tb := tb) (oR := oR) (oW := oW) (held := held) (Sh := Sh)
    (Rd := runRd Ss σ0 m0 msg pin cx w c i m 1 s)
    (G := RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 1 γ st.data.dmem (reg st.data .rax) s s)
    hlow hs hK.pa hK.pi (fun _ hq ↦ hq) hsh
    fun st' h2 hmv ↦ ⟨fun _ h ↦ h, γ, runCall_next hs (b := 2) (by decide) hkept hhole hJ.fresh h2 hmv
      (fun _ hq ↦ .inl hq), sinkMove_of hmv fun _ hq ↦ .inl hq, .same hlow.idle⟩).monoR fun _ h ↦ h.imp_right .inr

/-- From boundary `2`: the begin, the return at once, or the wait. -/
theorem runSeg_two (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (hlow : RunAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka ki w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q)
    (hqr : ¬OnceDone (frameAt m0 1344) s.1 → ∀ q, InRange (lockWord m0) 4 q → ¬oR q)
    (hop : ∀ c', Opens s c' → c' = c ∨ ∃ i' m' b' o st', Concurrent c c' ∧
      RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ (some o) st' s ∧
      held (reg o.m .rdi)) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 2 γ on st s
      (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s) tb oR oW held Sh := by
  have hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s :=
    Or.elim hlow (·.job) (·.1)
  have hrep := hJ.rep
  refine (run_seg2 (Stp := Stp) (rt' := rt.loose) (tb := tb) (oR := oR) (oW := oW) (held := held) (Sh := Sh)
    (Rd := runRd Ss σ0 m0 msg pin cx w c i m 2 s)
    (G := RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 2 γ st.data.dmem (reg st.data .rax) s
      (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s))
    hlow hs hK.pi hK.stack (fun _ hq ↦ hq) hsh (fun hw ↦ hqr fun ho ↦ ?_) (fun c' _ ↦ ?_)
    fun on' st' h3 hmv ↦ ⟨fun _ h ↦ h, γ, runCall_next hs (b := 3) (by decide) hkept hhole hJ.fresh h3 hmv
      (fun _ hq ↦ hq.imp_right lockWord_job), sinkMove_of hmv fun _ hq ↦ hq,
      .same (Or.elim hlow (·.idle) (·.2.1))⟩).monoR fun _ h ↦ h.imp_right .inr
  · exact absurd (hw.2.symm.trans (hrep.closed_of_once ho).2.2) (by decide)
  · by_cases ho : Opens s c'
    · refine (hop c' ho).imp_right fun ⟨_, _, _, o, _, _, hA', hh⟩ ↦ .inr ⟨some o, hA'.link, fun o' e ↦ ?_⟩
      cases e
      exact hh
    · exact .inr (.inl ho)

/-- From boundary `3`: the opener's call of `calloc`. -/
theorem runSeg_three (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (h3 : RunAt3 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 3 γ on st s s tb oR oW held Sh := by
  have hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s :=
    Or.elim h3 (·.job) fun ⟨_, _, h, _⟩ ↦ h
  have hstay : ∀ {W : BitVec 64 → Prop}, ClaimMove c.worker γ γ st.data.dmem st.data.dmem W :=
    claimMove_refl
  rcases id h3 with hP | ⟨_, _, _, ho, _⟩
  · have h4 : RunAt4 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki kk w c i m γ on st s := .inl hP
    exact .done _ (.inr (.inr (.inl ⟨fun _ h ↦ h, γ, .inl ⟨by decide, h4, hkept, hhole⟩,
      sinkMove_of (W0 := fun _ ↦ False) hstay fun _ h ↦ h.elim, .same hP.idle⟩)))
  · exact (run_seg3 (Stp := Stp) (tb := tb) (oR := oR) (oW := oW) (held := held) (Sh := Sh)
    (Rd := runRd Ss σ0 m0 msg pin cx w c i m 3 s)
    (Wr := runWr Ss σ0 m0 msg pin cx w c i m 3 s)
    (G := RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 3 γ st.data.dmem (reg st.data .rax) s s)
      h3 hs hK.pk hK.stack hK.budget
      (fun _ hq ↦ hq.imp_right (Or.imp_left fun hq ↦ ⟨ho, hq⟩)) (fun _ hq ↦ hq.imp_right fun hq ↦ ⟨ho, hq⟩)
      fun γ' st' h4 hmv ht hz hnew ↦ ⟨fun _ h ↦ h, γ', runCall_next hs (b := 4) (by decide) hkept hhole hJ.fresh h4 hmv
        (fun _ hq ↦ .inl hq), sinkMove_of hmv (fun _ hq ↦ .inl (.inl hq)) ht hz,
        fun h ↦ absurd ho h, fun _ ↦ .inl ⟨rfl, hnew⟩⟩).monoR fun _ h ↦ h.imp_right .inr

/-- From boundary `4`: the publication, or the stop of `calloc`'s call. -/
theorem runSeg_four (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (h4 : RunAt4 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki kk w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q)
    (hqr : ¬OnceDone (frameAt m0 1344) s.1 → ∀ q, InRange (lockWord m0) 4 q → ¬oR q)
    (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 4 γ on st s
      (liftStep c (pubStep cx σ0 T sc 4 m0 pin a w i) s) tb oR oW held Sh := by
  have hJ : RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s :=
    Or.elim h4 (·.job) fun ⟨_, _, h, _⟩ ↦ h
  have hrep := hJ.rep
  have hstay : ∀ {W : BitVec 64 → Prop}, ClaimMove c.worker γ γ st.data.dmem st.data.dmem W :=
    claimMove_refl
  rcases id h4 with hP | ⟨o, hon, _, ho, _⟩
  · have e : liftStep c (pubStep cx σ0 T sc 4 m0 pin a w i) s = s :=
      (hrep.late (hrep.closed_of_once hP.once).2 c (winTask cx pin w + i)).2
    rw [e]
    exact .done _ (.inr (.inr (.inl ⟨fun _ h ↦ h, γ, .inl ⟨by decide, hP, hkept, hhole⟩,
      sinkMove_of (W0 := fun _ ↦ False) hstay fun _ h ↦ h.elim, .same hP.idle⟩)))
  · have hne : on ≠ none := by rw [hon]; exact Option.some_ne_none _
    refine (run_seg4 (Stp := Stp) (tb := tb) (oR := oR) (oW := oW) (held := held) (Sh := Sh)
    (Rd := runRd Ss σ0 m0 msg pin cx w c i m 4 s)
    (Wr := runWr Ss σ0 m0 msg pin cx w c i m 4 s)
    (G := RunEnd rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 4 γ st.data.dmem (reg st.data .rax) s
      (liftStep c (pubStep cx σ0 T sc 4 m0 pin a w i) s))
      h4 hs hK.pk hK.stack (fun _ hq ↦ hq.imp_right fun hq ↦ ⟨ho, hq⟩)
      (fun _ hq ↦ hq.imp_right fun hq ↦ ⟨ho, hq⟩) hsh hnull (fun _ ↦ hqr (hrep.cold ho).2)
      fun on' st' z hz h5 hmv hin ↦ ?_).monoR fun _ h ↦ h.imp_right .inr
    obtain rfl := (hz.resolve_left fun h ↦ hne h.2).1
    refine ⟨fun _ h ↦ h, γ, runCall_next hs (b := 5) (by decide) hkept hhole hJ.fresh h5 hmv
      (fun _ hq ↦ hq.imp_right (lockBox_job (by decide))), sinkMove_of hmv fun q hq ↦ ?_,
      fun h ↦ absurd ho h, fun _ ↦ .inr ⟨rfl, fun _ h ↦ h, readHeap_sub _ _ (hin hne)⟩⟩
    rcases hq with hq | hq
    · exact .inl (.inl hq)
    · exact (box_split hq).imp_left fun hq ↦ .inr ⟨ho, hq⟩

/-- From boundary `5`: up to the claim's `xchgb`. -/
theorem runSeg_five (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (hP : RunPast rt Ss σ0 T sc 4 m0 msg pin cx a ka ki w c i m γ on st s)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem)
    (hhole : ∀ q, scratchRet m Ss q → ¬InHole q)
    (hSs : Absorb.fsz + 8 ≤ Ss) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m 5 γ on st s
      (lateTo cx σ0 T sc m0 pin a w c i 1 s) tb oR oW held Sh := by
  obtain rfl := hP.shut
  refine (run_seg5 (Stp := Stp) (Sc := Sc) (Sx := Sx) (S0 := S0) (kq := kq) hP hs hkept hhole hK.pa hK.pi hSs
    c.worker).monoR fun st₁ hst ↦ hst.imp_right (Or.imp ?_ ?_)
  · exact fun ⟨_, h1, h2⟩ ↦ ⟨by decide, by decide, h1, step1_mono h2 fun _ h ↦ .inr ⟨0, rfl, h⟩⟩
  · exact fun ⟨h1, hmv⟩ ↦ .inl ⟨fun _ h ↦ h, γ, .inr ⟨0, rfl, h1⟩, sinkMove_of hmv fun _ hq ↦ .inl hq,
      .same hP.idle⟩

/-- **The segments**, an atomic end as in the published contract. -/
theorem runCall_seg (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hK : RunCode rt Ss Sc kc ka ki kk) (hR : LateRun Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w)
    (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st)
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) (hb : b < 71)
    (hop : ∀ c', Opens s c' → c' = c ∨ ∃ i' m' b' o st', Concurrent c c' ∧
      RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ (some o) st' s ∧
      held (reg o.m .rdi))
    (hSh : ∀ q, InRange (lockWord m0) 4 q → Sh q)
    (hoR : ∀ q, readJ m0 4 pin q → oR q → ∃ c' i' m' b' on' st', Concurrent c c' ∧
      RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ on' st' s ∧
      runRd Ss σ0 m0 msg pin cx w c' i' m' b' s q)
    (hoW : ∀ q, readJ m0 4 pin q → oW q → ∃ c' i' m' b' on' st', Concurrent c c' ∧
      RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ on' st' s ∧
      runWr Ss σ0 m0 msg pin cx w c' i' m' b' s q)
    (hs' : s' = runSteps (((runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
        (liftStep c)) s) :
    RunSegAt Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s s' tb oR oW held Sh := by
  -- the word is shared, no other claim writes it, and before the flags are allocated none reads it
  have hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q := fun q hq ↦
    ⟨hSh q hq, fun ho ↦ by
      obtain ⟨_, _, _, _, _, _, -, hA', hw⟩ := hoW q (lockWord_job hq) ho
      exact hA'.word_wr hs hq hw⟩
  have hqr : ¬OnceDone (frameAt m0 1344) s.1 → ∀ q, InRange (lockWord m0) 4 q → ¬oR q := fun hn q hq ho ↦ by
    obtain ⟨_, _, _, _, _, _, -, hA', hr⟩ := hoR q (lockWord_job hq) ho
    exact box_off_word (hA'.free hn (word_once hq) (.inl hr)).2 hq
  have hSs : Absorb.fsz + 8 ≤ Ss := by
    have h1 := hK.stack
    have h2 : OnceInit.initStack Sc = Sc + 192 := rfl
    omega
  rcases h with ⟨hb5, hlow, hkept, hhole⟩ | ⟨k, rfl, hL⟩
  · have e : ∀ {l : List (DataMem × RLoc → DataMem × RLoc)}, (runSegs cx (frameAt m0 1344) pin.np
        (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a)
        (winTask cx pin w) c i).getD b [] = l → s' = runSteps (l.map (liftStep c)) s := fun h ↦ by rw [hs', h]
    have hc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have hz : s' = s := e (runSegs_zero _ _ _ _ _ _ _ _ _ c i)
      rw [hz]
      exact runSeg_zero hs hK hlow hkept hhole hsh
    · have hz : s' = s := e (runSegs_one _ _ _ _ _ _ _ _ _ c i)
      rw [hz]
      exact runSeg_one hs hK hlow hkept hhole hsh
    · have hz : s' = liftStep c (RunStep.fn (frameAt m0 1344) .opens) s := e (runSegs_two _ _ _ _ _ _ _ _ _ c i)
      rw [hz]
      exact runSeg_two hs hK hlow hkept hhole hsh hqr hop
    · have hz : s' = s := e (runSegs_three _ _ _ _ _ _ _ _ _ c i)
      rw [hz]
      exact runSeg_three hs hK hlow hkept hhole
    · have hz : s' = liftStep c (pubStep cx σ0 T sc 4 m0 pin a w i) s := e (runSegs_four _ _ _ _ _ _ _ _ _ c i)
      rw [hz]
      exact runSeg_four hs hK hlow hkept hhole hsh hqr hnull
    · have hz : s' = lateTo cx σ0 T sc m0 pin a w c i 1 s := e (runSegs_late _ _ _ _ _ _ _ _ _ c i 0)
      rw [hz]
      exact runSeg_five hs hK hlow hkept hhole hSs
  · have hs' : s' = lateTo cx σ0 T sc m0 pin a w c i (k + 2) s :=
      hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s) (runSegs_late _ _ _ _ _ _ _ _ _ c i (k + 1)))
    subst hs'
    obtain rfl := hL.shut
    have hlen : segCount cx σ0 T sc 4 m0 pin a w c i = 67 :=
      pSegs_length_eq cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    refine (hL.seg hs hR (by omega) (by omega) c.worker).monoR fun st₁ hst ↦ hst.imp_right (Or.imp ?_ ?_)
    · refine fun ⟨h0, h1, h2⟩ ↦ ⟨by omega, ?_, h1, step1_mono h2 fun _ h ↦ .inr ⟨k + 1, by omega, h⟩⟩
      rw [hlen] at h0
      omega
    · exact fun ⟨h1, hmv⟩ ↦ .inl ⟨fun _ h ↦ h, γ, .inr ⟨k + 1, by omega, h1⟩, sinkMove_of hmv fun _ hq ↦ .inl hq,
        .same hL.idle⟩

end

/-- **An atomic end names its word in the memory at the segment's start**, and what the segment wrote. -/
theorem seg_named (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) {Rd : BitVec 64 → Prop}
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) {P Q : MachineState → Prop}
    (hr : Eventually (RunStepIn Host.exe rt.loose Rd (runWr Ss σ0 m0 msg pin cx w c i m b s))
      (fun st₁ ↦ Stp st₁ ∨ (5 ≤ b ∧ b + 1 < 71 ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
        _root_.step1 Host.exe st₁ P) ∨ Q st₁) st) :
    Eventually (RunStepIn Host.exe rt.loose Rd (runWr Ss σ0 m0 msg pin cx w c i m b s))
      (fun st₁ ↦ Stp st₁ ∨ (5 ≤ b ∧ b + 1 < 71 ∧ ∃ x ∈ sinkL m0 (ctrWords m0 pin) st.data.dmem,
        AtomicAt Host.exe [x] st₁ ∧
        _root_.step1 Host.exe st₁ fun st' ↦ P st' ∧ GhostStep c.worker γ γ st.data.dmem st'.data.dmem ∧
          SameOutside st.data.dmem st'.data.dmem fun q ↦
            runWr Ss σ0 m0 msg pin cx w c i m b s q ∨ InRange x.1 x.2 q) ∨ Q st₁) st := by
  refine (run_kept hr).monoR fun st₁ ⟨hst, hw, hk⟩ ↦ hst.imp_right (Or.imp_left fun ⟨hb, h1, ha, hp⟩ ↦ ⟨hb, h1, ?_⟩)
  rw [sinkL_run (M0 := st.data.dmem) fun q hH ↦ hw q (runWr_hdr hs hb h.off.job hH)] at ha
  obtain ⟨k, y, sz, hk', hsz, hpc, x, hx, hf⟩ := ha
  have hx1 : AtomicAt Host.exe [x] st₁ := ⟨k, y, sz, hk', hsz, hpc, x, List.mem_singleton_self _, hf⟩
  refine ⟨x, hx, hx1, step1_mono (step1_and (atomicAt_writes hx1 hp) (step1_kept hp)) ?_⟩
  intro st' ⟨⟨h2, h3⟩, h4⟩
  have hkept : Kept st.data.dmem st'.data.dmem := fun q hq ↦ h4 q (hk q hq)
  exact ⟨h2, ghostStep_same (Kept.toRel hkept), fun q hq ↦ (h3 q fun h ↦ hq (.inr h)).trans (hw q fun h ↦ hq (.inl h))⟩

/-- **The field `stable`.** -/
theorem RunCall.stable {M' : DataMem}
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hF : LateStable rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w)
    (hstep : OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (runLab cx σ0 T sc 4 m0 pin a w) c s s')
    (hrep : RunRep rt cx σ0 T sc 4 m0 pin a w M' γ' s') (hheld : ∀ b, FlagsHeld T γ b → FlagsHeld T γ' b)
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hsame : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      runPriv cx b on st q → M'.get? q = st.data.dmem.get? q)
    (hlive : ∀ b ∈ readHeap 4 m0 pin M', b ∈ γ'.rt.live)
    (hown : ∀ q, γ'.rt.own q → γ.rt.own q ∨ ¬(scratchRet m Ss q ∨
      InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
      JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q))
    (hfresh : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) γ'.rt M')
    (hblock : ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨ ∀ q, InRange b.1 b.2 q →
      ¬(scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ' on ⟨{ st.data with dmem := M' }, st.pc⟩
      s' := by
  have hsame2 : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q := fun q hq ↦ hsame q (hq.imp_right .inl)
  rcases h with ⟨hb, hlow, hk0, hhole⟩ | ⟨k, rfl, hL⟩
  · have hO : OtherMove rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s' :=
      ⟨hstep, hrep, hsame2, hlive, fun q hq ↦ (hown q hq).imp_right fun h h' ↦
        h (h'.imp_right (Or.imp_right .inl)), hfresh, hblock⟩
    refine .inl ⟨hb, ?_, fun q h1 h2 ↦ hkept q h1 (hk0 q h1 h2), hhole⟩
    have hc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact RunAt0.stable hlow hs hO
    · exact RunAt1.stable hlow hs hO
    · exact RunAt2.stable hlow hs hO
    · exact RunAt3.stable hlow hs hO
    · exact RunAt4.stable hlow hs hSc hO hheld fun hon hp j hj ↦
        hsame _ (.inr (.inr ⟨rfl, hon, hp, ProverAsm.Runtime.inRange_add hj⟩))
    · exact RunPast.stable hlow hs hO
  · exact .inr ⟨k, rfl, hL.stable hs hF (by omega) hstep hrep hkept hsame2 hlive hown hfresh hblock⟩

/-- **The `Once` word at the window's start** is `INCOMPLETE` before a block is begun, else `COMPLETE`. The published
model's representation gives it. -/
theorem word_of_ready (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) {d : DataMem}
    (hd : readPReady cx σ0 T sc 4 m0 msg pin a w d) :
    WordAt d (lockWord m0) 4 3 ∨ WordAt d (lockWord m0) 4 0 := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hL := layout_of_pin hs.pre hs.stack hps
  obtain ⟨hQ, -⟩ := readPRep_init hs.pre hs.stack hps hs.ctx a w d hd
  obtain ⟨hInv, d0, x, hR, -, -⟩ := hQ
  rcases hR with hR | hP
  · have h := once_word hL.hdr hR
    by_cases hb : Begun cx x.2
    · rw [ite_eq_left hb] at h
      exact .inr h
    · rw [ite_eq_right hb] at h
      exact .inl h
  · refine .inr ⟨fun i hi ↦ ?_, (pub_facts hL hP).1⟩
    show (d.get? (frameAt m0 1344 + BitVec.ofNat 64 mbOnce + BitVec.ofNat 64 i)).isSome
    have hlt : mbOnce + i < mbBytes := by unfold mbOnce mbBytes; omega
    rw [add_ofNat_add]
    exact (hInv.1 _ (.inl ⟨ProverAsm.Runtime.inRange_add hlt, fun h ↦ by
      have h' := ((ptrWord_hdr _ hlt).mp h).2
      unfold mbOnce mbFlagsPtr at h'
      omega⟩)).2.2.2

/-- **The field `seg`**: the segments, with the live blocks counted. -/
theorem runCallK_seg {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)} {tb : BitVec 64}
    {held Sh oR oW : BitVec 64 → Prop}
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (hK : RunCode rt Ss Sc kc ka ki kk)
    (hR : LateRun Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w)
    (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st)
    (hA : RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) (hb : b < 71)
    (hsees : CallSees rt Ss σ0 T sc m0 msg pin cx a w i γ.rt m st.data.dmem)
    (hop : ∀ c', Opens s c' → c' = c ∨ ∃ i' m' b' o st', Concurrent c c' ∧
      RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ (some o) st' s ∧
      held (reg o.m .rdi))
    (hSh : ∀ q, InRange (lockWord m0) 4 q → Sh q)
    (hoR : ∀ q, readJ m0 4 pin q → oR q → ∃ c' i' m' b' on' st', Concurrent c c' ∧
      RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ on' st' s ∧
      runRd Ss σ0 m0 msg pin cx w c' i' m' b' s q)
    (hoW : ∀ q, readJ m0 4 pin q → oW q → ∃ c' i' m' b' on' st', Concurrent c c' ∧
      RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ on' st' s ∧
      runWr Ss σ0 m0 msg pin cx w c' i' m' b' s q)
    (hs' : s' = runSteps (((runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
        (liftStep c)) s) :
    Eventually (RunStepIn Host.exe rt.loose (runRd Ss σ0 m0 msg pin cx w c i m b s) (runWr Ss σ0 m0 msg pin cx w c i m b s))
      (fun st₁ ↦ Stp st₁ ∨ (b + 1 < 71 ∧ ∃ x ∈ sinkL m0 (ctrWords m0 pin) st.data.dmem, AtomicAt Host.exe [x] st₁ ∧
        _root_.step1 Host.exe st₁ fun st' ↦
          RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ on st' s' ∧
          GhostStep c.worker γ γ st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem fun q ↦
            runWr Ss σ0 m0 msg pin cx w c i m b s q ∨ InRange x.1 x.2 q) ∨
        SegEnd Host.exe (rt.at γ.rt) tb on (runRd Ss σ0 m0 msg pin cx w c i m b s)
          (runWr Ss σ0 m0 msg pin cx w c i m b s) oR oW held Sh Stp st₁ fun fr on' st' ↦ (∀ q, ¬fr q) ∧ ∃ γ',
            RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s' ∧
            SinkMove c.worker (· = lockWord m0) (runWr Ss σ0 m0 msg pin cx w c i m b s) γ γ' st.data.dmem
              st'.data.dmem ∧ (Opens s c ∨ ∀ x, HeldBlock T γ' x → HeldBlock T γ x)) st := by
  have h := hA.1
  have hown : ∀ q, readJ m0 4 pin q → ¬γ.rt.own q := fun q hq ↦ hsees.2.2.2 q (.inr (.inr (.inl hq)))
  have hoth : ∀ c', c' ≠ c → s'.2 c' = s.2 c' := fun c' hc ↦ by
    rw [hs']
    exact runLift_other hc _ s
  have h3 : b = 3 → s' = s := fun e ↦ by
    subst e
    exact hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s) (runSegs_three _ _ _ _ _ _ _ _ _ c i))
  refine (seg_named (Stp := Stp) hs h (runCall_seg (s' := s') (tb := tb) hs hK hR hnull h hb
    (fun c' ho ↦ (hop c' ho).imp_right fun ⟨i', m', b', o, st', hcc, hA', hh⟩ ↦
      ⟨i', m', b', o, st', hcc, hA'.1, hh⟩) hSh
    (fun q hj ho ↦
      have ⟨c', i', m', b', on', st', hcc, hA', hr⟩ := hoR q hj ho
      ⟨c', i', m', b', on', st', hcc, hA'.1, hr⟩)
    (fun q hj ho ↦
      have ⟨c', i', m', b', on', st', hcc, hA', hr⟩ := hoW q hj ho
      ⟨c', i', m', b', on', st', hcc, hA'.1, hr⟩) hs')).monoR fun st₁ hst ↦ hst.imp_right (Or.imp ?_ ?_)
  · refine fun ⟨h5, h1, x, hx, hat, hstep⟩ ↦ ⟨h1, x, hx, hat, step1_mono hstep
      fun st' ⟨hA', hg, hsame⟩ ↦ ⟨?_, hg, hsame⟩⟩
    refine hA.next hA' (.same fun ho ↦ (h.rep.cold ho).2 (h.done5 h5)) hoth h3 (runSeg_once hs' hA') fun hidle ho ↦
      h.box_kept hs ho hidle hown fun q hq ↦ hsame q fun hw ↦ hq ?_
    exact hw.imp_right fun hw ↦ .inr (.inr (.inr ⟨x, hx, hw⟩))
  · refine SegEnd.mono (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)
      fun fr on' st' ⟨hfr, γ', hA', hmv, hnew⟩ ↦ ⟨hfr, γ', ?_, hmv, ?_⟩
    · refine hA.next hA' hnew hoth h3 (runSeg_once hs' hA') fun hidle ho ↦
        h.box_kept hs ho hidle hown fun q hq ↦ hmv.2.2.2.2 q fun hw ↦ hq ?_
      rcases hw with hw | hw | hw | ⟨y, hy, hw⟩
      · exact .inl hw
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl hw))
      · have hy : y = lockWord m0 := hy
        subst hy
        exact .inr (.inr (.inr (.inl hw)))
    · by_cases ho : Opens s c
      · exact .inl ho
      · exact .inr (hnew.1 ho)

/-- **The Merkle sink's code meets the contract with the split initializer** on the window `w`. Its only stop is that of
`calloc`'s call in the initializer's closure (`hnull`). -/
theorem sinkCodeStepsOnce_read {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)}
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hK : RunCode rt Ss Sc kc ka ki kk)
    (hR : LateRun Stp rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w)
    (hF : LateStable rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w)
    (hnull : ∀ st, ClaimNull (Once.boxCalls kk) st → Stp st) :
    SinkCodeStepsOnceTo Stp InHole Base H0 Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0) (runLab cx σ0 T sc 4 m0 pin a w)
      (runBsteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      runL0 (fun l ↦ l.2 = true) (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc))
      (RunKnown Base H0 rt cx σ0 T sc m0 pin a w) (fun c i l ↦ mBl (winTask cx pin w) c i l.1)
      (runRd Ss σ0 m0 msg pin cx w) (runWr Ss σ0 m0 msg pin cx w) (fun _ _ b on st ↦ runPriv cx b on st)
      (runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      (RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w) := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hlen := runSegs_length cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)
  have hseg : ∀ c s s', OtherSinkSeg T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
      OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (runLab cx σ0 T sc 4 m0 pin a w) c s s' := fun c s s' h ↦
    h.imp_right fun ⟨c', i, b, h1, h2, h3, h4, e⟩ ↦ ⟨c', _, h1, h2, fun _ hg ↦ runSegs_sub h3 h4 hg, e⟩
  exact
    { init := fun d γ hd hG hH hbase h0 ↦ ⟨RunRep.init hG (word_of_ready hs hd)
        (readPRepAt_init hs.pre hs.stack hps hs.ctx a w d hd)
        fun b hb ↦ hH b (readHeap_sub _ _ hb), fun _ x hx ↦ .inl (hbase x hx),
          fun x hx ↦ by rw [h0]; exact hx⟩
      ghost := fun _ _ _ h ↦ h.1.1
      reads := fun M M' γ γ' s h hG hH hback hq ↦ h.silent hG hH hback fun q hj ↦
        hq q (by rw [jobByte_readHeap]; exact hj)
      final := fun _ _ _ h hn ↦ h.final hn
      known := fun _ _ _ h hn ↦ h.2.1 hn
      old := fun _ _ _ h ↦ h.2.2
      split := fun c ↦ runSegs_split _ _ _ _ _ _ _ _ _ c
      bl0 := fun _ _ _ ↦ rfl
      idle0 := fun _ h ↦ by cases h
      flat := fun c i ↦ runSegs_flat _ _ _ _ _ _ _ _ _ c i
      start := fun c i γ m s hcl h1 h2 hc hf hhole hM hb hop _ hP hD hFit ↦
        have h0 : RunAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m γ none ⟨m, (keepSink m0).entry⟩ s :=
          ⟨rfl, ⟨hcl, h1, h2, hc, hf, hM.1, hb, hP, hD, hFit⟩, hop, rfl, rfl⟩
        ⟨.inl ⟨by decide, h0, fun _ _ hq ↦ hq, hhole⟩, hM.2, fun ho ↦ absurd ho hop⟩
      rep := fun _ _ _ _ _ _ _ _ h ↦ ⟨h.1.rep, h.2.1⟩
      link := fun _ _ _ _ _ _ _ _ h ↦ ⟨h.1.link.flag, h.1.link.word⟩
      seg := fun c i m b γ on st s tb held Sh oR oW hb h hsees _ hop hSh hoR hoW ↦ by
        intro s'
        rw [hlen c i] at hb ⊢
        exact runCallK_seg hs hK hR hnull h hb hsees hop (fun q hq ↦ hSh _ q rfl hq) hoR hoW rfl
      rdIn := fun _ _ _ _ _ _ hq ↦ runRd_in hs hq
      wrIn := fun _ _ _ _ _ _ hq ↦ runCall_wrIn hq
      sets := fun _ _ _ _ _ _ _ h1 h2 ↦ ⟨runRd_regs h1 h2, runWr_regs h1⟩
      heap := fun _ _ _ _ h _ hx ↦ runRep_heap hs h.1 hx
      words := fun _ _ hq ↦ sinkL_job hq
      wordsOff := fun _ _ _ _ _ h hq hw ↦ by
        rw [hw]
        exact sinkL_word hs h.1 hq
      wordsRead := fun _ _ h ↦ sinkL_run fun q hq ↦ h q (.inl (readJ_hdr hq))
      later := fun _ _ _ _ _ _ _ _ _ hcl hlo hii hhi h hP ↦ runSegs_ready hs hcl hlo hii hhi h.1.rep hP
      excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcc h h' hw hj ↦ runCall_excl hs ha hcc h.1 h'.1 hw hj
      held := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' hq ↦ runCall_held h.1 h'.1 hq
      priv := fun _ _ _ _ _ _ _ _ _ h hq ↦ runCall_priv h.1 hq
      atomicOnly := fun _ _ _ _ _ _ _ _ _ h hq ↦ runCall_atomicOnly hs h.1 hq
      keep := fun _ _ _ _ _ _ _ _ _ _ _ hstep ↦ runCall_keep (hseg _ _ _ hstep)
      stable := fun _ _ _ _ _ _ _ _ _ _ _ h hstep hrep hheld hback hkept hsame hlive hown hfresh hblock ↦
        h.stable (h.1.stable hs hK.stack hF (hseg _ _ _ hstep) hrep.1 hheld hkept hsame hlive hown hfresh hblock)
          (otherSteps_loc (hseg _ _ _ hstep)) hrep hback
      done := fun c i m γ on st s h ↦ by
        rw [hlen c i] at h
        rcases h.1 with ⟨hb, -⟩ | ⟨k, hk, hL⟩
        · exact absurd hb (by decide)
        obtain rfl : k = 65 := by omega
        have hX : SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m 67 st (dropRun s) := hL.call.base.1
        obtain ⟨h1, h2, h3, h4, h5, -⟩ := sinkRet_done (sinkAtX_last hX)
        exact ⟨hL.shut, h1, h2, h3, h4, h5, hL.sees.2.1⟩ }

end

end

#guard_axioms runCall_seg
#guard_axioms seg_named
#guard_axioms RunCall.stable
#guard_axioms word_of_ready
#guard_axioms runCallK_seg
#guard_axioms sinkCodeStepsOnce_read

end ProverAsm.Commit.X64.Keep
