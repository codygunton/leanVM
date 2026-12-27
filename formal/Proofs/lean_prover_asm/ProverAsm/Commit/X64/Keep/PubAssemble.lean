module

public import ProverAsm.Commit.X64.Keep.PubAt
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# Facts of the call's boundaries for the heap `readHeap`

The boundaries are `pubCall` (`Keep/PubAt.lean`).

- `readPRepAt_finalH`: the field `final` of the sink's contract for the heap `readHeap`.
- `ctrWords_in`, `buffer_job`: a counter's word is of the builder, a byte of the nodes' buffer is a job byte.
- `pubCall_stable`: the boundaries hold after another claim's steps. `lateStable` (`Keep/RunSink.lean`) uses it for the
  boundaries from the claim on.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}
  {a : BitVec 64}

/-- **The field `final`** for the heap `readHeap`: `readPRepAt_final`. -/
theorem readPRepAt_finalH (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx σ0 T sc lanes m0 pin a w M s) :
    ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
      ∀ q, JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) M q → M.get? q = d.get? q := by
  rw [jobByte_readHeap]
  exact readPRepAt_final w M s h

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}

omit [Host] in
/-- A counter's word is of the builder. -/
theorem ctrWords_in {q : BitVec 64} (hq : InWords (ctrWords m0 pin) q) :
    InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q := by
  obtain ⟨x, hx, hin⟩ := hq
  obtain ⟨j, u, hju, rfl⟩ := ctrWords_unit hx
  exact Or.inr ⟨j, u, hju, hin⟩

/-- Each byte of the nodes' buffer is a job byte. -/
theorem buffer_job {q : BitVec 64}
    (hq : InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) q) : readJ m0 4 pin q :=
  readJ_region (lanes := 4) (m0 := m0) (pin := pin)
    (pin.np, 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) List.mem_cons_self q hq

/-- **The field `stable` at each boundary, for a list of another claim's steps** (`OtherSteps`): the premises are on the
memory `M'` after all of them. -/
theorem pubCall_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) (hF : Absorb.fsz ≤ Ss)
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem) :
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRepAt cx σ0 T sc 4 m0 pin a w M' s' →
    KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro hH hstep hM hkept hk hrt
  refine hH.stable hM fun hM ↦ ?_
  have hA := hH.base.1
  have hA' : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b
      ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
    match b, hA with
    | 0, hA => exact sinkAt0_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 1, hA => exact sinkAt1_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 2, hA => exact sinkAt2_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | b + 3, hA => exact sinkAtX_stable h hS hps hF c i σ m st s s' M' hA hstep hM hkept hk hrt
  exact ⟨hA', callAt_offStable h hS hps hA hH.base.2 hA' fun σ₀ h1 h2 ↦
    let ⟨σ₁, h3, h4, _, _, h5⟩ := hrt σ₀ h1 h2
    ⟨σ₁, h3, h4, h5⟩⟩

end

end

#guard_axioms readPRepAt_finalH
#guard_axioms pubCall_stable

end ProverAsm.Commit.X64.Keep
