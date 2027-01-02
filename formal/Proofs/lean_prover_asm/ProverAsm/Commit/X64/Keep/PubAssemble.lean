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
variable [Host] {P : Place} {lanes : Nat} {cx : Ctx}
  {a : BitVec 64}

/-- **The field `final`** for the heap `readHeap`: `readPRepAt_final`. -/
theorem readPRepAt_finalH (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx P a w M s) :
    ∃ d, MerkleSame P.hdr P.Arena P.Free d s.1 ∧
      ∀ q, JobByte P.readJ P.readHeap M q → M.get? q = d.get? q := by
  rw [jobByte_readHeap]
  exact readPRepAt_final w M s h

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}

omit [Host] in
/-- A counter's word is of the builder. -/
theorem ctrWords_in {q : BitVec 64} (hq : InWords (ctrWords P) q) :
    InBuilder P.np P.uptr (2 ^ P.N) P.cut q := by
  obtain ⟨x, hx, hin⟩ := hq
  obtain ⟨j, u, hju, rfl⟩ := ctrWords_unit hx
  exact Or.inr ⟨j, u, hju, hin⟩

/-- Each byte of the nodes' buffer is a job byte. -/
theorem buffer_job {q : BitVec 64}
    (hq : InRange P.np (32 * ((2 * 2 ^ P.N) >>> P.cut - 1)) q) : P.readJ q :=
  readJ_region 
    (P.np, 32 * ((2 * 2 ^ P.N) >>> P.cut - 1)) List.mem_cons_self q hq

/-- **The field `stable` at each boundary, for a list of another claim's steps** (`OtherSteps`): the premises are on the
memory `M'` after all of them. -/
theorem pubCall_stable (h : P.Ok) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) (hF : Absorb.fsz ≤ Ss)
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem) :
    pubCall rt Ss Sc Sx S0 P cx a ka ki kq w c i σ m b st s →
    OtherSteps P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (pSteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
        P.Arena (fun _ ↦ a) (winTask cx P w)) c s s' →
    readPRepAt cx P a w M' s' →
    KeptOff (P.readJobP cx a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ P.readHeap st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ P.readHeap M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx P w i).length) q ∨
          JobByte P.readJ P.readHeap st.data.dmem q)) ∧
        RtFresh (P.readJobP cx a) σ₁ M' ∧
        ∀ b ∈ P.readHeap M', b ∈ P.readHeap st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx P w i).length) q)) →
    pubCall rt Ss Sc Sx S0 P cx a ka ki kq w c i σ m b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro hH hstep hM hkept hk hrt
  refine hH.stable hM fun hM ↦ ?_
  have hA := hH.base.1
  have hA' : callAt rt Ss Sc Sx S0 P cx a ka ki kq w c i m b
      ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
    match b, hA with
    | 0, hA => exact sinkAt0_stable h hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 1, hA => exact sinkAt1_stable h hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 2, hA => exact sinkAt2_stable h hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | b + 3, hA => exact sinkAtX_stable h hF c i σ m st s s' M' hA hstep hM hkept hk hrt
  exact ⟨hA', callAt_offStable h hA hH.base.2 hA' fun σ₀ h1 h2 ↦
    let ⟨σ₁, h3, h4, _, _, h5⟩ := hrt σ₀ h1 h2
    ⟨σ₁, h3, h4, h5⟩⟩

end

end

#guard_axioms readPRepAt_finalH
#guard_axioms pubCall_stable

end ProverAsm.Commit.X64.Keep
