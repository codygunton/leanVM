module

public import ProverAsm.Commit.X64.Keep.PubNarrow
public import ProverAsm.Runtime.SegRun
import all ProverAsm.Commit.X64.LeafHash.Outer
import ProverAsm.Heavy

/-!
# The segments after the claim, as segments of the pool's machine

The contract with the split initializer (`SinkCodeStepsOnce`) has its segments under `RunStepIn`: no call of `calloc` or
of `Once::call` is a step inside one. From the claim's `xchgb` on, `absorb` and `complete` call only the prover's own
functions, `memset` and `memcpy`. Their segments are proved for each `pre` of the runtime, so they hold under
`RunStepIn` with the same sets, words and boundaries (`segStepIn_run`).

- `HashManySpecIn.run`, `LeafHashSpecIn.run`: the confined contracts of the two callees under `RunStepIn`.
- `sinkAt2_segR`, `sinkAtX_segR`: the segment at boundary `2`, and the segment at each boundary from `3` on, for each
  step relation `tr` that has the machine's steps. `tr := RunStepIn Host.exe rt _ _` with the identity is the machine's
  form, and `runStepIn_seg` gives `SegStepIn`'s.

The boundary numbers and the model's states are those of `callAt`, where the initializer's call is one step.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn hashManyRd hashManyWr)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

public section

/-! ## The callees -/

/-- **`hash_many_from_state_uninit`'s confined contract, under the machine's steps.** -/
theorem _root_.ProverAsm.Keccak.X64.HashManySpecIn.run [Host] {S : Nat} (h : HashManySpecIn S) {rt : Runtime}
    (hb : rt.budget ≤ S) {m : MachineData} (hpre : HashManyPre S m) :
    Eventually (RunStepIn Host.exe rt (hashManyRd S m) (hashManyWr S m)) (RetOf (HashManyPost S) m)
      ⟨m, Kraken.label! hashManySym⟩ :=
  Eventually.of_imp (fun _ _ h ↦ step0In_run h) (h { rt with pre := fun _ ↦ False } hb m hpre)

/-- **`LeafHasher::hash`'s confined contract, under the machine's steps.** -/
theorem _root_.ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn.run [Host] {S : Nat} (h : LeafHash.LeafHashSpecIn S)
    {rt : Runtime} (hb : rt.budget ≤ S) {m : MachineData} (hpre : LeafHashPre S m) :
    Eventually (RunStepIn Host.exe rt (LeafHash.leafHashRd S m) (LeafHash.leafHashWr S m)) (RetOf (LeafHashPost S) m)
      ⟨m, Kraken.label! leafHashSym⟩ :=
  Eventually.of_imp (fun _ _ h ↦ step0In_run h) (h { rt with pre := fun _ ↦ False } hb m hpre)

/-! ## The segments -/

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The segment at boundary `2`** (`sinkAt2_segSets`), for each step relation `tr` that has the machine's steps. -/
theorem sinkAt2_segR {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hl : ∀ s₁ P, RunStepIn Host.exe rt (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m 2 s)
      (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m 2 s) s₁ P → tr s₁ P) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually tr
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s') st := by
  intro segs s'
  exact Eventually.of_imp (fun _ _ h ↦ hl _ _ (segStepIn_run h))
    (sinkAt2_segSets (pr := fun _ ↦ False) hpa hpq h hS hRI hps hcx hfa hSs h2 hsees hbl hleaf hSl hSc hb hHM hS0)

/-- **The segment at each boundary from `3` on** (`sinkAtX_segSets`), for each step relation `tr` that has the machine's
steps. -/
theorem sinkAtX_segR {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ σ₀ : RtState} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hl : ∀ s₁ P, RunStepIn Host.exe rt (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s)
      (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s) s₁ P → tr s₁ P) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually tr
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) st₁ s') st := by
  intro segs s'
  exact Eventually.of_imp (fun _ _ h ↦ hl _ _ (segStepIn_run h))
    (sinkAtX_segSets (pr := fun _ ↦ False) hb3 hpa hpq h hS hRI hps hcx hfa hx hsees hSc hb hHM hS0)

end

end

#guard_axioms ProverAsm.Keccak.X64.HashManySpecIn.run
#guard_axioms ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn.run
#guard_axioms sinkAt2_segR
#guard_axioms sinkAtX_segR

end ProverAsm.Commit.X64.Keep
