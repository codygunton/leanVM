module

public import ProverAsm.Commit.X64.Keep.PubNarrow
public import ProverAsm.Runtime.SegRun
public import ProverAsm.Runtime.RunData
public import ProverAsm.Runtime.X64.CallRule
import all ProverAsm.Commit.X64.LeafHash.Outer
import ProverAsm.Heavy

/-!
# The segments after the claim, as segments of the pool's machine

The contract with the split initializer (`SinkCodeStepsOnce`) has its segments under `RunStepIn`: no call of `calloc` or
of `Once::call` is a step inside one. From the claim's `xchgb` on, `absorb` and `complete` call only the prover's own
functions, `memset` and `memcpy`. Their segments are proved for each `pre` of the runtime, so they hold under
`RunStepIn` with the same sets, words and boundaries (`segStepIn_run`).

- `sinkAt2_segR`, `sinkAtX_segR`: the segment at boundary `2`, and the segment at each boundary from `3` on, for each
  step relation `tr` that has the machine's steps. `tr := RunStepIn Host.exe rt.loose _ _` with the identity is the machine's
  form.

The boundary numbers and the model's states are those of `callAt`, where the initializer's call is one step.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn hashManyRd hashManyWr)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

public section

/-! ## The segments -/

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The segment at boundary `2`** (`sinkAt2_segSets`), for each step relation `tr` that has the machine's steps. -/
theorem sinkAt2_segR {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss P cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hl : ∀ s₁ Q, RunStepIn Host.exe rt.loose (sinkRd Ss P (laterRd Ss P cx w) c i σ m 2 s)
      (sinkWr Ss P (laterWr Ss P cx w) c i σ m 2 s) s₁ Q → tr s₁ Q) :
    let segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually tr
      (fun st₁ ↦ Stp st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL P (ctrWords P) st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (2 + 1) st₁ s') st := by
  intro segs s'
  exact Eventually.of_imp (fun _ _ h ↦ hl _ _ h) (run_loose (Eventually.of_imp (fun _ _ h ↦ segStepIn_run h)
    (sinkAt2_segSets (pr := fun _ ↦ False) hpa hpq h hRI hcx hfa hSs h2 hsees hbl hleaf hSl hSc hb hHM hS0)) (Nat.le_refl _))

/-- **The segment at each boundary from `3` on** (`sinkAtX_segSets`), for each step relation `tr` that has the machine's
steps. -/
theorem sinkAtX_segR {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    {σ σ₀ : RtState} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 P cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hl : ∀ s₁ Q, RunStepIn Host.exe rt.loose (sinkRd Ss P (laterRd Ss P cx w) c i σ m b s)
      (sinkWr Ss P (laterWr Ss P cx w) c i σ m b s) s₁ Q → tr s₁ Q) :
    let segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually tr
      (fun st₁ ↦ Stp st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (sinkL P (ctrWords P) st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (b + 1) st₁ s') st := by
  intro segs s'
  exact Eventually.of_imp (fun _ _ h ↦ hl _ _ h) (run_loose (Eventually.of_imp (fun _ _ h ↦ segStepIn_run h)
    (sinkAtX_segSets (pr := fun _ ↦ False) hb3 hpa hpq h hRI hcx hfa hx hsees hSc hb hHM hS0)) (Nat.le_refl _))

end

end

#guard_axioms sinkAt2_segR
#guard_axioms sinkAtX_segR

end ProverAsm.Commit.X64.Keep
