module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailWhole
public import ProverX64V3Clmul.KeccakGkr.Prove.TailRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Ends
import ProverAsm.Heavy

/-!
# `prove_layer` and `open` at their calls in `Witness::prove`

`LayerAt` and `OpenAt` are the callees' contracts for one call of `Witness::prove`: what the frame has at the call, and the callee's return or a
refused allocation. Besides the callee's precondition they say where the call is: the run of the frame so far (`RunT`), from which the caller's
entry gives the pool's state; where the arguments are that the caller was given; the layers run so far (`Layered`), which give the claim's and the transcript's shape; the scratch's sizes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

section

/-- The frame's region's byte `o` (code offset `o - 16`). -/
abbrev fa (c : Call) (o : Nat) : BitVec 64 := c.base + BitVec.ofNat 64 o

end

variable [Host]

/-- A layer's prover of the model. -/
abbrev LayerProver : Type := ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim → LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim

/-- **`prove_layer` at its call** (2001), for the model's layer prover `pl`: it returns with its postcondition, or an allocation was refused. -/
def LayerAt (c : Call) (pl : LayerProver) : Prop :=
  ∀ (lines : Nat → BitVec 64 × Nat) (bl : List Region) (pv : VecHdr) (σ : RtState) (Rd : BitVec 64 → Prop) (cl : LeanVM.Protocol.Verifier.KeccakClaim)
    (pb wb tb pdb : BitVec 64 × Nat) (sp : Sponge) (pf : List UInt8) (m : MachineData),
    RunT c lines bl sp pf pv σ m → rspOf m = rspOf c.m0 - BitVec.ofNat 64 2000 → reg m .rdx = reg c.m0 .rsi → (reg m .rdi).toNat % 8 = 0 → (∀ p, Rd p ↔ c.Rd p ∧ (c.m0.dmem.get? p).isSome) → Layered c pl (reg m .r8).toNat cl sp pf → ScratchSized c tb pdb →
    ProveLayerPre c.rt c.S σ c.X lines Rd c.w cl pb wb tb pdb sp pf c.os (hT c pv) m → LayerImage σ c.X lines c.S pb wb tb pdb (hT c pv) m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProveLayerPost c.rt c.S σ c.X lines pl c.w cl tb pdb sp pf c.os (hT c pv) m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! proveLayerSym⟩

/-- **`open` at its call** (2045), after the last layer: it returns with its postcondition, or an allocation was refused. The claim, `eq` and the `AtInstance`
are in the frame. -/
def OpenAt (c : Call) (pl : LayerProver) : Prop :=
  ∀ (lines : Nat → BitVec 64 × Nat) (bl : List Region) (pv : VecHdr) (σ : RtState) (Rd : BitVec 64 → Prop) (cl : LeanVM.Protocol.Verifier.KeccakClaim)
    (pb wb : BitVec 64 × Nat) (a : OpenMoved) (sp : Sponge) (pf : List UInt8) (m : MachineData),
    RunT c lines bl sp pf pv σ m → rspOf m = rspOf c.m0 - BitVec.ofNat 64 2032 → reg m .rdi = reg c.m0 .rdi → reg m .rsi = reg c.m0 .rdx → (∀ p, Rd p → c.Rd p) → (∀ b ∈ a.taken ++ claimBlocks pb wb, b ∈ bl) →
    Layered c pl c.w.shape.depth cl sp pf → a.eq = eqM c → a.ai = atM c →
    OpenKPre c.rt (c.S - 32) σ c.X lines Rd (shM c) c.committed cl pb wb a (fa c 1048) (fa c 208) (fa c 592) sp pf c.os (hT c pv) m →
    OpenImage σ c.X lines (c.S - 32) pb wb a (fa c 1048) (fa c 208) (fa c 592) (hT c pv) m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      OpenKPost c.rt (c.S - 32) σ c.X lines (shM c) c.committed cl a sp pf c.os (hT c pv) m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! openSym⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
