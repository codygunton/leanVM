module

public import ProverAsm.Contract.Whir.GrindPoly

/-!
# The call of `ProverState::add_root` in `whir::recursive_prover_with_prepared_basis` (2825 to 2829)

A round's root, copied from the tree to `3136(%rsp)` (2823, 2824), is observed and appended to the proof.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir.RootSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

section
variable [Kraken.Labels]

/-- **The state before the call** (2825): the frame, the stack, the runtime and the `ProverState` (`SiteAt`); the root's
32 bytes at `3136(%rsp)`, whose address is in R15; the round constants none of the runtime's. -/
structure RootPre (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (root : Digest256) (ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt whirSite rt S σ sponge proof openings h ps m where
  slot : reg m .r15 = frameAt m 3136
  root : BytesAt m.dmem (frameAt m 3136) (digestBytes root)
  rcOwn : NotOwned σ [(rcAddr, rcSize)]

/-- **The state after it** (2829): the root observed and appended, the runtime at `σ'`, the proof's header `pv`; the
frame, the stack and the `ProverState` as `SiteAt` again; everything else as `PsKept` says; the callee-saved registers
and RSP as before. -/
def RootPost (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (root : Digest256) (ps : BitVec 64) (m m' : MachineData) : Prop :=
  ∃ σ' pv, SiteAt whirSite rt S σ' (rootObserved sponge root) (proof ++ digestBytes root) openings
      { h with proof := pv } ps m' ∧
    PsKept S ps σ h.proof m σ' pv m' ∧ rspOf m' = rspOf m ∧ ∀ r ∈ whirSite.keep, reg m' r = reg m r

end

end ProverAsm.Contract.Whir.RootSite

end
