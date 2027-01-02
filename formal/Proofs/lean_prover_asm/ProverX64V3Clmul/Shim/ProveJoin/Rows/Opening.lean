import ProverAsm.Runtime.X64.HoleOff
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Reduction
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Model.Transcript.Prover
import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen
import Bridge.ProverX64V3Clmul.Code.Whir.ProjectClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure1
import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure3
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
import ProverAsm.Heavy

/-!
# C10.12:pcsOpen and C11.09: `pcs::open` as one call, and the whole run of `prove_execution`
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open ProverAsm.Model.Transcript (proveFrom)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-- **The transcript `ps` in the `ProverState` at `p`**: its sponge, the proof's bytes, the openings, their buffers held. -/
def TranscriptAt (own : List (BitVec 64 × Nat)) (p : BitVec 64) (ps : ProverAsm.Model.Transcript.ProverState) (m : MachineData) : Prop :=
  ∃ sp bufs, ProverAsm.Model.Transcript.Holds ps.fs sp ∧ ProverStateAt m.dmem p sp ps.proof ps.openings bufs ∧ ∀ b ∈ bufs.blocks, b ∈ own

open ProverX64V3Clmul.Whir in
/-- **The codes whose allocations the jobs of the recursive prover call**: `Terms::project`'s closure and the two passes' of `transpose_forward_ntt_sparse_ext`, and the two copies of
`finish_grow` that they call. The other jobs allocate nothing. -/
def jobAllocCodes : List (List Directive) :=
  [ProjectClosure0.code, TransposeForwardNttSparseExtClosure1.code, TransposeForwardNttSparseExtClosure3.code, ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code,
    ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code]

/-- **The allocations of the jobs that the recursive prover publishes itself**, each code at its place. -/
def jobAllocs [Host] (calls : List LibSite) : Prop := ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) jobAllocCodes ks ∧
  calls = (List.zip jobAllocCodes ks).flatMap fun (F, k) ↦ allocsOf F k 0 F.length

/-- **The one failure of `pcs::open` from `s0`**: a refused allocation of its own, of a function that it calls, the opening among them, or of a claim of the recursive prover's jobs. -/
def PcsOpenRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  let F := ProverX64V3Clmul.Whir.PcsOpen.code
  ∃ calls, jobAllocs calls ∧ StageStop { stageOf F k 0 F.length with disps := [⟨Kraken.label! pcsLabel, calls⟩] } s0 st

/-- The blocks that `pcs::open` takes at its call: the stack's, the commitment's and the transcript's. -/
def openGiven (a : PcsOpenArgs) (d : DataMem) : List (BitVec 64 × Nat) := a.owned ++ [a.oodBlock d] ++ a.psBufs.blocks

/-- **`pcs::open` has returned at `st`**, from its call at `m0` with the arguments `a`. `PcsReturn` says what it gives. The transcript's blocks are the one result in the heap (`Back`): none is one that the caller kept, and none is a scratch's line. -/
def OpeningBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  PcsOpenPost rt S σ T pool wp cell tb sc a m0 st.data ∧
    ∃ σ' sponge' proof' openings' bufs', Back rt S σ T pool wp tb cell sc (openGiven a m0.dmem) ((a.ps, proverStateBytes) :: openGiven a m0.dmem) m0 σ' bufs'.blocks st ∧
      ProverStateAt st.data.dmem a.ps sponge' proof' openings' bufs' ∧
      (Accepts a.program (some a.script) a.sponge a.trees →
        match proveFrom keccakF1600 a.program (some a.script) (transcriptState a.sponge a.proof a.openings) a.trees with
        | none => (reg st.data .rax).toNat % 256 = 1
        | some ps' => (reg st.data .rax).toNat % 256 = 0 ∧ ProverAsm.Model.Transcript.Holds ps'.fs sponge' ∧ ps'.proof = proof' ∧ ps'.openings = openings')

/-- **C10.12:pcsOpen, `pcs::open` to its return**: from its entry, over the opening and the drop of its own blocks.

The return is as the contract says (`PcsOpenPost`): the stack, the commitment and the out-of-domain point are freed. For a script that the verifier accepts from the entry's sponge and the stack's tree, the transcript is that of
the specification's run (`proveFrom`), with AL = 0; where that run has no proof, a search for a nonce failed, and AL = 1. C11.08 gives the acceptance, for the claims of `ToPcsOpen`.

It follows from C10.02 (the opening's call, with the frame kept) and C10.12 (the opening's return), and the code after the return. `holeOff`: the library's model has the hole unmapped. The pool's rule for a claim that writes its worker's slot asks it, and the library's contracts do not give it. The one other end is a refused allocation. The cut is the return. -/
def PcsReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell off → HoleOff rt → ∀ k, Placed ProverX64V3Clmul.Whir.PcsOpen.code k → ∀ S σ T pool wp sc a m0, pcsNeed S0 ≤ S → rt.budget = S0 → sc.tbs 0 = tb → sc.off = off →
    a.rest.length < maxStackedClaims → PcsEntry rt S σ T pool wp tb cell sc a m0 →
    Eventually (step1 Host.exe) (fun st ↦ OpeningBack rt S σ T pool wp tb cell sc a m0 st ∨ PcsOpenRefused k ⟨m0, Kraken.label! pcsLabel⟩ st) ⟨m0, Kraken.label! pcsLabel⟩

/-- **`prove_execution` has returned at `st` with the result of the specification**: its proof, or the error of a grind where its prover makes none; the process is in a state that the rest of Prove and a later call can use (`ExecBack`). -/
def ExecutionDone [Kraken.Labels] (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches) (ebl kbl : List ProverAsm.Model.End.HeapBlock) (mx : MachineData)
    (st : MachineState) : Prop :=
  Halts x ∧ ∃ σ' T' pool' wp' sc' own, ExecBack rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own st ∧ ProofResult own x (reg mx .rdi) st.data.dmem

end ProverX64V3Clmul.Shim.ProveJoin.Rows
