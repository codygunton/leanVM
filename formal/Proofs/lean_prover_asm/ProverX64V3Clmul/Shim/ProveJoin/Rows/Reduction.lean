import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
import ProverAsm.Contract.Prove.ImageListsAll
import ProverX64V3Clmul.KeccakGkr.Prove.Facts
import ProverX64V3Clmul.KeccakGkr.Prove.TCallShared
import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Contract.Prove.HoldCommit
import ProverAsm.Heavy

/-!
# C9.17:wholeKeccak, C9.12:proveEntry and C11.09: the Keccak reduction as one call, and `prove_execution`'s return

`KeccakCall` is the entry of `Witness::prove`. `KeccakReturn` goes from this entry to the return. `ToKeccakProve` goes from the entry of `prove_execution` to this entry. `ExecutionReturn` goes from the entry of
`prove_execution` to its return, with the proof of the specification.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageLayer toGkrOutputClaim packLog)
open ProverAsm.Model.End (HeapBlock errTag fieldOf)
open ProverAsm.Contract.Prove.EntryImage (FixedByte LinkOk proveImageAll)
open ProverX64V3Clmul.KeccakGkr (WitnessProve.code)
open ProverX64V3Clmul.KeccakGkr.Prove (proveFrame proveSym)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-! ## The entry of `Witness::prove` -/

/-- **The linked file's read-only objects** are in the memory `m`: their bytes are data memory, and none is the runtime's, on the stack, in the call's regions `rs`, in the transcript at `ps` or its blocks, or one that a dispatch writes. `prove_layer`
and `open` read constants, jump tables and vtables of the file; `ProveLayerPre` and `OpenKPre` name none of them. -/
def ImageOff [Kraken.Labels] (σ : RtState) (X : ProverX64V3Clmul.Mle.FillTab.Disp) (lines : Nat → BitVec 64 × Nat) (N : Nat) (ps : BitVec 64)
    (rs : List (BitVec 64 × Nat)) (h : ProverAsm.Statement.TranscriptTier.PsHeap) (m : MachineData) : Prop :=
  ProverAsm.Contract.Prove.EntryImage.FileAt ProverAsm.Contract.Prove.EntryImage.proveImageAll m.dmem ∧ ∀ q, ProverAsm.Statement.Commit.X64.InRegions ProverAsm.Contract.Prove.EntryImage.proveImageAll.fixed q →
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m N q ∧ ¬ ProverAsm.Statement.Commit.X64.InRegions rs q ∧ ¬ InRange ps ProverAsm.Statement.TranscriptTier.psSize q ∧ ¬ ProverAsm.Statement.Commit.X64.InRegions h.blocks q ∧ ¬ X.W lines m.dmem q

/-- The stack that `Witness::prove` needs, `S0` for the library: 120 KiB for its own code and that of its callees. Over all callees the largest count is 110704 bytes: `prove_layer` with a claim of its skip sums on the same thread. -/
def keccakNeed (S0 : Nat) : Nat := S0 + 122880

/-- **The entry of `Witness::prove`**, for the steps `steps` and the committed column `col`, with `S` bytes of stack: the landed precondition, and what the code needs besides.

- `witness`: the witness is the one that `from_committed` makes of the column;
- `column`: the column is the one that the build writes for the steps' inputs. With it each layer is the specification's;
- `weights`: the output claim has a weight for each of the 1600 positions, by which the bounds checks hold;
- `image`: the linked file's read-only objects are in memory, off all that the call writes;
- `link`, `index`, `threads`, `vts`: these objects are where the link puts them, by which the constants are aligned; each `tls_index` of the file has the offset `0`; no word of a thread is one that the program only
  reads; no vtable wraps around. The jobs' dispatches in `prove_layer` and `open` need them. `prove_execution` has them: its entry's image (`CallImage`), which its cuts keep (`ImageKept`);
- `ready`, `inTask`, `thread`: the pool is set up, with one thread too, and the thread's `IN_TASK` is clear;
- `dtpoff`, `atexit`: the place of `SCRATCH` in a thread's block, and the destructor function is linked;
- `ground`: no challenge of a grind waits in the sponge. Each caller has it, and each layer asks it;
- `few`, `proof`: the numbers by which no size overflows. `open` and each layer ask a proof shorter than `2 ^ 32` bytes, and the twelve layers before the last of these calls add less than `2 ^ 17`. -/
structure KeccakCall [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) (steps : Nat) (col : Array K) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call) : Prop where
  pre : ProverX64V3Clmul.KeccakGkr.Prove.Entry c
  sizes : c.rt = rt ∧ c.S + proveFrame = S
  witness : c.w = stageWitness steps col (fun _ ↦ 0) ∧ c.committed = col
  column : ∃ inputs : Array LeanVM.Semantics.KeccakState, inputs.size = steps ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog steps) inputs col
  weights : c.output.weights.length = 1600
  image : ImageOff c.σ c.X c.lines S (reg c.m0 .rdx) [(reg c.m0 .rdi, 48)] c.h c.m0
  link : LinkOk proveImageAll
  index : ∀ l ∈ proveImageAll.tls, WordAt c.m0.dmem (addrOf l + 8#64) 8 0
  threads : ∀ i < c.X.T, ∀ q, TlsByte ⟨c.X.tbs, off, c.lines⟩ i q → ¬ FixedByte q
  vts : ∀ s ∈ proveImageAll.slots, NoWrap (addrOf s.1) 48
  ready : PoolReady c.σ c.X.T c.X.p c.X.wp cell ⟨c.X.tbs, off, c.lines⟩ c.m0.dmem
  inTask : c.X.it = tb + addrOf inTaskDtpoffLabel ∧ WordAt c.m0.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  thread : c.X.tbs 0 = tb ∧ c.X.cell = cell ∧ c.X.off = off
  hole : HoleUnmapped c.m0.dmem
  dtpoff : ScratchDtpoff off
  atexit : CxaThreadAtexitLinked
  ground : c.sp.ground = none
  few : FewThreads c.X.T
  proof : c.pf.length < 2 ^ 31

/-- **The entry has `SharedApart`**: what a dispatch reads and its workers write is off the call's stack, the result, the transcript and its blocks. The precondition says it through `Disp.Shared`. -/
theorem KeccakCall.sharedApart [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off steps : Nat} {col : Array K} {c : ProverX64V3Clmul.KeccakGkr.Prove.Call} (H : KeccakCall rt S tb cell off steps col c) :
    SharedApart c.σ S c.X.p c.X.wp c.X.T cell ⟨c.X.tbs, off, c.lines⟩ ((reg c.m0 .rdi, 48) :: (reg c.m0 .rdx, ProverAsm.Statement.TranscriptTier.psSize) :: c.h.blocks) c.m0 [] := by
  obtain ⟨-, e1, e2⟩ := H.thread
  rw [← e1, ← e2, ← H.sizes.2]
  refine ProverX64V3Clmul.KeccakGkr.Prove.sharedApart_of H.pre.disp H.pre.stackX (fun r hr q hin ↦ H.pre.objX q ?_) H.pre.there
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl hin
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inr (.inr (.inl hin))
  · exact .inr (.inr (.inr ⟨r, hr, hin⟩))

/-! ## The rows -/

/-- **`Witness::prove` has returned at `st`**, from the call `c`. `KeccakReturn` says what it gives. -/
def ReductionBack [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) (steps : Nat) (col : Array K) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call) (st : MachineState) : Prop :=
  ∃ σ' own op sp bytes, Back rt S c.σ c.X.T c.X.p c.X.wp tb cell ⟨c.X.tbs, off, c.lines⟩ (c.h.proof.block 1) ((reg c.m0 .rdi, 48) :: (reg c.m0 .rdx, ProverAsm.Statement.TranscriptTier.psSize) :: c.h.proof.block 1) c.m0 σ' own st ∧
    transcriptRun ((stageWitness steps col fun _ ↦ 0).prove stageLayer col c.output) c.sp = some (op, sp, bytes) ∧
    TranscriptNow own σ' st.data.dmem (reg c.m0 .rdx) ⟨c.sp, c.pf, c.os, c.h⟩ sp bytes ∧
    VecHeld own st.data.dmem (reg c.m0 .rdi) op.point ∧ VecHeld own st.data.dmem (ProverAsm.Statement.Commit.off (reg c.m0 .rdi) 24) op.slices ∧
    Named own (proofFree st.data.dmem (reg c.m0 .rdx) ++ ProverX64V3Clmul.DropGlue.vecFree st.data.dmem (reg c.m0 .rdi) ++ ProverX64V3Clmul.DropGlue.vecFree st.data.dmem (ProverAsm.Statement.Commit.off (reg c.m0 .rdi) 24))

/-- **C9.17:wholeKeccak, the Keccak reduction**: the whole run of `Witness::prove`, over the twelve layers and the opening. The library's states have no data in the hole (`HoleOff`), as at C10.12:pcsOpen.

At the return the transcript is the specification's after the reduction: the segment's challenges, the committed part of the claim, the layers, then the opening with its 64 slices. The result has the opening's point and
slices, each in a block of its own, which the caller can free. The witness, the column and the output claim are as they were.

The one other end is a refused allocation, of this function, of one that it calls, or of a job. The rows C9.12 to C9.17 are places on this way, and their proofs are parts of this one. The cut is the return, so the run comes to
it once. -/
def KeccakReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell off → HoleOff rt → ∀ k, Placed WitnessProve.code k → ∀ S steps col (c : ProverX64V3Clmul.KeccakGkr.Prove.Call), keccakNeed S0 ≤ S → rt.budget = S0 → KeccakCall rt S tb cell off steps col c →
    Eventually (step1 Host.exe) (fun st ↦
      ReductionBack rt S tb cell off steps col c st ∨
      ∃ calls, keccakJobAllocs calls ∧ StageStop { stageOf WitnessProve.code k 0 WitnessProve.code.length with disps := [⟨Kraken.label! proveSym, calls⟩] } ⟨c.m0, Kraken.label! proveSym⟩ st) ⟨c.m0, Kraken.label! proveSym⟩

/-- The call of `Witness::prove` (6334). -/
def keccakProveCall : Nat := callIndex execCode proveSym

theorem keccakProve_call : callsAt keccakProveCall proveSym = true := by decide +kernel

/-- **The state at the call of `Witness::prove`**, in the run of `prove_execution` entered at `mx`. `ToKeccakProve` says what it is. -/
def ReductionAt [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData)
    (v : LateVals) (r : E) (o : ProverAsm.Model.Orch.OutputClaim) (σ' : RtState) (T' : Nat) (pool' : BitVec 64) (wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (q : BitVec 64) (stack : List K) (bufs : ProverAsm.Statement.Whir.DataBufs) (zb : BitVec 64) (sp : Sponge) (bytes : List UInt8) (b : BitVec 64) (ptrs : List (BitVec 64)) (c : ProverX64V3Clmul.KeccakGkr.Prove.Call) (st : MachineState) : Prop :=
  st.pc = Kraken.label! proveSym ∧ retOf st.data = Host.addrOf (cd + (keccakProveCall + 1)) ∧
    DrawsRun x v r o sp bytes ∧
    LateHeld x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v σ' T' pool' wp' sc' own q stack bufs zb sp bytes 8 st.data ∧
    SlotsHeld own st.data.dmem (xf mx 296) b ptrs v.W.layout.stackLog (openingClaims x v r) ∧
    KeccakCall rt (S - 2944) tb cell offS (keccakSteps v.W) (keccakColumn v.W) c ∧ c.m0 = st.data ∧ c.σ = σ' ∧ (c.X.T = T' ∧ c.X.p = pool' ∧ c.X.wp = wp' ∧ c.X.tbs = sc'.tbs ∧ c.lines = sc'.lines) ∧
    c.output = toGkrOutputClaim o ∧ (c.sp = sp ∧ c.pf = v.ps.proof ++ bytes ∧ c.os = [] ∧ ∀ b ∈ c.h.blocks, b ∈ own) ∧
    reg st.data .rdi = xf mx 2640 ∧ reg st.data .rdx = xf mx 960 ∧ reg st.data .rsi = xf mx 480 ∧ reg st.data .r9 = xf mx 1712

/-- **C9.12:proveEntry, the call of the Keccak reduction**: from the entry of `prove_execution` to its call of `Witness::prove`, over `from_committed`.

At the call the callee's whole entry holds (`KeccakCall`), for the steps and the committed column of the witness. **The output claim is the one of the table claims** (`DrawsRun`), and the transcript is as at `ToKeccak`: nothing is
drawn or sent between. The opening's claims and the commitment are still held.

The ends are those of `ToKeccak`, with the allocations of `from_committed` and of its job. The call is made once. -/
def ToKeccakProve [Host] : Prop :=
  FromExecution execJobAllocsKeccak keccakProveCall fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦ ∃ v r o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c,
    ReductionAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx v r o σ' T' pool' wp' sc' own q stack bufs zb sp bytes b ptrs c st

/-! ## The return of `prove_execution` -/

/-- **`prove_execution` returned**, entered at `mx`: the registers that it keeps, the runtime, the pool, and what may have changed. No live block of the entry is gone but those that the call takes and the scratches' lines. `own`:
the result's blocks, which are live. This is `ExecKept` without the frame. -/
structure ExecBack [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock)
    (mx : MachineData) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = retOf mx
  rsp : rspOf st.data = rspOf mx + 8#64
  df : st.data.df = false
  saved : ∀ r, calleeSaved r = true → reg st.data r = reg mx r
  rt : RtAt rt σ' st.data.dmem
  live : ∀ b ∈ σ.live, 0 < b.2 → b ∉ ebl ++ kbl → b ∉ sc.blocks T → b ∈ σ'.live
  ready : PoolReady σ' T' pool' wp' cell sc' st.data.dmem
  tbs : sc'.tbs 0 = tb ∧ sc'.off = off
  samePool : cold = none → T' = T ∧ pool' = pool ∧ wp' = wp ∧ sc'.tbs = sc.tbs
  count : ∀ n, cold = some n → T' = n
  inTask : WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  tables : ProverAsm.Statement.Build.X64.GPowTablesAt σ' st.data.dmem ∧ ProverAsm.Contract.Layout.TablesBuilt st.data.dmem
  hole : HoleKept mx st.data
  mem : SameOutside mx.dmem st.data.dmem fun p ↦ scratch mx S p ∨ σ.own p ∨ (mx.dmem.get? p).isNone ∨ ReturnW σ tb (poolOf cold T pool wp sc) mx.dmem p ∨
    InRegions ((reg mx .rdi, 296) :: (reg mx .rdx, 296) :: (reg mx .rcx, 24) :: (ebl ++ kbl)) p
  own : OwnOk S mx σ' own

/-- **The result of `prove_execution` in its slot at `a`**: the specification's proof of the input, or, where it makes none, the error of a grind that found no nonce.

- a proof: the tag in word 0 is all ones, and words 1 to 3 are the `Vec` of its bytes, in a block of `own`;
- no proof: the tag is that of `GrindFailed`, and the call left no block. -/
def ProofResult (own : List (BitVec 64 × Nat)) (x : ProverAsm.Statement.Input) (a : BitVec 64) (d : DataMem) : Prop :=
  match x.proof with
  | some bytes => fieldOf d a 0 = 2 ^ 64 - 1 ∧ ∃ ptr cap, ProverAsm.Statement.Whir.VecBytesAt d (off a 8) ptr cap bytes ∧ (cap = 0 ∧ own = [] ∨ own = [(ptr, cap)])
  | none => fieldOf d a 0 = errTag 4 ∧ own = []

/-- The other proof does not fit: the slot has one result. -/
theorem proofResult_error {own : List (BitVec 64 × Nat)} {x : ProverAsm.Statement.Input} {a : BitVec 64} {d : DataMem} (h : ProofResult own x a d) (he : fieldOf d a 0 = errTag 4) : x.proof = none := by
  unfold ProofResult at h
  split at h
  · exact absurd (h.1.symm.trans he) (by decide)
  · assumption

/-- **The execution halts and its stack fits**, so no error of the input is left. -/
def Halts (x : ProverAsm.Statement.Input) : Prop := ∃ t W, x.execution = .ok t ∧ witness? x.prog x.input t = some W

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.keccakProve_call
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.proofResult_error
