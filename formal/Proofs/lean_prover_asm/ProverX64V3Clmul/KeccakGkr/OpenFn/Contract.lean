module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Model.KeccakGkr.Stage.OpenAt
public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Prove.HoldCommit
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Runtime.DispatchRt
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2
import ProverAsm.Heavy

/-!
# `open::open`: its call, its contract, its ends (x86-64)

- `OCall`: a call of `open`: the runtime, the stack, the shape, the committed column, the claim, the moved arguments, the transcript, the entry state;
- `OCall.input`: the specification's data of this opening;
- `OEntry`: the entry: `OpenKPre` and `OpenImage`, and the facts that the code needs besides;
- `OpenRefused`: the one failure of a run: a refused allocation, named by its call;
- `OpenAbortSpec`: the contract for the callers: `open` returns with `OpenKPost`, or the run is at the handler of a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier (PsHeap psSize Region InRegions)
open ProverAsm.Statement.Commit.X64 (PoolReady Scratches)
open ProverAsm.Contract.Prove.Cut (allocsOf stageOf NamesAllocs)
open ProverAsm.Contract.Prove.EntryImage (LinkOk FixedByte proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput InstanceAt)
open ProverX64V3Clmul.KeccakGkr.Prove (OpenKPre OpenKPost OpenImage OpenMoved openSym claimBlocks)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (KeccakClaim)

@[expose] public section

/-! ## The call -/

/-- **A call of `open`** on `2^(P + 4)` steps, entered at `m0` with `N` bytes of stack: the runtime and its state, the dispatch's parameters and lines, the read bytes `Rd`, the committed column, the claim with its
two blocks, the weights `cW` and `bW` of the two claims at the instance point, the moved arguments, the addresses on the stack (the claim, `eq`, the `AtInstance`), the transcript. -/
structure OCall where
  rt : Runtime
  N : Nat
  σ : RtState
  X : Disp
  lines : Nat → BitVec 64 × Nat
  Rd : BitVec 64 → Prop
  P : Nat
  col : Array K
  cl : KeccakClaim
  cW : Nat → Nat → E
  bW : Nat → Nat → E
  pb : BitVec 64 × Nat
  wb : BitVec 64 × Nat
  mv : OpenMoved
  ca : BitVec 64
  ea : BitVec 64
  ia : BitVec 64
  sp : Sponge
  pf : List UInt8
  os : List (List UInt8)
  h : PsHeap
  m0 : MachineData

namespace OCall

variable (c : OCall)

/-- The variables of the steps. -/
abbrev nv : Nat := c.P + 4

/-- The steps. -/
abbrev n : Nat := 2 ^ c.nv

/-- The shape: `2^(P + 4)` steps, a committed state every `12` rounds. -/
def shape : ProverAsm.Model.KeccakGkr.Shape := ⟨c.P + 4, 12⟩

/-- **The specification's data of this opening.** -/
def input : OpenInput := ⟨fun i ↦ c.col.getD i 0, c.P, c.cl, c.mv.eq, c.cW, c.bW⟩

/-- The result's address (RDI). -/
abbrev out : BitVec 64 := reg c.m0 .rdi

/-- The transcript's address (RSI). -/
abbrev ps : BitVec 64 := reg c.m0 .rsi

/-- The column's address (R8). -/
abbrev colP : BitVec 64 := reg c.m0 .r8

/-- The three words on the stack above the return address: the addresses of the claim, of `eq` and of the `AtInstance`. -/
abbrev argP : BitVec 64 := rspOf c.m0 + 8#64

/-- The objects that the call is given and does not take: the result, the claim with its blocks, the headers of `eq` and of the `AtInstance`. -/
def objs : List Region := (c.out, 48) :: (c.ca, 456) :: (c.ea, 24) :: (c.ia, 72) :: claimBlocks c.pb c.wb

/-- The regions that `OpenKPre` names. -/
def rs : List Region := (c.out, 48) :: (c.ca, 456) :: (c.ea, 24) :: (c.ia, 72) :: claimBlocks c.pb c.wb ++ c.mv.taken

/-- The workers' scratches. -/
def sc : Scratches := ⟨c.X.tbs, c.X.off, c.lines⟩

end OCall

/-! ## The entry -/

/-- **What the code needs besides `OpenKPre` and `OpenImage`.** Each fact and who gives it:

- `link`: the file's objects are where its link puts them, by which the constants are aligned. The call's image;
- `index`, `threads`: each `tls_index` of the file has the offset `0`, and no word of a thread is one that the program only reads, so the jobs' claims read the file as it is linked. The call's image;
- `steps`: at least `2^9` steps. The shape of the table;
- `column`: the column has the `64` slots, so no slice of it is out of range;
- `point`, `weights`, `mu`: the claim's shape. The last layer;
- `eq`: the equality table has an entry for each step;
- `inst`: the sums and the two tables of weights at the instance point are the specification's. `AtInstance::new` (`instanceAt_new`);
- `proof`: the proof so far is short, by which no buffer of it has too large a size;
- `room`: the stack for the frame and the C library;
- `ready`, `inTask`: the pool is set up, with one thread too, and `IN_TASK` is the thread's;
- `argsTop`, `args`: the three words of the arguments on the stack, below the end of the address space, which the code reads again after its dispatches, are in no memory that the call or a dispatch may write, and none of the linked file's or of its GOT. The caller's frame. -/
structure OpenFacts [Kraken.Labels] (c : OCall) : Prop where
  link : LinkOk proveImageAll
  index : ∀ l ∈ proveImageAll.tls, WordAt c.m0.dmem (addrOf l + 8#64) 8 0
  threads : ∀ i < c.X.T, ∀ q, TlsByte c.sc i q → ¬FixedByte q
  steps : 5 ≤ c.P
  column : c.col.size = 64 * c.n
  point : c.cl.point.length = c.P + 1
  weights : c.cl.weights.length = 1600
  mu : c.cl.mu.length = 16
  eq : c.mv.eq.size = c.n
  inst : InstanceAt c.input c.mv.ai
  proof : c.pf.length < 2 ^ 32
  room : 8520 ≤ c.N
  ready : PoolReady c.σ c.X.T c.X.p c.X.wp c.X.cell c.sc c.m0.dmem
  inTask : c.X.it = c.X.tbs 0 + addrOf inTaskDtpoffLabel
  argsTop : (rspOf c.m0).toNat + 32 ≤ 2 ^ 64
  args : ∀ p, InRange c.argP 24 p → ¬c.σ.own p ∧ ¬InRegions c.rs p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.X.Shared c.lines c.m0.dmem p ∧ GotApart p 1 ∧ ¬InRegions proveImageAll.fixed p

/-- **The entry of a call.** -/
structure OEntry [Kraken.Labels] (c : OCall) : Prop where
  pre : OpenKPre c.rt c.N c.σ c.X c.lines c.Rd c.shape c.col c.cl c.pb c.wb c.mv c.ca c.ea c.ia c.sp c.pf c.os c.h c.m0
  image : OpenImage c.σ c.X c.lines c.N c.pb c.wb c.mv c.ca c.ea c.ia c.h c.m0
  facts : OpenFacts c

/-! ## The ends -/

/-- `open`'s code. -/
abbrev openCode : List Directive := OpenOpen.code

/-- The functions that allocate in a job of `open`: the folds' tables, with `BitFold::new` and the vector's growth that they call, and the slots' slices. -/
def openJobCodes : List (List Directive) :=
  [OpenStepSumsClosure0.code, ProverX64V3Clmul.Field.BitFoldNew.code, ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code, SlotSlicesClosure0Closure1.code]

/-- The allocations of these jobs, each code at its place. -/
def openJobAllocs [Host] (calls : List LibSite) : Prop := ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) openJobCodes ks ∧
  calls = (List.zip openJobCodes ks).flatMap fun (F, k) ↦ allocsOf F k 0 F.length

/-- **The one failure of a run from `s0`**: a refused allocation of the function, of a function that it calls, or of a claim of a dispatch. No panic is among them. -/
def OpenRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  StageStop (stageOf openCode k 0 openCode.length) s0 st ∨ ∃ calls, openJobAllocs calls ∧ ClaimNull calls st

/-! ## The contract -/

/-- **`open`'s contract for its callers**, with `N` bytes of stack: from `OEntry` the run returns with `OpenKPost`, or it is at the handler of a refused allocation. -/
def OpenAbortSpec [Host] (rt : Runtime) (N : Nat) (X : Disp) : Prop :=
  ∀ c : OCall, c.rt = rt → c.N = N → c.X = X → OEntry c → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      OpenKPost c.rt c.N c.σ c.X c.lines c.shape c.col c.cl c.mv c.sp c.pf c.os c.h c.m0 st.data) ∨ AllocAbort st) ⟨c.m0, Kraken.label! openSym⟩

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
