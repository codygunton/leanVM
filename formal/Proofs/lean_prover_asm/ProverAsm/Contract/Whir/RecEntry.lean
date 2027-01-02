module

public import ProverAsm.Contract.Whir.X64
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Model.Whir.StackOpen.OpenEq
public import ProverAsm.Model.Whir.StackOpen.SpecWeight
public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverAsm.Commit.X64.Rows.Backing

/-!
# The entry of the recursive prover

`RecEntry` is what a caller of `recursive_prover_with_prepared_basis` gives for the run from its entry: the precondition `RecPre`; what the jobs of the call read and no code writes
(`RecJobs`); and the basis as the opening builds it, for the weight table `W`. The rows of the recursive prover start at it.

`Witness/WhirPre.lean` has a state where all of it holds.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Model.Whir.Recursive (LevelState)

/-- The bytes of the frame: six pushes and 7768 bytes. In the body RSP is this much below the entry's. -/
abbrev recFrame : Nat := 7816

/-- The stack that the recursive prover needs, `S0` for the library: its frame, a return address, and `transform`, the deepest of its callees and its pool jobs (`rec_jobs_fit`). -/
def recStack (S0 : Nat) : Nat := recFrame + 8 + ProverAsm.Commit.X64.Keep.transformStack S0

/-- What the jobs read and no code writes, besides the tables of `CalleesPre`: their jump tables, the `tls_index`es of `IN_TASK`, `SCRATCH` and `WORKER_ID`, the slot of the claim's `Once`
vtable, the GOT slot of `__errno_location`, and the jobs' vtables. (`openRo` without what only the opening reads.) -/
def recRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  jumpRegions openJumps ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
    [claimOnceSlot, (gotAddr "__errno_location", 8)] ++
    vtableRegions (dispatchVtables (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables))

/-- **What the jobs of the recursive prover need besides `RecPre`**, as `OpenPre` gives it: the jump tables, the `tls_index`es of `SCRATCH` and `WORKER_ID`, the `Once` vtable's slot and the
GOT slot of `__errno_location`, which a claim's `Once::call` reads, all read-only data off what the run writes, the scratches off the stack (by byte: a line of capacity `0` holds none, and its pointer is not stated), and the thread's destructor function. -/
def RecJobs [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : RecArgs) (m : MachineData) : Prop :=
  RegionsRo σ m S (a.regions ++ a.owned ++ a.psBufs.blocks) recRo ∧ RodataSafe σ pool wp T m.dmem recRo ∧ ScratchPre T sc recRo ∧ (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    (∀ j ∈ openJumps, JumpTab m.dmem j.1 j.2.length fun i ↦ j.2.getD i "") ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
    ClaimOnceVtableAt m.dmem ∧ OnceErrnoSlot S m ∧ ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked

/-- The heap blocks that the stack and the `ProverData` hold at `d`, each with its capacity in bytes, those of a positive capacity: `OpenArgs.taken`, for the arguments of this call. -/
def RecArgs.taken (a : RecArgs) (d : DataMem) : List (BitVec 64 × Nat) :=
  ([(a.stackBuf, 8 * wordOf d a.stackVec 8), (a.dataBufs.ev, 8 * wordOf d (off a.data 72) 8), (a.dataBufs.tb, tableBytes * wordOf d (off a.data 96) 8),
    (a.dataBufs.nodes, 32 * wordOf d (off a.data 120) 8)] ++
    (if wordOf d a.data 8 = 2 then [] else [(BitVec.ofNat 64 (wordOf d (off a.data 56) 8), 8 * wordOf d (off a.data 48) 8)])).filter fun b ↦ 0 < b.2

/-- **A codeword that keeps its words before the deep layers (tag 1) keeps a whole number of sub-blocks**: the `Codeword` at `p`, of `2 ^ N` rows of `words` words. Without this a claim's slice may end inside a
sub-block, and the code panics. -/
def SubBlocks (d : DataMem) (p : BitVec 64) (N words : Nat) : Prop :=
  UsizeAt d p 1 → ∀ deep, UsizeAt d (off p 32) deep → words * 2 ^ (N - deep) ≤ 2 ^ 55 ∧ ∃ e, N - deep ≤ e ∧ wordOf d (off p 64) 8 = words * 2 ^ e

/-- **The call's entry**: the precondition, what the jobs read, and the basis the opening's (`BasisOf`) for the weight table `W`. `BasisOf` gives the shape of the terms, by which the jobs'
bounds checks hold: `low_vars = 10` as `16 ≤ μ`, the sizes of `gamma`, of the patterns' and of the rings' tables. `taken`: the call frees the stack's and the commitment's blocks. `arg`: nothing that the call
writes is on the word of its stack argument, which is in the caller's frame. `sub`: the stack's codeword keeps whole sub-blocks. `few`: the vectors of openings
and of proof bytes that the call grows are far below the size at which a doubled layout overflows, which is a panic and no refused allocation; and the threads are so few that no block for each thread overflows. `takenApart`: the taken buffers are at different addresses, so the call frees none twice. `backing`: the commitment has the plan that it was made with, from which `rows` rebuilds the rows of the first level. `dataMap`: the
`ProverData` is data memory, all of it: the call copies each of its words, also those of which `ProverDataAt` says nothing where the codeword keeps nothing. -/
structure RecEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m : MachineData) : Prop where
  pre : RecPre rt S σ T pool wp tb cell sc a m
  jobs : RecJobs S σ T pool wp sc a m
  weight : W.size = 2 ^ a.μ ∧ a.B.Represents a.μ W
  basis : ∃ (layout : Layout) (point : List E) (rest : List ClaimDesc), ProverAsm.Model.Whir.StackOpen.BasisOf a.stack.toArray a.μ layout point rest a.B ∧
    point.length = (layout.placement qkeccak).variableCount ∧ point.length ≤ a.μ
  queries : ∀ level ∈ a.levels, 0 < level.queries
  taken : ∀ b ∈ a.taken m.dmem, b ∈ a.owned
  arg : NoWrap (off (rspOf m) 8) 8 ∧ GotApart (off (rspOf m) 8) 8 ∧ ∀ q, InRange (off (rspOf m) 8) 8 q → ¬ σ.own q ∧
    ¬ InRegions (sc.regions T ++ a.regions ++ a.owned ++ a.psBufs.blocks) q ∧ ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) ∧
    q ≠ tb + addrOf inTaskDtpoffLabel
  sub : SubBlocks m.dmem a.data (a.μ - 6 + a.ρ) (ProverAsm.Model.Merkle.rowWordsOf a.nLanes)
  few : a.openings.length < 2 ^ 50 ∧ a.proof.length < 2 ^ 60 ∧ FewThreads T
  takenApart : ((a.taken m.dmem).map (·.1)).Nodup
  backing : Deployment.C4.Target.DataBacking m.dmem a.data T a.μ a.ρ a.stack
  dataMap : Mapped m.dmem a.data proverDataBytes

/-- **The sizes of the basis's terms**, as the jobs of `Terms::project` and of the lifted basis ask them: a block has `2 ^ 10` words, a pattern's tables and the one ring's have the size of a block or of the blocks of a
lane, each claim has its `gamma` and its range, there is a claim, and no size overflows. -/
structure TermsShape (μ : Nat) (T : ProverAsm.Model.Whir.StackOpen.Terms) : Prop where
  low : T.lowVars = 10
  lane : T.laneVars = μ - 6
  pats : 0 < T.patterns.length
  pat : ∀ q ∈ T.patterns, q.low.size = 1024 ∧ q.active.size = T.nBlocks ∧ ∀ c ∈ q.claims, c < T.ranges.length
  gamma : T.gamma.size = T.ranges.length * T.nBlocks
  ring : ∃ r, T.rings = [r] ∧ r.fold.size = 1024 ∧ r.eHi.size = T.nBlocks ∧ r.first = T.ranges.length
  small : T.nBlocks * T.patterns.length < 2 ^ 58 ∧ T.ranges.length < 2 ^ 58

/-- **What the two jobs on the basis need besides `RecEntry`**: `TermsShape`, and a ring claim whose point has at least ten coordinates and whose block starts at a multiple of its size. The opening's stretch before the call
gives it. The state of `Witness/WhirPre.lean` has no claim and a ring with an empty point, so it is no example of this. -/
def RecShape (a : RecArgs) : Prop :=
  TermsShape a.μ a.B.terms ∧ ∃ (layout : Layout) (point : List E) (rest : List ClaimDesc), ProverAsm.Model.Whir.StackOpen.BasisOf a.stack.toArray a.μ layout point rest a.B ∧ 10 ≤ point.length ∧
    2 ^ point.length ∣ ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout

end ProverAsm.Contract.Whir

end
