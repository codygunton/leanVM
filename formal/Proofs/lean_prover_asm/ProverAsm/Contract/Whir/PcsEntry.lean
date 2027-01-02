module

public import ProverAsm.Contract.Whir.RecEntry
public import ProverAsm.Contract.Whir.PcsOpen
public import ProverAsm.Contract.Whir.RecImage
public import ProverAsm.Contract.Prove.ImageListsAll

/-!
# The entry of `pcs::open`, with what the opening's jobs read

`PcsEntry` is what a caller of `pcs::open` gives for the run from its entry to the opening's: the precondition `PcsOpenPre`, and `openRo`, the read-only data that `OpenPre` asks of `pcs::open`.
`openNeed` and `pcsNeed` are the stacks of the two functions over that of the recursive prover.

`Witness/PcsOpen.lean` has a state where it holds.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open ProverAsm.Contract.Prove.EntryImage (ImageOk LinkOk proveImageAll)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64

/-- The read-only data of the opening and its callees: the tables, what the jobs read (`openRo`), and the vtable of `grind`'s closure. -/
def openReadOnly [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions (openTables ++ calleeTables) ++ openRo ++ grindVtableRegions

/-- **The linked file and the threads, as the opening and its callees need them**, at the entry of `pcs::open`. `OpenImage` and `RecImage` ask it at the two calls further in, which write nothing of it.

- `link`: the objects of the file are aligned and apart as the linker places them;
- `ro`: the read-only data is off all that the runtime, a dispatch and the pool's threads use, off the call's stack and off the thread's `IN_TASK`;
- `high`: it is above address 8, where an empty `Vec` of words points;
- `heap`: it is in no live heap block;
- `state`: the vtable of `grind`'s closure is off the `ProverState`;
- `inTaskGot`, `inTaskOff`, `inTaskRo`: the thread's `IN_TASK` is no byte of a GOT slot, none that the pool's readiness reads, and none of the words that only the threads' code reads;
- `live`: the call's stack is off every live heap block. -/
structure PcsImage [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (ps : BitVec 64) (m : MachineData) : Prop where
  link : LinkOk proveImageAll
  ro : ImageOk openReadOnly S σ T pool wp tb cell sc m
  high : ∀ r ∈ openReadOnly, 8 ≤ r.1.toNat
  heap : ∀ q, InRegions openReadOnly q → ¬ InRegions σ.live q
  state : RegionsApart grindVtableRegions [(ps, proverStateBytes)]
  inTaskGot : GotApart (inTaskAt tb) 1
  inTaskOff : ¬ PoolReads pool wp T cell sc.tbs sc.off m.dmem (inTaskAt tb)
  inTaskRo : ¬ ThreadRo (inTaskAt tb)
  live : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- **The entry of `pcs::open`**: its precondition, and what the opening's jobs read and no code writes, as `OpenPre` asks it of `pcs::open` (`openRo`). The query counts' array is a region of the opening's
arguments, so it is apart from that data (`counts`). `safe` keeps the scratches off the stack by byte: a line of capacity `0` holds none, and its pointer is not stated. `backing`: the commitment has the plan that it was made with, which the recursive prover rebuilds rows from. `image`: the linked file and the threads. -/
structure PcsEntry [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m : MachineData) : Prop where
  pre : PcsOpenPre rt S σ T pool wp tb cell sc a m
  ro : RegionsRo σ m S (a.regions ++ a.owned ++ [a.oodBlock m.dmem] ++ a.psBufs.blocks) openRo
  counts : ∀ r ∈ openRo, Apart r.1 r.2 a.queryArray.1 a.queryArray.2
  consts : TablesAt m S openJobTables ∧ ∀ j ∈ openJumps, JumpTab m.dmem j.1 j.2.length fun i ↦ j.2.getD i ""
  tls : TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)
  safe : RodataSafe σ pool wp T m.dmem openRo ∧ ScratchPre T sc openRo ∧ ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p
  once : ClaimOnceVtableAt m.dmem ∧ OnceErrnoSlot S m
  links : ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked
  backing : Deployment.C4.Target.DataBacking m.dmem a.committed T a.μ a.ρ a.stack
  image : PcsImage S σ T pool wp tb cell sc a.ps m

/-- The opening's stack, `S0` for the library: its frame and the return address over the recursive prover's. -/
def openNeed (S0 : Nat) : Nat := openStack (recStack S0)

/-- The stack of `pcs::open`. -/
def pcsNeed (S0 : Nat) : Nat := pcsOpenStack (openNeed S0)

end ProverAsm.Contract.Whir

end
