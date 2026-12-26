module

public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.GPowersSite
public import ProverAsm.Runtime.PoolFresh

/-!
# The environment `cpu::prove_execution` runs in (`ProveEnv`)

`prove_execution`'s fragments and callees (lane A's `LayoutOfFragSpec`, `BuildSpec`, `CommitSpec`,
`OodSpec`, `BalanceSpec`, `TableSpec`, `OpenSpec`, …) each ask, beside their arguments and the
frame, for the same environment: the pool, the thread-local words, the read-only data
they and their callees read, and the statics none of the runtime's. `ProveEnv` is the conjunction of
those clauses, as the fragments' preconditions state them (`PoolReady`, `TablesAt`, `VtablesAt`,
`RcAt`, `GPowTablesAt`, `RodataSafe`, `TlsIndexAt`, the `IN_TASK` word, `HoleUnmapped`), over the
union of their table and vtable lists. It is never restated: each fragment's clause follows from
`ProveEnv` at the fragment's start by picking its sublist.

It has two parts: `ProveFrame`, the read-only data and the stack-relative facts (the caller's at each
call), and `ProveState`, the runtime's (the pool, `IN_TASK`, `TABLES`, ownership, the hole).
`ExecuteOncePre` (which dispatches as well, `Contract/Prove/ExecuteOnce.lean`) takes `ProveFrame` and `ProveState`
(or `ProveStateUninit`, the pool, and on a process's first call `TOPOLOGY`, not yet set up). The bytes both read
(`EnvReads`) are off the call's stack and its written objects (`EnvApart`), and a call's post reads only what was
read or the runtime's at its entry (`EnvGrown`), so the caller's own writes keep the environment. The caller (the
end theorem) discharges it from `EntryPre`'s statics (decision 13).

The per-call apartness of a fragment's regions from these statics (`RegionsApart`, `ScratchPre`, the
second half of `PanicFree`) is not here: it follows from `StaticsApart` and the fragment's regions
being frame bytes or heap blocks.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

@[expose] public section

/-- The read-only tables of `prove_execution`'s fragments and their callees: the build's
(`BuildPre`), the commitment's and its sample's (`CommitPre`, `OodPre`), the bus's and the table
sumcheck's (`BalancePre`, `TablePre`), the opening's (`OpenPre`'s `CalleesPre`). -/
def proveTables [Kraken.Labels] : List (Label × List UInt8) :=
  buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
    keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables ++ commitTables ++ oodTables ++
    ProverAsm.Statement.Bus.balanceRodata ++ ProverAsm.Statement.Bus.tableRodata ++
    ProverAsm.Statement.Whir.X64.openTables ++ ProverAsm.Statement.Whir.X64.calleeTables

/-- The vtables of the jobs `prove_execution`'s fragments publish and of the closures they call,
`(vtable, call slot's target)`. -/
def proveVtables [Kraken.Labels] : List (Label × Label) :=
  buildJobVtables ++ tableFillVtables ++ commitVtables ++ transformVtables ++ mleEvalVtables ++ fillEqVtables ++
    ProverAsm.Statement.Bus.X64.balanceVtables ++ ProverAsm.Statement.Bus.X64.gkrVtables ++ ProverAsm.Statement.Bus.X64.tableVtables ++
    ProverAsm.Statement.Whir.X64.openVtables ++ ProverAsm.Statement.Whir.X64.whirVtables ++ rowsVtables

/-- **The loaded image's read-only part**: `imageRegions` without the statics, so the `tls_index`es, the read-only and
the relocated tables. The jump tables, the slice tables and `SCRATCH`'s `tls_index` are here. No code writes it. -/
def imageRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions (ProverAsm.Statement.X64.tlsIndexSyms.map addrOf) ++
    tableRegions ProverAsm.Statement.X64.proverRodata ++
    ProverAsm.Statement.X64.relroRegions ProverAsm.Statement.X64.proverRelro

/-- The read-only data none of the runtime's or the pool's (`RodataSafe`): the tables, the vtables, the
dyn `Table` vtables, `TABLES`' initializer's, the Merkle builder's flags' `Once` closure's, the grind's, the panic counter, the round constants,
`g_powers`' constant, the thread-local indices, and the image's whole read-only part (`imageRo`), so that a fact about
any of its bytes holds again after a call that keeps `proveRo`. -/
def proveRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions proveTables ++ vtableRegions (dispatchVtables proveVtables) ++
    vtableRegions ([arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel].map
      (·, 56)) ++
    [(addrOf gPowInitVtableLabel, 40), (addrOf claimOnceVtableLabel, 40), (addrOf TranscriptTier.grindVtableLabel, 48),
      (TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)] ++ ProverAsm.Statement.Bus.X64.busShared ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ imageRo

/-- **The read-only part of `prove_execution`'s environment**, at `m` with `S` bytes of stack below RSP:
RSP `8` modulo `16` (a function's entry); the thread-local indices of `IN_TASK` and `WORKER_ID`; the
read-only data (`TablesAt`, off the stack), the vtables' call slots, the round constants, `g_powers`'
constant (16-aligned); `TABLES` and the panic counter off the stack. Memory no code writes, and the
stack: the caller's at each call. -/
def ProveFrame [Kraken.Labels] (S : Nat) (m : MachineData) : Prop :=
  (rspOf m).toNat % 16 = 8 ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
    TablesAt m S proveTables ∧ VtablesAt m.dmem proveVtables ∧ TableVtablesAt m.dmem ∧ GPowInitVtableAt m.dmem ∧
    ClaimOnceVtableAt m.dmem ∧
    VtableSlotAt m.dmem (addrOf TranscriptTier.grindVtableLabel) vtableCall
      (Kraken.label! TranscriptTier.grindClaimSym) ∧
    TranscriptTier.RcAt m.dmem ∧ WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧
    (addrOf gPowersConst).toNat % 16 = 0 ∧ OffStack m S (addrOf gPowTablesLabel) 56 ∧
    OffStack m S TranscriptTier.panicCountAddr 8

/-- **The bytes `ProveState` reads**: the pool's (`PoolReads`: its memory, `TOPOLOGY`, `POOL`, `WORKER_ID`, the panic
counter, the workers' `SCRATCH` cells), `IN_TASK`, `TABLES`' 56 bytes and its buffers, the read-only data. -/
def ProveStateReads [Kraken.Labels] (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  PoolReads pool wp T cell sc.tbs sc.off d q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
    InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q ∨ InRegions proveRo q

/-- **`TOPOLOGY` as the image holds it**: its `Once` word is `3` (`INCOMPLETE`), so the first dispatch
initializes it. -/
def TopologyFresh [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d (addrOf topologyLabel + 16#64) 4 3

/-- **The bytes `ProveStateUninit` reads, or the setups write**: `TOPOLOGY`'s 24, `POOL`'s 16, the panic
counter, the dispatcher's `WORKER_ID` (at `cell`), `IN_TASK`, `SCRATCH` cell and its line, `TABLES`' 56 bytes
and its buffers, the read-only data. -/
def ProveUninitReads [Kraken.Labels] (cell tb : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf poolLabel) 16 q ∨
    InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange cell 8 q ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRegions (sc.regions 1) q ∨
    InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q ∨ InRegions proveRo q

/-- **The bytes the environment reads** in `d`, with the pool ready or not: `ProveStateReads` and
`ProveUninitReads` (the read-only data `ProveFrame` reads, `proveRo`, among them). -/
def EnvReads [Kraken.Labels] (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (d : DataMem)
    (q : BitVec 64) : Prop :=
  ProveStateReads T pool wp cell tb sc d q ∨ ProveUninitReads cell tb sc d q

/-- **The runtime part of `prove_execution`'s environment**, at `m`, the runtime at `σ`: the pool ready
with `T` workers and the scratches `sc` (`PoolReady`), worker `0`'s block of thread-local storage at `tb`,
its `IN_TASK` clear; `TABLES` built or not; the read-only data, the panic counter and `TABLES` none of
the runtime's or the pool's (`RodataSafe`), each apart from every live block; no byte of the hole data
memory (`HoleUnmapped`, decision 11); every byte the environment reads data memory (`EnvReads`, `POOL`'s
16 bytes among them). A callee that dispatches re-establishes it at the state it leaves, with the
scratches' new lines. -/
def ProveState [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m : MachineData) : Prop :=
  sc.tbs 0 = tb ∧ PoolReady σ T pool wp cell sc m.dmem ∧ WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    GPowTablesAt σ m.dmem ∧ RodataSafe σ pool wp T m.dmem proveRo ∧
    (∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2) ∧ HoleUnmapped m.dmem ∧
    ∀ q, EnvReads T pool wp cell tb sc m.dmem q → (m.dmem.get? q).isSome

/-- **`ProveState` before the pool's setup**: `POOL` not set up (`PoolFresh`, which holds what `PoolReady` needs of
the dispatcher after the setup); `TOPOLOGY` with `T` threads, or as the image holds it (`TopologyFresh`: before the
process's first dispatch, `T` then names nothing); its 24 bytes not wrapping and apart from the GOT slots, as its setup
asks. No pool is named: `PoolReady`'s `pool`, `wp` and the other workers' scratches are the setup's. The bytes are off
a call's stack by the call's `EnvApart` or `PoolEnv.Off`. A run that dispatches at most one task at a time, or on one
thread, leaves this state. `T < 2 ^ 64` is open, as in `PoolState`. -/
def ProveStateUninit [Kraken.Labels] (σ : RtState) (T : Nat) (cell tb : BitVec 64) (sc : Scratches)
    (m : MachineData) : Prop :=
  sc.tbs 0 = tb ∧ ((TopologyAt T m.dmem ∧ T < 2 ^ 64) ∨ TopologyFresh m.dmem) ∧ PoolFresh σ cell sc m.dmem ∧
    NoWrap (addrOf topologyLabel) 24 ∧ GotApart (addrOf topologyLabel) 24 ∧
    WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ m.dmem ∧
    (∀ r ∈ proveRo, Mapped m.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2) ∧ HoleUnmapped m.dmem ∧
    ∀ q, ProveUninitReads cell tb sc m.dmem q → (m.dmem.get? q).isSome

/-! ## std's statics -/

/-- **std's statics that the two setups write** (`topoStatics`, `spawnStatics`), the dispatcher's block of thread-local
storage at `tb`. -/
def setupStatics [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) := topoStatics tb ++ spawnStatics tb

/-- **The statics whose values every call finds and leaves valid**, the pool set up or not: `ENV_LOCK`, which each
lookup of `DBG_PROF` takes, and `getrandom`'s three. -/
def stdHeldRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf envLockLabel, 12), (addrOf hrkAvail, 1), (addrOf hrkInsecure, 1), (addrOf hrkDevice, 8)]

/-- **std's statics between two uses**, the runtime at `σ`: `ENV_LOCK` free and `getrandom`'s statics valid
(`RandomStatics`); each data memory that does not wrap around, apart from the GOT slots, none of the runtime's. Producer
at the entry: `StaticsOk`; at the setups' returns: `StdUsable` and `RandomStatics` in their posts. -/
def StdHeld [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  WordAt d (addrOf envLockLabel) 4 0 ∧ RandomStatics d ∧
    ∀ r ∈ stdHeldRegions, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
      ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- The `tls_index`es whose offset word the setups and a worker's start read. -/
def setupTlsIndexes : List Label :=
  [keysTlsIndexLabel, spawnHooksTlsIndexLabel, currentTlsIndexLabel, workerIdTlsIndexLabel]

/-- **The loaded image as the two setups read it**, the runtime at `σ`: the setups' GOT slots (`setupSlotRegions`) and
the image's read-only part (`imageRo`) data memory that does not wrap around, apart from the runtime's GOT slots and
none of the runtime's; the image's sections apart; the tables' bytes (`ImageData`) and the slots' words (`SetupSlots`);
and the offset words of the setups' `tls_index`es `0`. The setups' image clauses (`OnceVtable`, `RandomInit`,
`TopoImage`, `PoolInitSep`, `SpawnHooksIndex`, `PoolSlots`, `PoolImage`, `WorkerImage`) follow, with the stack off these
regions (`PoolEnv.Off`) and the link's facts on addresses alone. Producer at the entry: `EntryImg`, `ImageData`,
`SetupSlots`; OPEN there: the four offset words (`LoaderTls`). -/
def SetupImage [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  (∀ r ∈ ProverAsm.Statement.X64.setupSlotRegions ++ imageRo, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
    ProverAsm.Statement.X64.ImageSectionsApart ∧
    (∀ m : MachineData, m.dmem = d → ProverAsm.Statement.X64.ImageData m ∧ ProverAsm.Statement.X64.SetupSlots m) ∧
    ∀ l ∈ setupTlsIndexes, WordAt d (addrOf l + 8#64) 8 0

/-- **What the two setups ask beside `ProveStateUninit`** (`TopologyInitSpec`, `PoolInitSpec`), without the clauses on
the stack, which the call's `PoolEnv.Off` gives: std's statics usable (`StdUsable`); the statics they write data memory
that does not wrap around, apart from the GOT slots, none of the runtime's, off all that the state reads
(`ProveUninitReads`) and off the setups' GOT slots, each setup's pairwise apart, `TOPOLOGY`'s also from the statics
whose values it keeps (`topoKeptStatics`); the loaded image (`SetupImage`); no pool worker created yet; and the
dispatcher's `WORKER_ID` off the statics that a worker's start writes. -/
def SetupReady [Kraken.Labels] (σ : RtState) (cell tb : BitVec 64) (sc : Scratches) (d : DataMem) : Prop :=
  StdUsable tb d ∧
    (∀ r ∈ setupStatics tb, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
      ∀ p, InRange r.1 r.2 p → ¬ σ.own p ∧ ¬ ProveUninitReads cell tb sc d p ∧
        ¬ InRegions ProverAsm.Statement.X64.setupSlotRegions p) ∧
    (topoStatics tb ++ topoKeptStatics tb).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    (spawnStatics tb).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧ SetupImage σ d ∧
    (∀ i, 0 < i → σ.tls i = 0) ∧ ∀ q, InRange cell 8 q → ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q

/-- **The environment apart from a call's writes**: every byte it reads in `d` (`EnvReads`) is none
of the runtime's at `σ`, off the `S` bytes of stack below `m`'s RSP and the return address, and off
the call's written objects `rs`, so the runtime's, the call's and its callees' stack writes and its
writes to `rs` keep it. -/
def EnvApart [Kraken.Labels] (S : Nat) (rs : List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, EnvReads T pool wp cell tb sc d q → ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions rs q

/-- **The environment a call leaves reads only what it read or what was the runtime's**: a byte
the environment reads at the return `d'` (`EnvReads`, the pool and `TABLES` perhaps set up since)
is none of the runtime's at `σ'`, and was read at the entry `m`, the runtime's at `σ`, or not data
memory. A post that states it re-establishes `EnvApart` for any stack and objects that were data
memory and not the runtime's at the entry. -/
def EnvGrown [Kraken.Labels] (σ σ' : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m : MachineData) (d' : DataMem) : Prop :=
  ∀ q, EnvReads T pool wp cell tb sc d' q → ¬ σ'.own q ∧
    (EnvReads T pool wp cell tb sc m.dmem q ∨ σ.own q ∨ (m.dmem.get? q).isNone)

/-- **`prove_execution`'s environment** at its entry `m`, the call writing the objects `rs`:
`ProveFrame` and `ProveState`, the bytes they read none of the runtime's and off the `S` bytes of
stack below RSP, the return address and `rs` (`EnvApart`). -/
def ProveEnv [Kraken.Labels] (S : Nat) (rs : List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (m : MachineData) : Prop :=
  ProveFrame S m ∧ ProveState σ T pool wp cell tb sc m ∧ EnvApart S rs σ T pool wp cell tb sc m m.dmem

end

end ProverAsm.Contract.Prove
