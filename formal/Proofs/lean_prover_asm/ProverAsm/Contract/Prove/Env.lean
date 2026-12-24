module

public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import ProverAsm.Runtime.GPowersSite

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

`ProveExecutionPre` and `ExecuteWithPre` (which dispatches as well) take it; `ExecuteWithPostM` and
`ProveExecutionPostM` re-establish it at the runtime state they leave. The caller (the end theorem)
discharges it from `EntryPre`'s statics (decision 13).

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

/-- The read-only data none of the runtime's or the pool's (`RodataSafe`): the tables, the vtables, the
dyn `Table` vtables, `TABLES`' initializer's, the grind's, the panic counter, the round constants,
`g_powers`' constant, the thread-local indices. -/
def proveRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions proveTables ++ vtableRegions (dispatchVtables proveVtables) ++
    vtableRegions ([arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel].map
      (·, 56)) ++
    [(addrOf gPowInitVtableLabel, 40), (addrOf TranscriptTier.grindVtableLabel, 48),
      (TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)] ++ ProverAsm.Statement.Bus.X64.busShared ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- **`prove_execution`'s environment** at `m`, the runtime at `σ`, with `S` bytes of stack: RSP `8`
modulo `16` (a function's entry); the pool ready with `T` workers and the scratches `sc`, worker `0`'s
block of thread-local storage at `tb`; `IN_TASK` clear and the thread-local indices of `IN_TASK` and
`WORKER_ID`; the read-only data (`TablesAt`, off the stack), the vtables' call slots, the round
constants, `g_powers`' constant (16-aligned), `TABLES` built or not; none of it, the panic counter
and `TABLES` the runtime's or the pool's (`RodataSafe`), the counter off the stack; each of them
apart from every live block (`StaticsApart`); no byte of the hole data memory (`HoleUnmapped`,
decision 11). -/
def ProveEnv [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m : MachineData) : Prop :=
  (rspOf m).toNat % 16 = 8 ∧ sc.tbs 0 = tb ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧
    TablesAt m S proveTables ∧ VtablesAt m.dmem proveVtables ∧ TableVtablesAt m.dmem ∧ GPowInitVtableAt m.dmem ∧
    ClaimOnceVtableAt m.dmem ∧
    VtableSlotAt m.dmem (addrOf TranscriptTier.grindVtableLabel) vtableCall
      (Kraken.label! TranscriptTier.grindClaimSym) ∧
    TranscriptTier.RcAt m.dmem ∧ WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧
    (addrOf gPowersConst).toNat % 16 = 0 ∧ GPowTablesAt σ m.dmem ∧ OffStack m S (addrOf gPowTablesLabel) 56 ∧
    OffStack m S TranscriptTier.panicCountAddr 8 ∧ RodataSafe σ pool wp T m.dmem proveRo ∧
    (∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2) ∧ HoleUnmapped m.dmem

end

end ProverAsm.Contract.Prove
