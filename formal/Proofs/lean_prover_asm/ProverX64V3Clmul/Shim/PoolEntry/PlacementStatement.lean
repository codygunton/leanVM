module

public import ProverX64V3Clmul.Shim.P04.EntryStatement
public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Runtime.DispatchRt

/-!
# Where a pool is, the statement

`PoolPlacement` is what a caller needs of a pool's memory beyond `PoolReady`: the workers' scratches, `TABLES` and its
buffers are apart from what a dispatch reads and the threads use. `P05FreshPlacement` is for the pool that the setup has
just made, `P05PreservePlacement` for a pool after a dispatch that does not move `TABLES`.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The facts on a pool's addresses that `PoolReady` does not state: no scratch, and not `TABLES`, is where a dispatch
reads or the threads work, and `TABLES`' buffers are in neither. -/
structure PoolPlacement [Kraken.Labels] (σ : RtState) (T : Nat) (p wp cell : BitVec 64)
    (sc : Scratches) (d : DataMem) : Prop where
  scratch : ∀ q, DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q →
    ¬ InRegions (sc.regions T) q
  starts : 2 ≤ T → StartApart σ T sc.tbs
  tables : ∀ i < T, ∀ q, TlsByte sc i q →
    ¬ InRange (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel) 56 q
  buffers : ∀ q, InRegions (ProverAsm.Statement.Build.X64.gPowBlocks d) q →
    ¬ (DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧ ¬ InRegions (sc.regions T) q

/-- The placement of a new pool. `SetUp` is the memory after the actual setup (`pool_setup`), with the new
threads' records and scratch cells. The buffers of `TABLES` are live blocks from before it, none of them the
dispatcher's scratch line. `TABLES`' header is a static of the linked image, so no new thread-local cell can hold it. -/
def P05FreshPlacement [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ (e : Entry) σ σ' line T p wp (m m' : MachineData),
    ImageLink e.image tb → ColdAt e.image rt σ tb off line m →
    SetUp e.image rt S σ σ' tb off line T p wp m m' →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q →
      ¬ InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem) q) →
    PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) m'.dmem

/-- The placement across a dispatch that does not move `TABLES`. `DispatchRt` is the actual return, with the new
lines. The third premise names the old bytes that the caller kept from release, so no new scratch line can be there. A
first fill that allocates `TABLES` must bring the ownership of its new buffers itself; this statement is not for it. -/
def P05PreservePlacement [Host] (rt : Runtime) (cell : BitVec 64) : Prop :=
  ∀ σ σ' T p wp sc freed lines (m m' : MachineData),
    PoolPlacement σ T p wp cell sc m.dmem →
    DispatchRt rt σ σ' p wp cell T sc freed lines m m' →
    (∀ q, DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q ∨
      InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m.dmem) q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions freed q) →
    ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem = ProverAsm.Statement.Build.X64.gPowBlocks m.dmem →
    PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem

end

end Wave0.Runtime
