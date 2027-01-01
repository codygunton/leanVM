module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C3.06 on a record: the grind's search

The theorem (`Deployment.C3.Target.C306GrindSearch`): on placed code and under the runtime's contracts, two call sites call `grind`, `grind` meets `GrindAllocSpec`, and the search finds the least nonce. Its third claim has the call's
precondition `GrindPre`, which the row checks.

**Two stops**, each the first arrival: `grind_site`, directive 3209 of `recursive_prover_with_prepared_basis` (the first call of `grind`), and `grind_entry`, `grind`'s entry.

**Ghosts.** `k … kf`: the placements on the record's host. `tb = tbs 0`: the arriving thread's `fs_base`. `σ`, `T`, `p`, `wp`, `cell`, `sc`: as `Pool.lean` reads them; `PsCallPre` is checked for `Stop.σ`, whose runtime memory
contains that of `Stop.σP` and which has the same live blocks. `sponge`, `proof`, `openings`, `h`: read from the `ProverState` at RDI. `S = grindS`, chosen: `S0 + 80 ≤ S` for `S0 = 2048`, and at least `grindClaimStack`.

`GrindPre` has no lemma from these checks yet; the kit's checks have theirs, each for its clause.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64

@[expose] public section

def whirRecursiveSym : String := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with_prepared_basis"

/-- `S`, chosen. -/
def grindS : Nat := max grindClaimStack (libStackW2 + 80)

/-- The call's stack, `stackRegion m (grindStack S)`. -/
def grindStk (s : Stop) : BitVec 64 × Nat := (s.reg .rsp - BitVec.ofNat 64 (grindStack grindS), grindStack grindS + 8)

/-- The `ProverState` and its blocks. -/
def grindPs (s : Stop) : List (BitVec 64 × Nat) := (s.reg .rdi, psSize) :: ((psOf s (s.reg .rdi)).map (·.heap.blocks)).getD []

def grindTables [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions Keccak.firstNonceTables

def grindVts [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables grindVtables)

/-- `PoolReads`: the dispatch's reads, `GLOBAL_PANIC_COUNT` and the workers' cells. -/
def grindReads [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) := poolRanges s ++ dispatchRanges s ++ [panicRange] ++ cellRanges s s.threadCount

/-- `GrindShared` and `WorkerMem`. -/
def grindShared (h : Host) (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := letI : Host := h
  poolRanges s ++ dispatchRanges s ++ [panicRange, inTaskByte h s] ++ workerRanges R s

/-- `T < 2`: no pool. -/
def grindAlone [Kraken.Labels] (s : Stop) : Bool := decide (s.threadCount < 2)

/-- **C3.06.** -/
def c306 : Row where
  id := "C3.06"
  thm := "Deployment.C3.Target.C306GrindSearch"
  work := ["C3.06"]
  stops := [{ id := "grind_site", sym := some whirRecursiveSym, directive := some 3209 }, { id := "grind_entry", sym := some (symOf ProverX64V3Clmul.Transcript.ProverStateGrind.code), directive := some 0 }]
  premises :=
    let e := "grind_entry"
    let g := fun (k : String) ↦ "c3:pre.GrindPre." ++ k
    let at_ := fun (k : String) (f : (_ : Host) → Stop → Bool) ↦ atHost e (g k) f fun _ ↦ argsText
    let pool := fun (k : String) (f : (_ : Host) → Rec → Stop → Bool) ↦ onPool (g k) e true f fun _ _ s ↦ [(argsText s, false)]
    [ RealRun.placedAt "Placed" "grind_site" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code,
      RealRun.placedAt "Placed#2" e ProverX64V3Clmul.Transcript.ProverStateGrind.code,
      RealRun.placedAt "Placed#3" e ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code,
      RealRun.placedAt "Placed#4" e ProverX64V3Clmul.Keccak.LanesFirstNonce.code,
      RealRun.placedAt "Placed#5" e ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code,
      RealRun.placedAt "Placed#6" e ProverX64V3Clmul.Runtime.ReserveFiatShamir.code,
      RealRun.placedAt "Placed#7" e ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code ] ++
    contractsOf "RuntimeContracts" ++
    [ .notChecked "RuntimeContracts.Contracts.RuntimeFits" "free: rt and S0, the model's runtime and its stack",
      .notChecked "RuntimeContracts.Contracts.eq_cell" "free: cell, chosen so: the arriving thread's WORKER_ID",
      .notChecked "le" "free: the stacks of the model (S0 = 2048, S = grindS, chosen)",
      .notChecked "le#2" "free: the stacks of the model (Sw, chosen at least S)",
      .notChecked "le#3" "free: the stacks of the model (S = grindS, chosen)",
      atHost e "StaticsGot" (fun h _ ↦ letI : Host := h; staticsGotB) (fun _ _ ↦ "a static has bytes of a GOT slot"),
      atHost e "not_ThreadRo" (fun h s ↦ letI : Host := h; threadRoOffB [inTaskByte h s]) (fun _ s ↦ s!"tb = {s.tbs 0}") "tb = fs_base of the arriving thread",
      .notChecked "c1:mem" "free: i, one of the two numbers",
      .notChecked "c3:tbs" "free: sc.tbs, chosen so",
      .notChecked "c3:off" "free: sc.off, chosen so",
      psCallPreK e (g "PsCallPre") (grindStack grindS) (·.reg .rdi) fun h _ ↦ letI : Host := h; grindTables,
      rcAtK e (g "RcAt"),
      at_ "TablesAt" fun h s ↦ letI : Host := h; tablesAtB s (grindStack grindS) Keccak.firstNonceTables,
      at_ "forall" fun h _ ↦ letI : Host := h; grindTables.all fun r ↦ gotApartB r.1 r.2,
      noGroundK e (g "ground") (·.reg .rdi),
      atHost e (g "NoPanics") (fun h s ↦ letI : Host := h; let v := wordVal s panicCountAddr 8; wordAtB s panicCountAddr 8 v && decide (v % 2 ^ 63 = 0)) fun _ _ ↦ "GLOBAL_PANIC_COUNT is not 0",
      poolReadyPremise (g "PoolReady") e,
      pool "forall#2" fun h R s ↦ letI : Host := h; grindAlone s || poolPreB R s,
      at_ "NoWrap" fun h _ ↦ letI : Host := h; noWrapB (addrOf topologyLabel) topoBytes,
      at_ "NoWrap#2" fun h _ ↦ letI : Host := h; noWrapB (addrOf poolLabel) poolStaticBytes,
      at_ "NoWrap#3" fun h _ ↦ letI : Host := h; noWrapB (addrOf globalPanicCountLabel) 8,
      scratchPremise (g "ScratchPre") e fun h s ↦ letI : Host := h; grindStk s :: grindTables ++ grindPs s,
      at_ "VtableSlotAt" fun h s ↦ letI : Host := h; vtablesAtB s grindVtables,
      onIndex (g "Mapped") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; mappedAtB s (addrOf inTaskTlsIndexLabel) 16,
      onIndex (g "NoWrap#4") e inTaskTlsIndexLabel fun h _ ↦ letI : Host := h; noWrapB (addrOf inTaskTlsIndexLabel) 16,
      onIndex (g "WordAt") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0,
      at_ "WordAt#2" fun h s ↦ wordAtB s (inTaskByte h s).1 1 0,
      pool "not_PoolReads" fun h _ s ↦ letI : Host := h; regionsApartB [inTaskByte h s] (grindReads s),
      at_ "GotApart" fun h s ↦ letI : Host := h; gotApartB (inTaskByte h s).1 1,
      at_ "RegionsApart" fun h s ↦ letI : Host := h; regionsApartB [inTaskByte h s] grindVts,
      rodataPremise (g "RodataSafe") e fun h _ ↦ letI : Host := h; grindVts,
      pool "forall#3" fun h R s ↦ letI : Host := h
        regionsApartB (grindShared h R s) (grindStk s :: grindTables ++ grindPs s ++ s.scratches.regions s.threadCount) && (grindShared h R s).all (offOwnB R s),
      pool "forall#4" fun h R s ↦ letI : Host := h
        let ro := [(addrOf grindVtableLabel, 48), (addrOf inTaskTlsIndexLabel, 16)]
        regionsApartB ro (grindStk s :: grindPs s ++ s.scratches.regions s.threadCount) && ro.all (offOwnB R s),
      pool "StartReady" fun h R s ↦ letI : Host := h; startReadyB R s,
      pool "forall#5" fun h R s ↦ letI : Host := h
        grindAlone s || regionsApartB threadRoRanges (grindStk s :: grindPs s ++ s.scratches.regions s.threadCount ++ runtimeGotRanges) && threadRoRanges.all (offOwnB R s),
      pool "forall#6" fun h R s ↦ letI : Host := h; grindAlone s || regionsApartB (lateRanges R s) (grindVts ++ [(addrOf inTaskTlsIndexLabel, 16)]) ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
