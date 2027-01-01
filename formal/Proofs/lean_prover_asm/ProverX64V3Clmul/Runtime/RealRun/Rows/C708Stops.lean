module

public import ProverX64V3Clmul.Runtime.RealRun.Kept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R

/-!
# C7.08:stopsAfter1856 on a record: the build with a pool that is ready

`Deployment.C7.Target.buildStops` (`Contract/Prove/StopsNamedTarget.lean`): the premises on the state at directive 118 of `prove_execution`. The second part,
`coldPowersStops`, has the premises of C7.02's cold route (row `C7.02`).

**Ghosts**: `S`: the thread's stack below RSP (`buildStack`); `σ`: `Stop.σP`; `tb`: the thread's `tbs 0`; the pool's as `Pool.lean` says; `w`: the word at `472(%rsp)`;
`iv`, `pi`: the bytes at `184(%r12)` and at `w`; `hold`: none, so `Keeps` says nothing; `rt.budget` and the library's stack: `W3C7R.budget`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)

@[expose] public section

namespace C708Stops

/-- The frame of `prove_execution` and the stack below it. -/
def frameAll (s : Stop) : List (BitVec 64 × Nat) := [(s.reg .rsp - BitVec.ofNat 64 (buildStack s), buildStack s + 2888)]

/-- The public input's place. -/
def piAt (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (off (s.reg .rsp) 472) 8)

/-- The seed's two regions. -/
def seed (s : Stop) : List (BitVec 64 × Nat) := [(off (s.reg .r12) 184, 32), (piAt s, 48)]

/-- The least stack that `ColdLibsDf` takes: `fillD` with the least `Sd` of `fillB`, `fillS` and `claim`. -/
def libStackLeast : Nat := 72464 + max (W3C7R.budget + 51608) 51888 + ProverAsm.Runtime.drainFrame + 8

end C708Stops

open C708Stops in
/-- **C7.08:stopsAfter1856, part 1.** -/
def c708Stops : Row := Row.gid {
  id := "C7.08:stopsAfter1856"
  thm := "Deployment.C7.Target.buildStops"
  work := ["C7.08"]
  stops := [atD "build" proveCode 118]
  premises := [
    placedPremise "BuildCode.main" proveCode,
    codeAt (symOf proveCode) "build",
    atHost "build" "BuildCode & Placed & FillsCode & Callees1856" (fun h _ ↦ letI : Host := h; ProverAsm.Statement.X64.proverFunctions.all (fun F ↦ placedB F.2) && ProverAsm.Statement.X64.proverFunctionsMain.all fun F ↦ placedB F.2)
      (fun h _ ↦ letI : Host := h; s!"not placed: {((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).filter fun F ↦ !placedB F.2).map (·.1)}")
      "each ingested function",
    .notChecked "WarmStart.rows & WarmStart.counters & WarmStart.layout" "needs the run's rows and the memory image, which no check builds (RunRows, RunCounters, layoutOf of the row counts)",
    W3C7R.onLayout "WarmStart.admitted" "build" (fun _ L ↦ decide (L.shape.mu ≤ LeanVM.Protocol.Whir.maxLogStack)) fun _ L ↦ s!"mu = {L.shape.mu}",
    buildPremise "WarmStart.args & WarmStart.liveIn & WarmStart.frame & WarmStart.align & WarmStart.df & WarmStart.runtime & WarmStart.ready & WarmStart.inTask & WarmStart.regions" "build"] ++
    W3C7R.imageReadK "WarmStart.image" "build" ProverAsm.Contract.Prove.EntryImage.proveImageAll buildStack (fun s ↦ [(s.reg .rsp, 2888)]) "areas := the frame (rspOf m, 2888)" ++ [
    atHost "build" "WarmStart.image, its statics and thread-locals" (fun h s ↦ letI : Host := h; (imageRanges s).all fun r ↦ mappedAtB s r.1 r.2)
      (fun h s ↦ letI : Host := h; s!"not mapped: {((imageRanges s).filter fun r ↦ !mappedAtB s r.1 r.2).map fun r ↦ (r.1.toNat, r.2)}"),
    onPool "WarmStart.image, apart from the live blocks" "build" false (fun h R s ↦ letI : Host := h; regionsApartB (imageRanges s) (s.σP R).live)
      fun _ _ _ ↦ [],
    atHost "build" "WarmStart.imageOffFrame & WarmStart.readsOff" (fun h s ↦ letI : Host := h; regionsApartB (imageRanges s) (frameAll s ++ buildReadsOf s))
      (fun _ s ↦ s!"the frame and the reads: {(frameAll s ++ buildReadsOf s).map fun r ↦ (r.1.toNat, r.2)}"),
    atStop "build" "WarmStart.hole" holeB fun _ ↦ "a region meets the hole",
    onPool "WarmStart.tables" "build" false (fun h R s ↦ letI : Host := h; gPowTablesB R s) fun _ _ _ ↦ [],
    atHost "build" "WarmStart.built" (fun h s ↦ letI : Host := h; decide ((W3C7R.gPowBlocksOf s).length = 2)) fun _ _ ↦ "TABLES' Once word is not 0",
    atHost "build" "WarmStart.tablesOff" (fun h s ↦ letI : Host := h; regionsApartB (W3C7R.gPowBlocksOf s) (buildReadsOf s)) fun _ _ ↦ "a buffer of TABLES meets what the build reads",
    .notChecked "WarmStart.owned & WarmStart.layoutOffTaken & WarmStart.stackOffLive & WarmStart.frameOff" "needs the trace's and the layout's blocks as lists; BuildPre's check has those that the build frees",
    .notChecked "WarmStart.places & WarmStart.offPool & WarmStart.scratchOff & WarmStart.tlsOffImage & WarmStart.thread" "needs the workers' places as the pool's late memory (PoolLate); PoolPlaced is checked"] ++
    W3C7R.poolPlacedK "build" ++ [
    atStop "build" "span" (fun s ↦ decide (spanOf s < 2 ^ 60)) fun s ↦ s!"span = {spanOf s}",
    W3C7R.stackK "ColdLibsDf.fillD" "build" libStackLeast "72464 + Sd + drainFrame + 8",
    W3C7R.stackK "ColdLibsDf.pad" "build" (max W3C7R.budget ProverAsm.Statement.Keccak.linearStack + 1408) "max Sr linearStack + 1408",
    .notChecked "ColdLibsDf" "contracts of the C library and of POOL's setup over all states",
    atStop "build" "SeedIn.slot & SeedIn.iv & SeedIn.noWrap" (fun s ↦ mappedAtB s (off (s.reg .rsp) 472) 8 && (seed s).all fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2)
      (fun s ↦ s!"the seed's regions: {(seed s).map fun r ↦ (r.1.toNat, r.2)}") "iv := the bytes there",
    atStop "build" "SeedIn.pi" (fun s ↦ wordAtB s (off (piAt s) 16) 8 0 && wordAtB s (off (piAt s) 40) 8 0)
      (fun s ↦ s!"the third limbs: {wordVal s (off (piAt s) 16) 8}, {wordVal s (off (piAt s) 40) 8}") "pi := the words 0, 1, 3 and 4",
    onPool "SeedIn.off & SeedIn.scratch" "build" false (fun h R s ↦ letI : Host := h;
        (seed s).all (fun r ↦ notOwnedB R s r.1 r.2) && regionsApartB (seed s) ((s.σP R).live ++ frameAll s ++ [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ s.scratches.regions s.threadCount))
      fun h R s ↦ letI : Host := h; [("none is the runtime's", (seed s).all fun r ↦ notOwnedB R s r.1 r.2), ("off the live blocks", regionsApartB (seed s) (s.σP R).live),
        ("off the frame", regionsApartB (seed s) (frameAll s)), ("off the scratches", regionsApartB (seed s) (s.scratches.regions s.threadCount))],
    .notChecked "SeedIn.offPool" "needs the pool's late memory (PoolLate)",
    atStop "build" "rate" (fun s ↦ decide (1 ≤ (s.reg .r13).toNat ∧ (s.reg .r13).toNat ≤ 4)) fun s ↦ s!"r13 = {(s.reg .r13).toNat}",
    .notChecked "layoutBlocks off traceBlocks" "needs the trace's and the layout's blocks as lists"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
