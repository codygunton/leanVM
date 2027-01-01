module

public import ProverX64V3Clmul.Runtime.RealRun.Kept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R

/-!
# C7.08:stopsAfter1856 on a record: the build with a pool that is ready

`Deployment.C7.Target.buildStops` (`Contract/Prove/StopsNamedTarget.lean`): the premises on the state at directive 118 of `prove_execution`. The second part,
`coldPowersStops`, starts with no pool; no recorded run has that state at 118, so its premises are not checked.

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

/-- The stacks of `ColdLibsDf`, a choice: the library's `Sr` and `Sm` at `W3C7R.budget`, `POOL`'s setup's `Si`, a claim's `S2`, the drain's `Sd`, each at its least. -/
def sI : Nat := W3C7R.budget + 8
def s2 : Nat := max W3C7R.budget (ProverAsm.Statement.Keccak.linearStack - 1328)
def sD : Nat := max (s2 + 2728) (max (W3C7R.budget + 51608) 51888)

/-- A check of the parts `f` at 118, with no lemma that its `true` gives the premise. -/
def openParts (key : String) (f : (_ : Host) → Rec → Stop → Parts) : Premise :=
  { name := key, stops := ["build"], proved := false, check := fun c ↦ c.at "build" fun s ↦ c.onHost fun h ↦
      let ps := f h c.rcd s; let bad := ps.filter (!·.2 ())
      if ps.isEmpty then (.fails "no part", "") else (if bad.isEmpty then .holds else .fails (", ".intercalate (bad.map (·.1))), s!"S = {buildStack s}, {s.threadCount} threads") }

/-- A bound of `ColdLibsDf` on the chosen stacks. -/
def boundK (key : String) (f : Nat → Bool) : Premise :=
  atStop "build" ("ColdLibsDf." ++ key) (fun s ↦ f (buildStack s)) (fun s ↦ s!"S = {buildStack s}") s!"Sr = Sm = {W3C7R.budget}, Si = {sI}, S2 = {s2}, Sd = {sD}"

/-- The fields of `ColdLibsDf`. -/
def libsK : List Premise :=
  ["malloc", "calloc", "realloc", "aligned", "free", "memset", "memcpy", "memcpyM", "mem", "tls", "plt", "drain", "lone", "df", "pool"].map (fun k ↦ .notChecked ("ColdLibsDf." ++ k) "a contract over all states") ++ [
    boundK "si8" fun _ ↦ decide (8 ≤ sI),
    boundK "si" fun S ↦ decide (sI + 8 ≤ S),
    boundK "pad" fun S ↦ decide (max W3C7R.budget ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S),
    boundK "copyM" fun S ↦ decide (W3C7R.budget + 488 ≤ S),
    boundK "budget" fun _ ↦ decide (W3C7R.budget ≤ s2),
    boundK "claim" fun _ ↦ decide (s2 + 2728 ≤ sD),
    boundK "linear" fun _ ↦ decide (ProverAsm.Statement.Keccak.linearStack ≤ s2 + 1328),
    boundK "fillB" fun _ ↦ decide (W3C7R.budget + 51608 ≤ sD),
    boundK "fillS" fun _ ↦ decide (51888 ≤ sD),
    boundK "fillD" fun S ↦ decide (72464 + sD + ProverAsm.Runtime.drainFrame + 8 ≤ S),
    boundK "fillL" fun S ↦ decide (W3C7R.budget + 72464 + 8 ≤ S),
    boundK "fillI" fun S ↦ decide (sI + 72464 + 8 ≤ S)]

end C708Stops

open C708Stops in
/-- **C7.08:stopsAfter1856, part 1.** -/
def c708Stops : Row := Row.gid {
  id := "C7.08:stopsAfter1856"
  thm := "Deployment.C7.Target.buildStops"
  work := ["C7.08"]
  stops := [atD "build" proveCode 118]
  premises := [
    codeAt (symOf proveCode) "build",
    openParts "BuildCode & Placed & FillsCode & Callees1856" fun h _ _ ↦ letI : Host := h
      (ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).map fun F ↦ (F.1, fun _ ↦ placedB F.2),
    .notChecked "WarmStart.rows & WarmStart.counters & WarmStart.layout" "needs the run's rows and the memory image, which no check builds (RunRows, RunCounters, layoutOf of the row counts)",
    W3C7R.onLayout "WarmStart.admitted" "build" (fun _ L ↦ decide (L.shape.mu ≤ LeanVM.Parameters.Whir.maxLogStack)) fun _ L ↦ s!"mu = {L.shape.mu}",
    { buildPremise "WarmStart.args & WarmStart.liveIn & WarmStart.frame & WarmStart.align & WarmStart.df & WarmStart.runtime & WarmStart.ready & WarmStart.inTask & WarmStart.regions" "build" with proved := false },
    W3C7R.stackK "WarmStart.eight" "build" 8 "8",
    openParts "WarmStart.link" fun h _ s ↦ letI : Host := h; let cells : List (BitVec 64 × Nat) := ProverAsm.Contract.Prove.EntryImage.proveImageAll.cells (s.tbs 0); let rest : List (BitVec 64 × Nat) := ProverAsm.Contract.Prove.EntryImage.proveImageAll.fixed ++ ProverAsm.Contract.Prove.EntryImage.proveImageAll.writable
      let more : Parts := [("the cells do not wrap", fun _ ↦ cells.all fun r ↦ noWrapB r.1 r.2), ("the cells and the GOT", fun _ ↦ regionsApartB cells runtimeGotRanges),
        ("the cells and the image", fun _ ↦ regionsApartB rest cells), ("the cells are apart", fun _ ↦ (List.range cells.length).all fun i ↦ (List.range i).all fun j ↦
          match cells[i]?, cells[j]? with | some a, some b => apartB a.1 a.2 b.1 b.2 | _, _ => false), ("the path's error", fun _ ↦ decide (addrOf ProverAsm.Runtime.hrkPathError ≠ 0))]
      linkParts ProverAsm.Contract.Prove.EntryImage.proveImageAll ++ more,
    openParts "WarmStart.buildLink" fun h _ _ ↦ letI : Host := h; [("linksB", fun _ ↦ linksB)],
    openParts "WarmStart.file & WarmStart.loader" fun h _ s ↦ letI : Host := h; fileParts s ProverAsm.Contract.Prove.EntryImage.proveImageAll,
    openParts "WarmStart.image" fun h R s ↦ letI : Host := h; let I := imageRanges s
      [("mapped", fun _ ↦ I.all fun r ↦ mappedAtB s r.1 r.2), ("not the runtime's", fun _ ↦ I.all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB I (s.σP R).live)],
    openParts "WarmStart.imageOffFrame & WarmStart.readsOff" fun h _ s ↦ letI : Host := h; [("the frame", fun _ ↦ regionsApartB (imageRanges s) (frameAll s)), ("the reads", fun _ ↦ regionsApartB (imageRanges s) (buildReadsOf s))],
    openParts "WarmStart.hole" fun _ _ s ↦ [("hole", fun _ ↦ fits s.dataRegions && holeB s)],
    openParts "WarmStart.tables & WarmStart.built" fun h R s ↦ letI : Host := h; [("the tables", fun _ ↦ gPowTablesB R s), ("built", fun _ ↦ decide ((W3C7R.gPowBlocksOf s).length = 2))],
    .notChecked "WarmStart.tablesOff & WarmStart.owned & WarmStart.layoutOffTaken & WarmStart.stackOffLive & WarmStart.frameOff" "needs the trace's and the layout's blocks as lists; BuildPre's check has those that the build frees",
    openParts "+ WarmStart.tablesOff: off what the build reads" fun h _ s ↦ letI : Host := h; [("apart", fun _ ↦ regionsApartB (W3C7R.gPowBlocksOf s) (buildReadsOf s))],
    atStop "build" "WarmStart.tbs" (fun _ ↦ true) (fun _ ↦ "") "chosen: tb := sc.tbs 0, the thread's fs_base",
    atStop "build" "WarmStart.offEq" (fun _ ↦ true) (fun _ ↦ "") "chosen: off := sc.off",
    .notChecked "WarmStart.places & WarmStart.offPool & WarmStart.scratchOff & WarmStart.tlsOffImage & WarmStart.thread" "needs the workers' places as the pool's late memory (PoolLate); PoolPlaced is checked",
    openParts "WarmStart.placed" fun h R s ↦ letI : Host := h; (W3C7R.poolPlacedParts R s).map fun p ↦ (p.1, fun _ ↦ p.2),
    .notChecked "LanesHeld" "a := the arguments as the build has them at its start, with the steps' lanes; WarmStart.args is checked with them",
    atStop "build" "lt" (fun s ↦ decide (spanOf s < 2 ^ 60)) fun s ↦ s!"span = {spanOf s}"] ++ libsK ++ [
    openParts "SeedIn.slot & SeedIn.iv & SeedIn.noWrap" fun _ _ s ↦ [("the word at 472", fun _ ↦ mappedAtB s (off (s.reg .rsp) 472) 8), ("the two regions", fun _ ↦ (seed s).all fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2)],
    openParts "SeedIn.pi" fun _ _ s ↦ [("the third limbs are 0", fun _ ↦ wordAtB s (off (piAt s) 16) 8 0 && wordAtB s (off (piAt s) 40) 8 0)],
    openParts "SeedIn.off & SeedIn.scratch" fun h R s ↦ letI : Host := h
      [("none is the runtime's", fun _ ↦ (seed s).all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB (seed s) (s.σP R).live), ("off the frame", fun _ ↦ regionsApartB (seed s) (frameAll s)),
        ("off IN_TASK", fun _ ↦ regionsApartB (seed s) [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)]), ("off the scratches", fun _ ↦ regionsApartB (seed s) (s.scratches.regions s.threadCount))],
    .notChecked "SeedIn.offPool" "needs the pool's late memory (PoolLate)",
    atStop "build" "le" (fun s ↦ decide (1 ≤ (s.reg .r13).toNat)) fun s ↦ s!"r13 = {(s.reg .r13).toNat}",
    atStop "build" "le#2" (fun s ↦ decide ((s.reg .r13).toNat ≤ 4)) fun s ↦ s!"r13 = {(s.reg .r13).toNat}",
    atStop "build" "Keeps" (fun _ ↦ true) (fun _ ↦ "") "chosen: hold := [], of which each clause speaks",
    .notChecked "forall" "needs the trace's and the layout's blocks as lists"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
