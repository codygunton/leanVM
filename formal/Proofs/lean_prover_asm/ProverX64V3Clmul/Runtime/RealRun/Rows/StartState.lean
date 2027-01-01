module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit
public import ProverX64V3Clmul.Runtime.RealRun.Blocks
public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import Bridge.ProverAsm.StatementX64.Tables

/-!
# `prove_execution`'s states at the build's return and at `commit_keeping`'s start (C5.01, C5.04, C2.07)

- `at2656Premises`: `At2656` with `GPowTablesAt`, `TablesApart`, the place of `TABLES` and `LayoutAt`. `bs` is the trace's blocks (`traceBlocksOf` at `536(%rsp)`), `p`, `len`, `w` the words at 1976, 1984 and 472, `iv` and `pi` the bytes
  at their addresses; a public input's digest has zeros at its words 2 and 5, which is checked.
- `startByteB`: `StartByte`, for regions.
- `imageAtParts`, `imageKeptParts`, `readImageParts`: the linked file's part of `ImageSource`, the run's part, and `ReadImage`.

The ghosts `σ`, `T`, `pool`, `wp`, `cell`, `sc` are of `Pool.lean`, `msg` of `Commit.lean`, `S = oodStack`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (panicCountAddr rcAddr rcSize)

@[expose] public section

def S : Nat := oodStack

/-- A premise by named parts, on the pool's ghosts. `proved`: the lemma that its `true` (with `fits s.dataRegions`) gives the premise of the theorem, with these ghosts, is in
`ImageSourceOf.lean` (C5.04) or `At2656Of.lean` (C5.01). -/
def partsAt (key id : String) (f : (_ : Host) → Rec → Stop → List (String × Bool)) (proved : Bool := false) : Premise :=
  { onPool key id true (fun h R s ↦ fits s.dataRegions && (f h R s).all (·.2)) f with proved }

abbrev Blk := BitVec 64 × Nat

def stkR (s : Stop) : Blk := (s.reg .rsp - BitVec.ofNat 64 S, S + 8)
/-- `Fragment.InFrag m 2888`. -/
def fragR (s : Stop) : Blk := (s.reg .rsp - 8#64, 2896)
def traceR (s : Stop) : List Blk := traceBlocksOf s (s.frameAt 536)

section
variable [Kraken.Labels]

def poolBytesR (R : Rec) (s : Stop) : List Blk := poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges R s
def slotR : Blk := (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut, 8)
def sinkSlotR : Blk := (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall, 8)
def errnoR : Blk := (gotAddr "__errno_location", 8)
def scratchIdxR : Blk := (addrOf scratchTlsIndexLabel, 16)
def runJtR : Blk := (addrOf ".LJTI627_0", 16)
/-- `absorb`'s tables but the round constants. -/
def readTabs : List (Label × List UInt8) := absorbTables.filter fun t ↦ t.1 ≠ ProverAsm.Statement.Keccak.rcLabel
def sinkRoR : List Blk := tableRegions absorbTables ++ [slotR, errnoR]

/-! ## `At2656` -/

/-- `committed_size`'s constants (`sizeConsts`). -/
def sizeC : List (Label × List UInt8) :=
  [(".LCPI325_2", [0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]), (".LCPI325_3", [63, 0, 0, 0, 0, 0, 0, 0]), (".LCPI325_4", [1, 0, 0, 0, 0, 0, 0, 0])]

def traceParts (s : Stop) : List (String × Bool) :=
  let a := s.frameAt 536
  [("the six tables", (tableRowsAt a).all fun t ↦ rowsB s t.1 t.2), ("bytecode_count", vec32B s (off a 192)), ("counts", mappedAtB s (off a 216) 8)]

def lendParts (h : Host) (R : Rec) (s : Stop) : List (String × Bool) :=
  let bs := traceR s; let live := setOf (s.σP R).live
  [("live", bs.all fun b ↦ live.contains (keyOf b)), ("scratch", sepB bs (s.scratches.regions s.threadCount)), ("shared", sepB bs (poolBytesR R s)), ("thread", decide (s.threadCount < 2) || sepB bs threadRoRanges),
    ("reads", sepB bs (commitMsg s :: inTaskByte h s :: slotR :: (panicCountAddr, 8) :: (commitRo ++ oodRoAreas h s))), ("errno", sepB bs [(gotAddr "__errno_location", 8)])]

/-- What the code from 2656 to 3267 reads off its frame (`lateReads`). -/
def lateRegions (s : Stop) : List Blk :=
  let p := BitVec.ofNat 64 (s.frameWord 1976); let len := s.frameWord 1984; let w := BitVec.ofNat 64 (s.frameWord 472); let iv := off (s.reg .rbp) 184
  (p, 24 * len) :: (iv, 32) :: (w, 48) :: sizeC.map fun c ↦ ((Kraken.label! c.1).toBitVec, c.2.length)

def lateParts (R : Rec) (s : Stop) : List (String × Bool) :=
  let p := BitVec.ofNat 64 (s.frameWord 1976); let len := s.frameWord 1984; let w := BitVec.ofNat 64 (s.frameWord 472); let iv := off (s.reg .rbp) 184; let fr : Blk := (s.reg .rsp, 2888)
  let cs := sizeC.map fun c ↦ ((Kraken.label! c.1).toBitVec, c.2.length); let reads := lateRegions s
  [("size.frame", noWrapB fr.1 2888 && mappedAtB s fr.1 2888), ("size.items", noWrapB p (24 * len) && mappedAtB s p (24 * len) && apartB p (24 * len) fr.1 2888),
    ("size.consts", sizeC.all (fun c ↦ bytesB s (Kraken.label! c.1).toBitVec c.2) && regionsApartB cs [fr] && decide ((Kraken.label! ".LCPI325_2").toBitVec.toNat % 16 = 0)), ("iv", mappedAtB s iv 32),
    ("pi", mappedAtB s w 48 && decide (wordVal s (w + 16#64) 8 = 0 ∧ wordVal s (w + 40#64) 8 = 0)), ("noWrap, apart", regionsApartB [(iv, 32), (w, 48)] [(s.reg .rsp - BitVec.ofNat 64 S, S + 2888)]),
    ("off: not the runtime's", reads.all (offOwnB R s)), ("off: no block of the trace", sepB reads (traceR s)), ("off: the stack", sepB reads [stkR s])]

/-- `GPowTablesMem`: built, or not built. -/
def tablesMemB (R : Rec) (s : Stop) : Bool :=
  let a := addrOf gPowTablesLabel
  gPowTablesB R s || (mappedAtB s a 56 && noWrapB a 56 && decide (a.toNat % 8 = 0) && wordAtB s (a + 48#64) 4 3)

/-- `At2656.regions`: the 224 bytes of the trace and its blocks. `regionsParts_of` (`At2656Of.lean`). -/
def traceRegions (s : Stop) : List Blk := (s.frameAt 536, 224) :: traceR s

def regionsParts (R : Rec) (s : Stop) : List (String × Bool) :=
  let rs := traceRegions s
  [("not owned", rs.all (offOwnB R s)), ("off the stack, GotApart", sepB rs (stkR s :: runtimeGotRanges)), ("NoWrap", rs.all fun r ↦ noWrapB r.1 r.2), ("pairwise apart", sepSelfB rs && rs.all fun r ↦ decide (0 < r.2))]

/-- `GPowTablesAt.forall`. -/
def powTablesOwnParts (R : Rec) (s : Stop) : List (String × Bool) := [("not the runtime's", offOwnB R s powTablesRange)]

/-- `GPowTablesAt.GPowTablesMem`. -/
def tablesMemParts (R : Rec) (s : Stop) : List (String × Bool) := [(s!"the Once word is {wordVal s (addrOf gPowTablesLabel + 48#64) 4}", tablesMemB R s)]

/-- `TablesApart.array`, `.line`, `.freed`, `.stack`. -/
def tablesArrayParts (s : Stop) : List (String × Bool) := [("array", !(gPowBlocksOf s).contains (s.workers, workerBytes * s.threadCount))]
def tablesLineParts (s : Stop) : List (String × Bool) := [("line", (List.range s.threadCount).all fun i ↦ !(gPowBlocksOf s).contains (lineBlock (s.scratches.lines i)))]
def tablesFreedParts (s : Stop) : List (String × Bool) := [("freed", let t := traceR s; (gPowBlocksOf s).all fun b ↦ !t.contains b)]
def tablesStackParts (s : Stop) : List (String × Bool) := [("stack", sepB (gPowBlocksOf s) [stkR s])]

/-- `OodStart.consts`, `.claim` and `.errno`. -/
def constsClaimParts (R : Rec) (s : Stop) : List (String × Bool) :=
  [("consts", regionsApartB commitRo [(s.frameAt 8, 2880)]), ("claim", offOwnB R s slotR && regionsApartB [slotR] [stkR s, fragR s]), ("errno", offOwnB R s (gotAddr "__errno_location", 8))]

/-- `OffStack.NoWrap`, `OffStack.Apart` of `TABLES`, and `RegionsApart` of it. -/
def tablesNoWrapParts : List (String × Bool) := [("NoWrap", noWrapB powTablesRange.1 56)]
def tablesOffStackParts (s : Stop) : List (String × Bool) := [("the stack", offStackRangeB s S powTablesRange.1 56)]
def tablesRegionsApartParts (s : Stop) : List (String × Bool) := [("the frame", regionsApartB [powTablesRange] [(s.reg .rsp, 2888)]), ("the trace's blocks", sepB [powTablesRange] (traceR s))]

/-- The parts for a value that is some `L`, the parts `g` for none. -/
def optParts {α : Type} (o : Option α) (f : α → List (String × Bool)) (g : List (String × Bool)) : List (String × Bool) :=
  match o with
  | some L => f L
  | none => g

/-- `LayoutAt` of the layout `L` that the memory holds at `1896(%rsp)`. -/
def layoutKeyFor (s : Stop) (L : ProverAsm.Model.Layout.LayoutRs) : List (String × Bool) := [("LayoutAt", layoutAtB s (s.frameAt 1896) L)]

def layoutKeyParts (s : Stop) : List (String × Bool) :=
  optParts (layoutOf s (s.frameAt 1896)) (layoutKeyFor s) [("no layout at 1896(%rsp)", false)]

/-- The premise over every later state (`Still`), by what gives it: the layout's heap blocks are live, mapped, none of the runtime's, none of the trace's, and off the stack and the frame. So the drop leaves their bytes, and with the
208 bytes in the frame, which the premise keeps, the layout (`layoutStill_of`). -/
def layoutStillFor (R : Rec) (s : Stop) (L : ProverAsm.Model.Layout.LayoutRs) : List (String × Bool) :=
  let bs := (layoutBlocksOf s (s.frameAt 1896) L).filter fun b ↦ decide (0 < b.2); let live := setOf (s.σP R).live
  [("LayoutAt", layoutAtB s (s.frameAt 1896) L), ("the layout's blocks are live", bs.all fun b ↦ live.contains (keyOf b)), ("mapped", bs.all fun b ↦ mappedAtB s b.1 b.2),
    ("none is the runtime's", bs.all (offOwnB R s)), ("none is the trace's", sepB bs (traceR s)), ("off the stack and the frame", sepB bs [stkR s, fragR s])]

def layoutStillParts (R : Rec) (s : Stop) : List (String × Bool) :=
  optParts (layoutOf s (s.frameAt 1896)) (layoutStillFor R s) [("no layout at 1896(%rsp)", false)]

def heldAreas : Areas := fun h s ↦ commitMsg s :: inTaskByte h s :: oodRoAreas h s

end

/-- `CommitPre … startLoc`: `proveCommitLoc`'s but RBP's live-in, which the transcript's code sets. -/
def commitStart (e : String) : List Premise :=
  (commitPrePremises "" e S).map fun p ↦ if p.name = "liveIn" then
    atStop e "liveIn" (fun s ↦ decide (s.frameWord 920 = 2 ^ 63 - 8 ∧ s.frameWord 1992 ≤ 64 ∧ s.frameWord 1840 = s.frameWord 2000 * 2 ^ (s.frameWord 1992 - 6))) frameText else p

/-- `OodStart`. -/
def oodStart (e : String) : List Premise :=
  (oodEntryPremises "" e S).filter (fun p ↦ ["tables", "vtables", "worker", "safe", "inTask"].contains p.name) ++ [
    fragmentFramePremise "frame" e S 2888 heldAreas oodRoAreas,
    regionsRoPremise "regs" e S (fun h s ↦ [(s.frameAt 8, 2880), commitMsg s, inTaskByte h s]) oodRoAreas,
    scratchPremise "scratch" e heldAreas,
    partsAt "consts, claim, errno" e (fun h R s ↦ letI : Host := h; constsClaimParts R s) true ]

def at2656Premises (e : String) : List Premise := [
  allOf "At2656.commit" (commitStart e), allOf "At2656.start" (oodStart e), partsAt "At2656.trace" e (fun h _ s ↦ letI : Host := h; traceParts s) true,
  partsAt "At2656.regions" e (fun h R s ↦ letI : Host := h; regionsParts R s) true,
  partsAt "At2656.lend" e (fun h R s ↦ letI : Host := h; lendParts h R s) true, partsAt "At2656.late" e (fun h R s ↦ letI : Host := h; lateParts R s) true,
  partsAt "GPowTablesAt.forall" e (fun h R s ↦ letI : Host := h; powTablesOwnParts R s) true,
  partsAt "GPowTablesAt.GPowTablesMem" e (fun h R s ↦ letI : Host := h; tablesMemParts R s) true,
  partsAt "TablesApart.array" e (fun h _ s ↦ letI : Host := h; tablesArrayParts s) true,
  partsAt "TablesApart.line" e (fun h _ s ↦ letI : Host := h; tablesLineParts s) true,
  partsAt "TablesApart.freed" e (fun h _ s ↦ letI : Host := h; tablesFreedParts s) true,
  partsAt "TablesApart.stack" e (fun h _ s ↦ letI : Host := h; tablesStackParts s) true ]

/-- The place of `TABLES`: off the stack, the frame and the blocks that the drop frees. -/
def tablesPlace (e : String) : List Premise := [
  partsAt "OffStack.NoWrap" e (fun h _ _ ↦ letI : Host := h; tablesNoWrapParts) true,
  partsAt "OffStack.Apart" e (fun h _ s ↦ letI : Host := h; tablesOffStackParts s) true,
  partsAt "RegionsApart" e (fun h _ s ↦ letI : Host := h; tablesRegionsApartParts s) true ]

/-- `LayoutAt m.dmem (frameAt m 1896) L`, `L` the layout that the memory holds there. -/
def layoutKeys (e : String) (names : List String) : List Premise := names.map fun k ↦
  partsAt ("LayoutAt." ++ k) e (fun h _ s ↦ letI : Host := h; layoutKeyParts s) true

/-- The premise over every later state (`Still`): `layoutStillParts`. -/
def layoutStill (e : String) : Premise := partsAt "forall" e (fun h R s ↦ letI : Host := h; layoutStillParts R s) true

/-! ## `StartByte` -/

def startByteParts (h : Host) (R : Rec) (s : Stop) (r : Blk) : List (String × Bool) := letI : Host := h
  [("mapped", mappedAtB s r.1 r.2), ("off: the stack, the frame, the scratches", sepB [r] (stkR s :: fragR s :: s.scratches.regions s.threadCount)), ("off: the runtime's", offOwnB R s r),
    ("off: the pool", decide (s.threadCount < 2) || sepB [r] (poolRanges s ++ lateRanges R s)), ("got", gotApartB r.1 r.2), ("used", sepB [r] (poolBytesR R s))]

def keepTls (e : String) : List Premise := (keepTlsPremises e).map fun p ↦
  if p.name = "KeepTls.it" then partsAt p.name e (fun h R s ↦ startByteParts h R s (inTaskByte h s)) true else
  if p.name = "KeepTls.indexByte" then partsAt p.name e (fun h R s ↦ letI : Host := h
    startByteParts h R s (addrOf inTaskTlsIndexLabel, 16) ++ [("not IN_TASK", sepB [(addrOf inTaskTlsIndexLabel, 16)] [inTaskByte h s])]) true
  else p

/-! ## The image -/

section
variable [Kraken.Labels]

def statR : List Blk := [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (panicCountAddr, 8)]
/-- `LinkOff`. -/
def linkOff (r : Blk) : Bool := gotApartB r.1 r.2 && sepB [r] (statR ++ startStatics.map fun l ↦ (addrOf l.1, l.2))
def tabR (t : Label × List UInt8) : Blk := ((Kraken.label! t.1).toBitVec, t.2.length)

/-- The pairs of `absorb`'s tables and the `call_mut` slot that share a byte, by their labels. -/
def sharedPairs : List (String × Bool) :=
  let l := absorbTables.map (fun t ↦ (t.1, tabR t)) ++ [(claimOnceVtableLabel, slotR)]
  (l.zipIdx.flatMap fun (a, i) ↦ (l.drop (i + 1)).filterMap fun b ↦ if apartB a.2.1 a.2.2 b.2.1 b.2.2 then none else some (s!"apart: {a.1} and {b.1} share bytes", false))

def tableDataB (s : Stop) (t : Label × List UInt8) : Bool := bytesB s (Kraken.label! t.1).toBitVec t.2 && decide ((Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0)

def runJtB (s : Stop) : Bool :=
  let a := addrOf ".LJTI627_0"
  noWrapB a 16 && [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"].zipIdx.all fun (l, i) ↦ let x := a + BitVec.ofNat 64 (4 * i)
    mappedAtB s x 4 && decide ((BitVec.ofNat 32 (wordVal s x 4)).signExtend 64 + a = addrOf l)

def imageAtParts (s : Stop) : List (String × Bool) :=
  [("tab", readTabs.all fun t ↦ tableDataB s t && noWrapB (tabR t).1 (tabR t).2 && linkOff (tabR t)), ("slot", linkOff slotR)] ++ sharedPairs ++
  [("sinkVt", sepB [sinkSlotR] sinkRoR), ("inputs", sepB (tableRegions transformTables ++ [scratchIdxR]) sinkRoR), ("errnoWrap, errnoStatics", noWrapB errnoR.1 8 && sepB [errnoR] statR),
    ("errnoOne", decide (2 ≤ s.threadCount) || (mappedAtB s errnoR.1 8 && gotApartB errnoR.1 8)), ("index", tlsIndexAtB s scratchIdxR.1), ("indexOff", linkOff scratchIdxR), ("runJt", runJtB s), ("runJtOff", linkOff runJtR),
    ("cxa", decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))]

/-- `RunOff`. -/
def runOff (R : Rec) (s : Stop) (r : Blk) : Bool :=
  sepB [r] (stkR s :: fragR s :: cellRanges s s.threadCount ++ (List.range s.threadCount).flatMap (wordRanges s)) && offOwnB R s r && sepB [r] (s.σP R).live

def imageKeptParts (h : Host) (R : Rec) (s : Stop) : List (String × Bool) := letI : Host := h
  let it := inTaskByte h s
  [("tab", readTabs.all fun t ↦ runOff R s (tabR t)), ("slot", runOff R s slotR), ("errnoOne", decide (2 ≤ s.threadCount) || runOff R s errnoR), ("errnoCell", decide (s.threadCount < 2) || sepB [errnoR] [(s.workerIdCell, 8)]),
    ("index", runOff R s scratchIdxR), ("runJt", runOff R s runJtR), ("dtpoff", decide (BitVec.ofNat 64 s.scratches.off = addrOf scratchDtpoffLabel)),
    ("inTask", sepB [it] (transformVtables.map (fun v ↦ (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)) ++ transformTables.map fun t ↦ (addrOf t.1, t.2.length))), ("inTaskIndex, inTaskRunJt", sepB [it] [scratchIdxR, runJtR]),
    ("inTaskRead", sepB [it] (sinkSlotR :: sinkRoR))]

end

def imageSource (e : String) : List Premise := [
  partsAt "ImageSource.link" e (fun h _ s ↦ letI : Host := h; imageAtParts s) true, partsAt "ImageSource.run" e (fun h R s ↦ letI : Host := h; imageKeptParts h R s) true ]

def readImage (e : String) : List Premise := [
  partsAt "ReadImage.tab" e fun h _ s ↦ letI : Host := h; [("tab", readTabs.all fun t ↦ tableDataB s t && noWrapB (tabR t).1 (tabR t).2 && sepB [tabR t] [(s.frameAt 296, 8)])],
  partsAt "ReadImage.slot" e fun h _ s ↦ letI : Host := h; [("slot", sepB [slotR] [(s.frameAt 296, 8)])],
  partsAt "ReadImage.apart" e fun h _ _ ↦ letI : Host := h; ("apart", sepSelfB (tableRegions absorbTables ++ [slotR])) :: sharedPairs,
  partsAt "ReadImage.errno" e fun h _ _ ↦ letI : Host := h; [("errno", noWrapB errnoR.1 8)] ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Start
