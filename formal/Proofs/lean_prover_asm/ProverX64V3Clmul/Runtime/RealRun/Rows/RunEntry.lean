module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinState
public import ProverX64V3Clmul.Runtime.RealRun.Rows.StartState
public import ProverX64V3Clmul.Execute.SegRun.Top.FinDrops
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem

/-!
# `segments::run`'s entry and the pool at its cuts, read from a record (C6.02, C6.09)

`e` is the entry of `segments::run` (the state `c.m0`), `a` a later cut of the same call (2131, the segments' join; 3625, `finish`'s start), where RSP is `c.R`. The values:

- `res`, `pl`, `ma`, `ra`, `la`: RDI, RSI, RDX, RCX, R8 at `e`; the cut keeps them in the frame (`HeadSlots`), so they also say that `a` is in the call of `e`.
- `bl0`: the blocks that the `Mem` (the page table, the pages, the links' table and its `Vec`s, the unwritten reads, the powers' table), the `Run` (the streams, the counts, the `RowSet`) and the steps own at `e`, by their headers; `tb0`: `TABLE`'s blocks,
  if its `Once` word is `0`.
- `σ0`, `σ`, `P`, `l`: `Stop.σP` of each stop with the other threads' stacks as the runtime's (`Stop.quiet`), and `Pool.lean`'s places. `c.S = 16384` (`Fin.cS`).
- `c.E`: `topoEnv W`, whose reads are `TOPOLOGY`'s bytes; `W` is `SiteW` at the entry (`IN_TASK`, the pool's memory, what its threads write, the scratches).

A premise that a run shows only in part is `not checked`, with what is left; the part that is checked fails as any other. What the walk's model state and the decoded plan decide (`c.K`, `c.x0`, `c.plan`, `c.prog`) is not read here.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.RunE

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL getB staticsR tlsR vtSlot goneB ownB newsB)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Fin (S S0 cS stillB scrR passCtxKeys vtR)

@[expose] public section

def at' (a : BitVec 64) (o : Nat) : BitVec 64 := a + BitVec.ofNat 64 o
def hdrB (s : Stop) (a : BitVec 64) (n : Nat) : List Blk := (hdrOf s a).block n

/-- `GPowHdr.blocks` at `a`. -/
def gpowB (s : Stop) (a : BitVec 64) : List Blk :=
  let idx := fun (o : Nat) ↦ let n := wordVal s (at' a (o + 16)) 8; [(wb s (at' a (o + 8)), 16 * n), (wb s (at' a (o + 32)), n)]
  (wb s (at' a 8), 8 * wordVal s a 8) :: (idx 24 ++ idx 80)

/-- The blocks of the links' `Vec`s: one for each full bucket. -/
def linkB (s : Stop) (ctrl : BitVec 64) (mask : Nat) : List Blk :=
  if mask = 0 then [] else match getB s ctrl (mask + 1) with
  | none => [(ctrl, 2 ^ 64)]
  | some f => (List.range (mask + 1)).flatMap fun i ↦ if (f i).toNat < 0x80 then hdrB s (ctrl - BitVec.ofNat 64 (32 * (i + 1)) + 8#64) 4 else []

def rowSetB (s : Stop) (a : BitVec 64) : List Blk := Tbl.all.flatMap fun tb ↦
  let h := at' a tb.H; hdrB s h 24 ++ (List.range (wordVal s (at' h 16) 8)).flatMap fun c ↦ hdrB s (centry (wb s (at' h 8)) c) tb.kind.size

/-- The blocks of the `Mem` at `ma`, the `Run` at `ra` and the steps at `la`. -/
def objB (s : Stop) (ma ra la : BitVec 64) : List Blk :=
  let ctrl := wb s (at' ma 696); let mask := wordVal s (at' ma 704) 8; let pt := wb s (at' ma 8)
  (hdrB s ma 8 ++ (List.range (wordVal s (at' ma 16) 8)).map (fun i ↦ (wb s (at' pt (8 * i)), 2097152)) ++ ProverAsm.Runtime.HashTable.block 32 ctrl mask ++ linkB s ctrl mask ++ hdrB s (at' ma 24) 4 ++ gpowB s (at' ma 48) ++
    hdrB s ra 40 ++ hdrB s (at' ra 24) 4 ++ rowSetB s (at' ra 48) ++ hdrB s la 200)

/-- The counts of the objects that the lists walk are small. -/
def saneAt (s : Stop) (ma ra la : BitVec 64) : Bool :=
  decide (wordVal s (at' ma 16) 8 ≤ 2 ^ 16 ∧ wordVal s (at' ma 704) 8 < 2 ^ 26 ∧ wordVal s (at' la 16) 8 < 2 ^ 40) && Tbl.all.all fun tb ↦ decide (wordVal s (at' ra (48 + tb.H + 16)) 8 ≤ 2 ^ 16)

/-- What the outputs own, by the headers that `finish` uses: the counts, the rows, the fixups, the overlay's table, the lanes. -/
def outB (s : Stop) : List Blk :=
  (Fin.base s, 584 * Fin.L s) :: (List.range (Fin.L s)).flatMap fun j ↦ let o := Fin.out s j
    hdrB s (at' o 24) 4 ++ rowSetB s (at' o 48) ++ hdrB s (at' o 312) 12 ++ ProverAsm.Runtime.HashTable.block 48 (wb s (at' o 408)) (wordVal s (at' o 416) 8) ++ hdrB s (at' o 560) 200

section
variable [Kraken.Labels]

def res (e : Stop) : BitVec 64 := e.reg .rdi
def pl (e : Stop) : BitVec 64 := e.reg .rsi
def ma (e : Stop) : BitVec 64 := e.reg .rdx
def ra (e : Stop) : BitVec 64 := e.reg .rcx
def la (e : Stop) : BitVec 64 := e.reg .r8
def stk0 (e : Stop) : Blk := (e.reg .rsp - BitVec.ofNat 64 S0, S0 + 8)
def objs (e : Stop) : List Blk := [(res e, 104), (ma e, 768), (ra e, 288), (la e, 24)]
def bl0 (e : Stop) : List Blk := objB e (ma e) (ra e) (la e)
def walkW (e : Stop) : List Blk := objs e ++ bl0 e

/-- `TableMem`. -/
def tableR (s : Stop) : List Blk := let a := addrOf ProverX64V3Clmul.Hints.tableLabel
  (a, 664) :: if wordVal s (at' a 656) 4 = 0 then gpowB s a else []

def siteW (R : Rec) (s : Stop) : List Blk := (Fin.it s, 1) :: scrR s ++ if 2 ≤ s.threadCount then poolRanges s ++ lateRanges R s else []

/-- What `c.E` reads. -/
def envR : List Blk := [(addrOf topologyLabel, topoBytes)]

/-- `ConstArea` and data memory, for `c.S + segRunFrame` bytes of stack. -/
def areaB (R : Rec) (e : Stop) (l : List Blk) : Bool := l.all (fun r ↦ mappedAtB e r.1 r.2 && noWrapB r.1 r.2 && offOwnB R e r) && sepB l [stk0 e]

/-- `RoPlaced`. -/
def roPlaced (R : Rec) (e : Stop) (l : List Blk) : Parts :=
  [("placed: areas", fun _ ↦ areaB R e l), ("placed: GOT", fun _ ↦ sepB l runtimeGotRanges), ("placed: WalkW", fun _ ↦ sepB l (walkW e)), ("placed: TABLE", fun _ ↦ sepB l (tableR e)),
    ("placed: what a dispatch writes", fun _ ↦ sepB l (siteW R e)), ("placed: what c.E reads", fun _ ↦ sepB l envR), ("placed: the live blocks", fun _ ↦ sepB l (liveL e))]

def bytesAt (s : Stop) (l : Label) (bs : List UInt8) : Bool := bytesB s (addrOf l) bs
def al16 (l : Label) : Bool := decide ((addrOf l).toNat % 16 = 0)
def pools (s : Stop) (ps : List (Label × List UInt8)) : Bool := ps.all fun p ↦ bytesAt s p.1 p.2 && al16 p.1

/-- A jump table's entry: the sign-extended word at `t + 4 j`, its target's distance from `t`. -/
def jtE (s : Stop) (t : Label) (j : Nat) (target : BitVec 64) : Bool :=
  let a := at' (addrOf t) (4 * j); mappedAtB s a 4 && decide (addrOf t + (BitVec.ofNat 32 (wordVal s a 4)).signExtend 64 = target)

/-- `EmptyGroupOk`. -/
def emptyB (R : Rec) (e : Stop) (rs : List Blk) : Bool :=
  let c := wb e (at' (ma e) 696); decide (wordVal e (at' (ma e) 704) 8 ≠ 0) ||
    (noWrapB c 16 && bytesB e c (List.replicate 16 0xFF) && offOwnB R e (c, 16) && gotApartB c 16 && sepB [(c, 16)] rs)

def runRoR : List Blk := ProverAsm.Statement.tableRegions runRoData

/-- `POOL` is not initialized at the entry: the call sets it up. -/
def cold (e : Stop) : Bool := decide (2 ≤ e.threadCount ∧ wordVal e (addrOf poolLabel + 8#64) 4 ≠ 0)

/-- The blocks that the setup of the pool in this call made (`pn` of `Ctx.rebase`): of the blocks live at `w`, after the setup, those that the pool's memory or its threads' records meet and that were not live at the entry. -/
def madeB (e w : Stop) : List Blk :=
  if cold e then let old := setOf (liveL e); let pool := poolRanges w ++ lineRanges w; (liveL w).filter fun b ↦ !old.contains (keyOf b) && !sepB [b] pool else []

/-- **The entry as the call `c` has it** (`Ctx.rebase`): where the call set the pool up, its threads are those of `w`, after the setup. `c.σ0` also has the blocks `madeB` live, which are not in this stop: each check that reads `c.σ0.live` takes them by
themselves. None of them is in `bl0`, whose blocks were live at the entry, so `own` and `bl0` are the entry's. -/
def based (e w : Stop) : Stop := if cold e then { e with threads := e.threads ++ w.threads.drop e.threads.length } else e

/-- No block of `l` is one that the pool needs (`SiteNeeds`). -/
def needsNo (s : Stop) (l : List Blk) : Bool :=
  let n := setOf (lineRanges s ++ if 2 ≤ s.threadCount then (s.pool, poolBytes) :: (s.workers, workerBytes * s.threadCount) :: (List.range s.threadCount).map fun i ↦ (s.threadRec i, threadBytes) else [])
  l.all fun b ↦ decide (b.2 = 0) || !n.contains (keyOf b)

/-- What the setup of the pool in this call writes: with `siteW` at the entry the one `W` of `c.E`. -/
def setupW (R : Rec) (e a : Stop) : List Blk :=
  if cold e then siteW R a ++ (addrOf poolLabel, poolStaticBytes) :: spawnStatics (e.tbs 0) else []

/-- What the clause `k` of the entry says of the setup besides: its blocks (`madeB`) are live in `c.σ0`, and `c.E` writes `setupW`. -/
def setupParts (k : String) (R : Rec) (e a : Stop) : Parts :=
  let apart : List Blk → Parts := fun l ↦ [("the setup's blocks", fun _ ↦ sepB l (madeB e a)), ("the setup's writes", fun _ ↦ sepB l (setupW R e a))]
  match k with
  | "rt" => [("the blocks that the call's setup of the pool made are live in c.σ0 and are not memory of the program at c.m0", fun _ ↦ (madeB e a).all fun b ↦ mappedAtB e b.1 b.2 && offOwnB R e b)]
  | "stackLive" => [("the setup's blocks", fun _ ↦ sepB [stk0 e] (madeB e a))]
  | "emptyLive" => [("the setup's blocks", fun _ ↦ emptyB R e (madeB e a))]
  | "wOk" => [("the setup's blocks", fun _ ↦ sepB (walkW e) (madeB e a))]
  | "segRo" => apart segRunRoRegions
  | "segPools" => apart SegWalk.segPoolRegions
  | "runRo" => [("the setup's writes", fun _ ↦ sepB runRoR (setupW R e a))]
  | "image" => apart (segRunRoRegions ++ SegWalk.segPoolRegions ++ runRoR)
  | _ => []

/-! ## `SegRunPre` at the entry -/

def segRunRoParts (e : Stop) : Parts :=
  [("SegWorkerVtAt", fun _ ↦ let v := addrOf SegRun.segWorkerVt; let c := (addrOf ExecuteRunClosure0.entryLabel).toNat
      wordAtB e v 8 0 && wordAtB e (at' v 8) 8 8 && wordAtB e (at' v 16) 8 8 && wordAtB e (at' v 24) 8 (addrOf ExecuteRunShim.entryLabel).toNat && wordAtB e (at' v 32) 8 c && wordAtB e (at' v vtableCall) 8 c),
    ("EmptyRawTableAt", fun _ ↦ let t := addrOf SegRun.Args.emptyTableLabel; wordAtB e t 8 (addrOf SegRun.Args.emptyGroupLabel).toNat && [8, 16, 24].all fun o ↦ wordAtB e (at' t o) 8 0),
    ("argsConsts", fun _ ↦ pools e SegRun.Args.argsConsts), ("ownLow", fun _ ↦ bytesAt e SegRun.ownLowLabel [0, 0, 1, 0]),
    ("FinishRoAt", fun _ ↦ wordAtB e (vtR Pool.FinishCall.Fix.fixVt).1 8 (Kraken.label! finishFixupsTrampoline).toBitVec.toNat && wordAtB e (vtR Pool.FinishCall.Cnt.cntVt).1 8 (Kraken.label! finishCountsTrampoline).toBitVec.toNat &&
      noWrapB (addrOf Pool.FinishCall.Fix.fixVt) (vtableCall + 8) && noWrapB (addrOf Pool.FinishCall.Cnt.cntVt) (vtableCall + 8) && (List.range 6).all (Fin.jtB e) && noWrapB Fin.jtR.1 24),
    ("AppendRoAt", fun _ ↦ Tbl.all.all (fun tb ↦ wordAtB e (vtSlot tb).1 8 (Kraken.label! tb.kind.trampoline).toBitVec.toNat && noWrapB tb.vt (vtableCall + 8)) && noWrapB tlsR.1 16 && wordAtB e (tlsR.1 + 8#64) 8 0),
    ("SegJtAt", fun _ ↦ [0, 1].all fun t ↦ (SegRun.segJtTargets t).zipIdx.all fun (l, j) ↦ jtE e (SegRun.segJtLabel t) j (Kraken.label! l).toBitVec)]

/-- `WalkMem.JtAt`, the code of `walk::<Mem>` placed at `k`. -/
def walkJtB (h : Host) (e : Stop) : Bool := letI : Host := h
  match placeOf ExecuteMem.code with
  | none => false
  | some k => [0, 1, 2].all fun t ↦ noWrapB (addrOf (WalkMem.jtLabel t)) (4 * WalkMem.jtSize t) && (List.range (WalkMem.jtSize t)).all fun j ↦ jtE e (WalkMem.jtLabel t) j (Host.addrOf (k + WalkMem.jtTarget t j)).toBitVec

def segKeys (h : Host) : List (String × (Rec → Stop → Parts) × String) := [
  ("rt", fun R e ↦ [("rt", fun _ ↦ rtPreB R e S0)], ""),
  ("df", fun _ e ↦ [("df", fun _ ↦ dfB e)], ""),
  ("align", fun _ e ↦ [("align", fun _ ↦ decide ((e.reg .rsp).toNat % 16 = 8))], ""),
  ("empty", fun R e ↦ [("empty", fun _ ↦ emptyB R e (objs e ++ stk0 e :: bl0 e ++ tableR e))], ""),
  ("emptyLive", fun R e ↦ [("emptyLive", fun _ ↦ emptyB R e (liveL e))], ""),
  ("live", fun _ e ↦ [("live", fun _ ↦ let l := setOf (liveL e); (bl0 e).all fun b ↦ l.contains (keyOf b))], ""),
  ("disj", fun _ e ↦ [("disj", fun _ ↦ sepSelfB (walkW e))], ""),
  ("res", fun _ e ↦ [("res", fun _ ↦ mappedAtB e (res e) 104)], ""),
  ("jt", fun _ e ↦ [("jt", fun _ ↦ walkJtB h e)], ""),
  ("wconsts", fun _ e ↦ [("the lookups", fun _ ↦ pools e [(WalkMem.lcpi1Label, Field.Inv.spillBytes), (WalkMem.lcpi0Label, WalkMem.lcpi0Bytes)]), ("the pools", fun _ ↦ pools e WalkMem.memLinkPools),
    ("KECCAK's", fun _ ↦ rcAtB e && [0, 8, 16].all (fun o ↦ wordAtB e (at' (addrOf WalkMem.zeroWordLabel) o) 8 0) && SegWalk.placeValueTables.all (Start.tableDataB e) &&
      ProverAsm.Model.Execute.keccakCells.zipIdx.all fun (p, c) ↦ wordAtB e (at' (addrOf WalkMem.cellPartsLabel) (16 * c)) 8 p.1 && wordAtB e (at' (addrOf WalkMem.cellPartsLabel) (16 * c + 8)) 8 p.2)], ""),
  ("roTable", fun _ e ↦ [("roTable", fun _ ↦ sepB WalkMem.roData (tableR e))], ""),
  ("constsTable", fun _ e ↦ [("constsTable", fun _ ↦ sepB WalkMem.constRegs (tableR e))], ""),
  ("ro", fun R e ↦ [("ro", fun _ ↦ areaB R e WalkMem.roData)], ""),
  ("objsMapped", fun _ e ↦ [("objsMapped", fun _ ↦ (objs e).all fun r ↦ mappedAtB e r.1 r.2)], ""),
  ("fpLt", fun _ e ↦ [("fpLt", fun _ ↦ decide (wordVal e (at' (ra e) 276) 4 < 268435456))], ""),
  ("pos", fun _ e ↦ [("pos", fun _ ↦ (bl0 e).all fun b ↦ decide (0 < b.2))], ""),
  ("consts", fun R e ↦ [("TABLE is linked", fun _ ↦ decide (0 < (addrOf ProverX64V3Clmul.Hints.tableLabel).toNat)), ("the lookups", fun _ ↦ pools e (ProverX64V3Clmul.Hints.lookupLabels.map (·, Field.Inv.spillBytes))), ("the areas", fun _ ↦ areaB R e WalkMem.constRegs), ("off TABLE", fun _ ↦ sepB WalkMem.constRegs [(addrOf ProverX64V3Clmul.Hints.tableLabel, 664)]),
    ("the vtable", fun _ ↦ wordAtB e (at' (addrOf ProverX64V3Clmul.Hints.vtableLabel) 32) 8 (Kraken.label! ProverX64V3Clmul.Hints.tableClosureLabel).toBitVec.toNat)], "FROBENIUS's 6144 bytes are not compared with the table"),
  ("table", fun R e ↦ [("TABLE's place", fun _ ↦ let a := addrOf ProverX64V3Clmul.Hints.tableLabel; areaB R e [(a, 664)] && gotApartB a 664), ("the Once word", fun _ ↦ let w := wordVal e (at' (addrOf ProverX64V3Clmul.Hints.tableLabel) 656) 4; decide (w = 0 ∨ w = 3)),
    ("its blocks", fun _ ↦ let l := setOf (liveL e); let b := (tableR e).drop 1; b.all (fun x ↦ l.contains (keyOf x)) && sepB b (stk0 e :: walkW e))], "the powers in a TABLE that is built are not compared"),
  ("wOk", fun R e ↦ let w := walkW e; let mine := setOf (bl0 e); [("not the runtime's, off the stack", fun _ ↦ w.all (offOwnB R e) && sepB w [stk0 e]), ("the other live blocks", fun _ ↦ sepB w ((liveL e).filter fun b ↦ !mine.contains (keyOf b))),
    ("TABLE", fun _ ↦ sepB w (tableR e)), ("the read-only data", fun _ ↦ sepB w (WalkMem.roData ++ WalkMem.constRegs ++ SegWalk.segPoolRegions))], "off what c.K reads: the kit's reads are not decoded"),
  ("wGot", fun _ e ↦ [("wGot", fun _ ↦ sepB (walkW e) runtimeGotRanges)], ""),
  ("errConsts", fun R e ↦ [("the strings", fun _ ↦ errConsts.all fun p ↦ bytesAt e p.1 p.2), ("their places", fun _ ↦ areaB R e errConstRegions && sepB errConstRegions (tableR e ++ walkW e))], "off what c.K reads: the kit's reads are not decoded"),
  ("pool", fun R e ↦ [("pool", fun _ ↦ topologyAtB e && envR.all (offOwnB R e))], ""),
  ("poolReads", fun _ e ↦ [("poolReads", fun _ ↦ sepB envR (stk0 e :: walkW e))], ""),
  ("poolNeeds", fun _ e ↦ [("poolNeeds", fun _ ↦ needsNo e (bl0 e))], ""),
  ("stackLive", fun _ e ↦ [("stackLive", fun _ ↦ sepB [stk0 e] (liveL e))], ""),
  ("planHead", fun R e ↦ [("planHead", fun _ ↦ mappedAtB e (pl e) 8 && offOwnB R e (pl e, 8) && sepB [(pl e, 8)] (stk0 e :: bl0 e))], ""),
  ("runRo", fun R e ↦ [("the tables", fun _ ↦ runRoData.all (Start.tableDataB e)), ("their places", fun _ ↦ areaB R e runRoR && sepB runRoR (walkW e ++ tableR e ++ siteW R e))], ""),
  ("segRo", fun R e ↦ segRunRoParts e ++ roPlaced R e segRunRoRegions ++ [("the static group and the seeds' pool", fun _ ↦ apartB (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16)], ""),
  ("segPools", fun R e ↦ [("the lookups", fun _ ↦ pools e [(SegWalk.overPoolLabel, SegWalk.poolBytes), (SegWalk.linkPoolLabel, SegWalk.poolBytes)]), ("UNWRITTEN", fun _ ↦ bytesAt e SegWalk.unwrittenLabel (List.replicate 32 0)), ("the cache's and the walk's", fun _ ↦
    pools e SegWalk.cachePools && pools e SegWalk.segConsts && sepSelfB (ProverAsm.Runtime.HashTable.poolRegions SegWalk.cachePools))] ++ roPlaced R e SegWalk.segPoolRegions, ""),
  ("rowsAligned", fun _ e ↦ [("rowsAligned", fun _ ↦ Tbl.all.all fun tb ↦ let h := at' (ra e) (48 + tb.H); let p := wb e (at' h 8); decide (p ≠ 0 ∧ p.toNat % 8 = 0) && (List.range (wordVal e (at' h 16) 8)).all fun c ↦ decide ((wb e (centry p c + 8#64)).toNat % 8 = 0))], ""),
  ("hole", fun _ e ↦ [("hole", fun _ ↦ holeB e)], "") ]
/-! ## `Layout` -/

def baseR (e : Stop) : List Blk :=
  [(e.reg .rsp - 2448#64, 2456), (res e, 104), (pl e, 48), (ma e, 768), (ra e, 288), (la e, 24)] ++ ["malloc", "free", "calloc", "bcmp"].map (fun l ↦ (gotAddr l, 8)) ++
    [(addrOf ".LCPI485_0", 16), (addrOf ".LCPI485_1", 16), (addrOf topologyLabel, 20)]

def layoutKeys : List (String × (Rec → Stop → Parts) × String) := [
  ("noWrap", fun _ e ↦ [("noWrap", fun _ ↦ (baseR e).all fun r ↦ noWrapB r.1 r.2)], ""),
  ("mapped", fun _ e ↦ [("mapped", fun _ ↦ (baseR e).all fun r ↦ mappedAtB e r.1 r.2)], ""),
  ("apart", fun _ e ↦ [("apart", fun _ ↦ let l := baseR e; [0, 1, 3, 4, 5].all fun i ↦ (List.range l.length).all fun j ↦ i == j || match l[i]?, l[j]? with | some a, some b => apartB a.1 a.2 b.1 b.2 | _, _ => false)], ""),
  ("align", fun _ e ↦ [("align", fun _ ↦ decide ((e.reg .rsp).toNat % 16 = 8))], ""),
  ("lcpi", fun _ _ ↦ [("lcpi", fun _ ↦ al16 ".LCPI485_0" && al16 ".LCPI485_1")], ""),
  ("runRo0", fun R e ↦ [("runRo0", fun _ ↦ runRoR.all (fun r ↦ mappedAtB e r.1 r.2 && offOwnB R e r) && sepB runRoR (bl0 e))], ""),
  ("entry0", fun R e ↦ [("entry0", fun _ ↦ let l : List Blk := [(pl e, 48), (addrOf topologyLabel, 20)]; l.all (fun r ↦ mappedAtB e r.1 r.2 && offOwnB R e r) && sepB l (bl0 e))], ""),
  ("planHeadOff", fun _ e ↦ [("planHeadOff", fun _ ↦ sepB [(pl e, 8)] [stk0 e])], ""),
  ("runOff", fun _ e ↦ [("runOff", fun _ ↦ sepB [(ra e, 288)] (WalkMem.roData ++ WalkMem.constRegs ++ errConstRegions ++ runRoR ++ segRunRoRegions ++ SegWalk.segPoolRegions))], "off what c.K and the workers' kit read: not decoded"),
  ("hole", fun _ e ↦ [("hole", fun _ ↦ holeB e)], "") ]

/-! ## The pool at the cut -/

def objsAt (e : Stop) : List Blk := objs e
/-- The blocks `lv` at the cut: the objects' and, at `finish`'s start, the outputs'. -/
def lvAt (e a : Stop) (fin : Bool) : List Blk := objB a (ma e) (ra e) (la e) ++ if fin then outB a else []

def quietB (R : Rec) (a : Stop) (l : List Blk) : Bool := stillB R a l && sepB l ((a.workerIdCell, 8) :: staticsR ++ if 2 ≤ a.threadCount then threadRoRanges else [])

def siteKeys (fin : Bool) : List (String × (Rec → Stop → Stop → Parts) × String) := [
  ("toPoolSite", fun R e a ↦ (passCtxKeys.flatMap fun k ↦ (k.2 R a).map fun p ↦ ("ctx." ++ p.1, p.2)) ++
    [("ready", fun _ ↦ poolReadyB R a), ("image", fun _ ↦ sepB ((Fin.it a, 1) :: staticsR ++ if 2 ≤ a.threadCount then threadRoRanges ++ startStatics.map (fun l ↦ (addrOf l.1, l.2)) else []) (liveL a)),
      ("objs", fun _ ↦ quietB R a (objsAt e)), ("ro", fun _ ↦ stillB R a segRunRoRegions && sepB segRunRoRegions ((a.workerIdCell, 8) :: staticsR)),
      ("blks", fun _ ↦ saneAt a (ma e) (ra e) (la e) && needsNo a (lvAt e a fin)), ("table", fun _ ↦ quietB R a (tableR a))], ""),
  ("inTask", fun _ _ a ↦ [("inTask", fun _ ↦ wordAtB a (Fin.fw a 64) 8 (Fin.it a).toNat)], ""),
  ("clear", fun _ _ a ↦ [("clear", fun _ ↦ wordAtB a (Fin.it a) 1 0)], "") ]

/-- `HeadSlots`. -/
def slotsParts (e a : Stop) : Parts :=
  let w := fun (o : Nat) ↦ wordVal e (at' (pl e) o) 8
  [(8, (ma e).toNat), (120, (ra e).toNat), (272, (la e).toNat), (320, (res e).toNat), (440, (pl e).toNat), (1016, w 8), (760, w 16), (752, w 40), (1008, w 32), (976, (at' (ma e) 696).toNat), (656, (at' (ma e) 48).toNat), (968, (at' (ma e) 728).toNat),
    (1000, (at' (ra e) 24).toNat), (992, (at' (ra e) 48).toNat), (64, (Fin.it a).toNat), (744, 0), (984, 36028797018963966), (432, (addrOf ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331").toNat)].map fun (o, v) ↦ (s!"the word at {o}", fun _ ↦ wordAtB a (Fin.fw a o) 8 v)

/-- The threads at `a` are those at `w`, after the setup. A worker that has not set its handle at `w` may have set it since: `c.σ0.thr` has that handle already, for a pool is ready whether a worker has set the handle that the state names or none (`PoolReady`). -/
def startedLater (w a : Stop) : Bool :=
  a.threads.map (·.fsBase) == w.threads.map (·.fsBase) && decide (a.threadCount = w.threadCount ∧ a.pool = w.pool ∧ a.workers = w.workers) &&
    (List.range w.threadCount).all fun i ↦ !w.started i || (a.started i && a.threadRec i == w.threadRec i)

/-- `Base c i σ lv tb st`, but `Sofar`'s clauses on the kit and the environment. -/
def baseParts (R : Rec) (e w a : Stop) (fin : Bool) : Parts :=
  let free : List Blk := ((stk0 e).1, S0) :: walkW e ++ siteW R e ++ tableR a ++ setupW R e w; let bl := bl0 e; let lv := lvAt e a fin
  [("rsp", fun _ ↦ decide (Fin.R a = e.reg .rsp - 2440#64)), ("df", fun _ ↦ dfB a),
    ("saved", fun _ ↦ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].zipIdx.all (fun (r, i) ↦ wordAtB a (Fin.fw a (2392 + 8 * i)) 8 (e.reg r).toNat) && wordAtB a (Fin.fw a 2440) 8 (wordVal e (e.reg .rsp) 8)),
    ("sofar.same", fun _ ↦ let new := if cold e then e.tlsRanges.filter (fun r ↦ !mappedAtB e r.1 r.2) else []; Append.sameB R e e a (new ++ free) (bl ++ lineRanges e)), ("sofar.kept", fun _ ↦ Append.keptB' R e a), ("sofar.threads", fun _ ↦ if cold e then startedLater w a else Append.threadsB e a), ("sofar.own", fun _ ↦ ownB R e a), ("sofar.got", fun _ ↦ rtPreB R a 8),
    ("sofar.swap: what is gone", fun _ ↦ let l := setOf (bl ++ lineRanges e); (goneB e a).all fun b ↦ l.contains (keyOf b)), ("sofar.swap: lv is live", fun _ ↦ let l := setOf (liveL a); lv.all fun b ↦ decide (b.2 = 0) || l.contains (keyOf b)),
    ("sofar.hole", fun _ ↦ holeB a), ("sofar.pool", fun _ ↦ topologyAtB a), ("sofar.stackLive", fun _ ↦ sepB [stk0 e] (liveL a)), ("sofar.objsOff", fun _ ↦ sepB (objs e) [stk0 e]), ("sofar.objsLive", fun _ ↦ sepB (objs e) (liveL a)),
    ("sofar.reads", fun _ ↦ let r := envR; r.all (fun x ↦ mappedAtB a x.1 x.2 && offOwnB R a x) && sepB r [stk0 e])]

def sitePool (R : Rec) (e w0 a : Stop) : Parts :=
  [("fit", fun _ ↦ decide (BitVec.ofNat 64 a.scratches.off = addrOf scratchDtpoffLabel)), ("wr", fun _ ↦ let w := siteW R e ++ setupW R e w0; let b := bl0 e; (siteW R a).all fun r ↦ decide (r.2 = 0) || w.contains r || b.contains r || runtimeOrFreshB R e r),
    ("named", fun _ ↦ decide (a.threadCount < 2) || !sepB [(addrOf poolLabel, 1)] (siteW R e ++ setupW R e w0) ||
      wordAtB e (addrOf poolLabel) 8 a.pool.toNat && wordAtB e (addrOf poolLabel + 8#64) 4 0 && wordAtB e (a.pool + BitVec.ofNat 64 poolWorkers) 8 a.workers.toNat)]

/-- `LinksStatic`. -/
def linksB (e a : Stop) : Bool := decide (wordVal a (at' (ma e) 704) 8 ≠ 0) || decide (wb a (at' (ma e) 696) = addrOf SegRun.Args.emptyGroupLabel)

end

/-! ## The premises -/

def ghosts : String := "c: the entry's registers; bl0, tb0: by the objects' headers; c: the entry's, or rebased where the call sets the pool up (Ctx.rebase; pn: the pool's new blocks at directive 2028); σ: Stop.σP, the other threads' stacks the runtime's; c.S = 16384 (a choice); c.E: the pool's"

/-- The stop after the pool's setup, if the call makes one: the entry of the segments' dispatch (`ColdJoin.entry`). -/
def setupId : String := "segments_run@2028"

/-- A premise on the entry, the stop `setupId` and a cut, by its parts; `left` what the parts do not say. -/
def runP (e a key left : String) (f : Host → Rec → Stop → Stop → Stop → Parts) : Premise :=
  { name := key, stops := [e, setupId, a], proved := false, check := fun c ↦ c.at e fun e0 ↦ c.at setupId fun w0 ↦ c.at a fun a0 ↦ c.onHost fun h ↦ letI : Host := h
      let w1 := (w0.quiet).keepRseq e0; let a1 := (a0.quiet).keepRseq e0; let e1 := based e0.quiet w1
      let inCall := fun (t : Stop) ↦ fits t.dataRegions && decide (t.reg .rsp = e1.reg .rsp - 2440#64 ∧ wordVal t (Fin.fw t 120) 8 = (ra e1).toNat)
      let ok := fits e1.dataRegions && inCall w1 && inCall a1 && saneAt e1 (ma e1) (ra e1) (la e1)
      if !ok then (.fails "the stops are of two calls, or a count passes the bound", ghosts) else
      let bad := (f h c.rcd e1 w1 a1).filterMap fun p ↦ if p.2 () then none else some p.1
      if !bad.isEmpty then (.fails (", ".intercalate (bad.take 12)), ghosts) else if left.isEmpty then (.holds, ghosts) else (.notChecked s!"the rest holds; left: {left}", ghosts) }

def openP (key why : String) : Premise := .notChecked key s!"open: {why}"

def layoutP (e a pre : String) : List Premise := ["noWrap", "mapped", "apart", "align", "lcpi", "runRo0", "entry0", "planHeadOff", "runOff", "hole"].map fun k ↦
  runP e a (pre ++ k) (if k = "runOff" then "off what c.K and the workers' kit read: not decoded" else "") fun h R s _ _ ↦ letI : Host := h; match layoutKeys.lookup k with | some (f, _) => f R s | none => [("no such clause", fun _ ↦ false)]

/-- All of `Layout` at once (`EntryFacts.layout`). -/
def layoutAll (e a key : String) : Premise := runP e a key "runOff, off what c.K and the workers' kit read: not decoded" fun h R s _ _ ↦ letI : Host := h; layoutKeys.flatMap fun k ↦ k.2.1 R s

/-- `EntryHeld`. -/
def heldP (e a key : String) : Premise := runP e a key "the powers in a TABLE that is built are not compared" fun h R s w _ ↦ letI : Host := h
  segRunRoParts s ++ [("live", fun _ ↦ sepB segRunRoRegions (liveL s ++ madeB s w))] ++ match (segKeys h).lookup "table" with | some (f, _) => f R s | none => []

/-- `PoolHeld`. -/
def poolHeld (e a : String) (pre : String) : List Premise := ["fit", "wr", "named"].map fun k ↦ runP e a (pre ++ k) "" fun h R s w t ↦ letI : Host := h; (sitePool R s w t).filter (·.1 == k)

/-- What `Leave.EntryPre` has of `SegRunPre`, and its own clauses. -/
def entryPre (e a : String) : List Premise :=
  ["df", "align", "shared", "planWF", "ins", "readsGot", "image", "imageStat", "readsStat", "disj", "ro", "consts", "table", "tabOff", "errConsts", "roReads", "noPrint", "planHead", "runRo", "segRo", "segPools", "hole"].map fun k ↦
    if ["shared", "planWF", "ins", "readsGot", "readsStat", "roReads", "noPrint"].contains k then openP ("EntryPre." ++ k) "the decoded plan or the kit's reads: not read from the record" else
    let left := match k with | "consts" | "image" => "FROBENIUS's 6144 bytes are not compared with the table" | "table" => "the powers in a TABLE that is built are not compared" | "errConsts" => "off what c.K reads: the kit's reads are not decoded" | _ => ""
    runP e a ("EntryPre." ++ k) left fun h R s w _ ↦ letI : Host := h
      setupParts k R s w ++ match k with
      | "disj" => [("disj", fun _ ↦ sepSelfB (objs s))]
      | "image" => ["wconsts", "consts", "errConsts", "runRo", "segRo", "segPools", "jt"].flatMap fun k ↦ match (segKeys h).lookup k with | some (f, _) => f R s | none => []
      | "imageStat" => [("imageStat", fun _ ↦ areaB R s segRunImageRegions && sepB segRunImageRegions (walkW s))]
      | "tabOff" => [("tabOff", fun _ ↦ sepB [(addrOf ProverX64V3Clmul.Hints.tableLabel, 664)] (bl0 s))]
      | _ => match (segKeys h).lookup k with | some (f, _) => f R s | none => [("no such clause", fun _ ↦ false)]

def atSite (e a : String) (fin : Bool) : List Premise := ["toPoolSite", "inTask", "clear"].map fun k ↦ (if k = "toPoolSite" then Premise.onRecords else id) <|
  runP e a ("AtSite." ++ k) (if k = "toPoolSite" && !fin then "the blocks of the outputs and the cursors (own)" else "") fun h R s _ t ↦ letI : Host := h; match (siteKeys fin).lookup k with | some (f, _) => f R s t | none => [("no such clause", fun _ ↦ false)]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.RunE
