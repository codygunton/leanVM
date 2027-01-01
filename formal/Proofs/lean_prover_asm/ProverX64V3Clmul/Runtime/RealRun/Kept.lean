module

public import ProverX64V3Clmul.Runtime.RealRun.CallImage
public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Contract.Prove.ReadyStateDef

/-!
# The state that a call of Prove leaves, at a stop

`KeptState σ tb off M t m` (`Execute/ExecOnce/LaterCall.lean`) at the return of a call with a pool, and what the pool's threads and the caller change up to the next entry.

**The ghosts**, at the first call's return `s`:
- `σ`: `Stop.σP` of `s.quiet`: the workers' stacks are the runtime's, since a worker that wakes up or goes to sleep writes its stack, and no text gives other room for it;
- `T`, `pool`, `wp`, `sc`: as `Pool.lean` reads them; `tb`: the thread's FS base; `off`: `SCRATCH`'s `@DTPOFF`;
- `M`: the bytes of `heldRanges`: the pool's memory, the scratches, the threads' words and records, the dispatcher's own thread-locals, and `TABLES`' buffers;
- `t`: `none` if `TABLE`'s `Once` word is `3`. If it is `0`, the header's blocks (`tableBlocks`).

- `keptParts`: each field of `KeptState` with its parts; `namesParts`: `PoolNames`, by its clauses;
- `lateParts`: `Late` from `s` to the second entry `s2`, whose memory is taken with the caller's own stack as at `s`: `Between` has the caller's writes as a step of their own;
- `callerParts`: that step, `CallerKeeps`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage (proveImageAll readyStatics dlogTableLabel)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul.Hints (tableBytes onceOff indexOff coarseOff)

@[expose] public section

section
variable [Kraken.Labels]

def staticRanges (l : List (Label × Nat)) : List (BitVec 64 × Nat) := l.map fun x ↦ (addrOf x.1, x.2)

/-- The workers' records, the thread-locals that a start writes, and their `WORKER_ID`s (`LateOwn`). -/
def lateOwnRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  let ws := (List.range s.threadCount).filter (0 < ·)
  ws.flatMap (fun i ↦ ((s.σP R).thr i, threadBytes) :: startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2)) ++ ws.map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)

/-- **The bytes that the clause of `PoolNames` speaks of**: `PoolMem`, the scratches, the threads' words, `LateOwn`. -/
def poolHeldRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  poolRanges s ++ s.scratches.regions s.threadCount ++ (List.range s.threadCount).flatMap (wordRanges s) ++ if 2 ≤ s.threadCount then lateOwnRanges R s else []

/-- `OwnThread`. -/
def ownThreadRanges (s : Stop) : List (BitVec 64 × Nat) :=
  let tb := s.tbs 0
  [(scratchCell tb scratchOff, scratchCellBytes), (s.workerIdCell, 8), (tb + addrOf inTaskDtpoffLabel, 1), (spawnHooksCell tb, 16)]

/-- **`M`.** -/
def heldRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := poolHeldRanges R s ++ ownThreadRanges s ++ gPowBlocksOf s

/-- `Still`. -/
def stillRanges (s : Stop) : List (BitVec 64 × Nat) := gPowBlocksOf s ++ staticRanges readyStatics ++ [(spawnHooksCell (s.tbs 0), 16)]

def tableRange : BitVec 64 × Nat := (addrOf dlogTableLabel, tableBytes)

/-- `TABLE` is not built. -/
def tableColdB (s : Stop) : Bool := wordAtB s (addrOf dlogTableLabel + BitVec.ofNat 64 onceOff) 4 3

/-- The blocks that `TABLE`'s header names, if it is built: the strides', and each index's slots and tags. -/
def tableBlocks (s : Stop) : List (BitVec 64 × Nat) :=
  if tableColdB s then [] else
    let w := fun o ↦ wordVal s (addrOf dlogTableLabel + BitVec.ofNat 64 o) 8; let p := fun o ↦ BitVec.ofNat 64 (w o)
    (p 8, 8 * w 0) :: [indexOff, coarseOff].flatMap fun o ↦ [(p (o + 8), 16 * w o), (p (o + 32), w (o + 24))]

/-- `PoolProg`. -/
def poolProgRanges (s : Stop) : List (BitVec 64 × Nat) :=
  dispatchRanges s ++ [panicRange, (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ threadRoRanges ++ staticRanges startStatics

/-- `PoolPlaces`. -/
def placesParts (R : Rec) (s : Stop) : Parts :=
  let T := s.threadCount; let ws := (List.range T).filter (0 < ·); let cells := ws.map fun i ↦ (scratchCell (s.tbs i) scratchOff, scratchCellBytes)
  let ids := (List.range T).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)
  [("start", fun _ ↦ regionsApartB (startRanges R s) ids && ids.all fun r ↦ noWrapB r.1 r.2),
    ("lines", fun _ ↦ regionsApartB (lineRanges s) (poolRanges s ++ ws.map fun i ↦ ((s.σP R).thr i, threadBytes))),
    ("cells", fun _ ↦ regionsApartB cells (poolProgRanges s)), ("words", fun _ ↦ regionsApartB (cells ++ ws.flatMap (wordRanges s)) (topoStatics (s.tbs 0) ++ spawnStatics (s.tbs 0)))]

/-- **`PoolNames`**: the clause says that the pool's bytes are in `M` (they are, by its choice) and off `Still`. -/
def namesParts (R : Rec) (s : Stop) : Parts :=
  [("PoolReady", fun _ ↦ poolReadyB R s && s.startedB)] ++ (placesParts R s).map (fun p ↦ ("PoolPlaces." ++ p.1, p.2)) ++
    [("off Still", fun _ ↦ regionsApartB (poolHeldRanges R s) (stillRanges s))]

def imageRanges (s : Stop) : List (BitVec 64 × Nat) := (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells (s.tbs 0)

/-- **The fields of `KeptState`**: field, part, check. -/
def keptParts (R : Rec) (s : Stop) : List (String × Parts) :=
  let live := (s.liveBV).getD []; let M := heldRanges R s; let st := staticRanges startStatics; let ro := execObjs.readOnly
  [("ready", [("topology", fun _ ↦ topologyAtB s && decide (s.threadCount < 2 ^ 64))] ++ namesParts R s ++
      [("starts", fun _ ↦ st.all (fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2 && offOwnB R s r) && regionsApartB st live), ("tables", fun _ ↦ gPowTablesB R s), ("panic", fun _ ↦ noPanicB s),
        ("env", fun _ ↦ wordAtB s (addrOf envLockLabel) 4 0), ("random", fun _ ↦ randomStaticsB s), ("inTask", fun _ ↦ wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)]),
    ("safe", [("not the runtime's", fun _ ↦ M.all (offOwnB R s)), ("GotApart", fun _ ↦ regionsApartB M runtimeGotRanges), ("off the image", fun _ ↦ regionsApartB M (proveImageAll.fixed ++ proveImageAll.writable))]),
    ("map", [("mapped", fun _ ↦ M.all fun r ↦ mappedAtB s r.1 r.2)]),
    ("image", [("mapped", fun _ ↦ (imageRanges s).all fun r ↦ mappedAtB s r.1 r.2), ("not the runtime's", fun _ ↦ (imageRanges s).all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB (imageRanges s) live)]),
    ("hole", [("unmapped", fun _ ↦ fits s.dataRegions && holeB s)]),
    ("file", (fileParts s proveImageAll).filter (·.1.startsWith "FileAt")), ("loader", (fileParts s proveImageAll).filter (·.1.startsWith "LoaderAt")),
    ("execFile", (fileParts s execObjs).filter (·.1.startsWith "FileAt")),
    ("table", [("place", fun _ ↦ mappedAtB s tableRange.1 tableRange.2 && noWrapB tableRange.1 tableRange.2 && offOwnB R s tableRange && gotApartB tableRange.1 tableRange.2),
      ("the Once word is 3 or 0", fun _ ↦ tableColdB s || wordAtB s (addrOf dlogTableLabel + BitVec.ofNat 64 onceOff) 4 0), ("its blocks are live", fun _ ↦ (tableBlocks s).all fun b ↦ live.contains b)]),
    ("tableApart", [("apart", fun _ ↦ regionsApartB M (tableRange :: tableBlocks s))]), ("keys", [("apart", fun _ ↦ regionsApartB M [(s.tbs 0 + addrOf keysDtpoffLabel, 24)])]),
    ("objects", [("off M", fun _ ↦ regionsApartB M ro), ("mapped", fun _ ↦ ro.all fun r ↦ mappedAtB s r.1 r.2), ("not the runtime's", fun _ ↦ ro.all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB ro live)])]

/-- The dispatcher's stack: the caller's own writes between the two calls are there. -/
def callerRange (s : Stop) : BitVec 64 × Nat := (BitVec.ofNat 64 s.thread.stackLo, s.thread.stackHi - s.thread.stackLo)

/-- `LateFree`: what a worker's start writes, the `WORKER_ID`s, and the array's entries but the dispatcher's. -/
def lateFreeRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := lateRanges R s ++ [(s.workers + BitVec.ofNat 64 workerBytes, workerBytes * (s.threadCount - 1))]

/-- The memory of `s2` is that of `s`, but the runtime's at `s`, what was not data memory there, and the regions `free`. -/
def sameButB (R : Rec) (s s2 : Stop) (free : List (BitVec 64 × Nat)) : List (String × (Unit → Bool)) :=
  let own := s.ownRanges R; let live := s.liveBV.getD []
  [("the program's regions and the stack", fun _ ↦ s.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own.contains r || sameOffB s s2 free r.1 r.2),
    ("the live blocks", fun _ ↦ live.all fun b ↦ sameOffB s s2 free b.1 b.2), ("the threads' variables", fun _ ↦ s.tlsRanges.all fun r ↦ sameOffB s s2 free r.1 r.2)]

/-- **The fields of `Late`** from `s` to `s2`, the caller's own stack taken as at `s`. -/
def lateParts (R : Rec) (s s2 : Stop) : List (String × Parts) :=
  let T := s.threadCount
  [("rt", [("LiveApart, GotSlots", fun _ ↦ rtPreB R s2 8)]), ("live", [("the same blocks", fun _ ↦ decide (s2.liveBV = s.liveBV))]),
    ("threads", [("tls", fun _ ↦ s2.threads.map (·.fsBase) == s.threads.map (·.fsBase)), ("thr", fun _ ↦ (List.range T).all fun i ↦ decide ((s2.σP R).thr i = (s.σP R).thr i))]),
    ("own", [("regions", fun _ ↦ (s2.ownRanges R).all (runtimeOrFreshB R s)), ("the threads' variables", fun _ ↦ s.tlsRanges.all s2.tlsRanges.contains)]),
    ("kept", [("the regions", fun _ ↦ s.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); (s.ownRanges R).contains r || mappedAtB s2 r.1 r.2)]),
    ("same", sameButB R s s2 (callerRange s :: lateFreeRanges R s)), ("hole", [("unmapped", fun _ ↦ fits s2.dataRegions && holeB s2)]),
    ("woken", [("handles", fun _ ↦ (List.range T).all fun i ↦ !s.started i || s2.started i && s2.threadRec i == s.threadRec i)]), ("ids", [("WorkerIdsSet", fun _ ↦ workerIdsSetB s2)])]

/-- How many bytes of `LateFree` changed from `s` to `s2`. -/
def lateChanged (R : Rec) (s s2 : Stop) : Nat :=
  (lateFreeRanges R s).foldl (fun n r ↦ n + ((List.range r.2).filter fun i ↦ let a := (r.1 + BitVec.ofNat 64 i).toNat; byteAt s.dataRegions a != byteAt s2.dataRegions a).length) 0

/-- **`KeptByte`**: `M`, `TABLE`, the live blocks with a byte of them, and the image. -/
def keptByteRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  let K := heldRanges R s ++ tableRange :: tableBlocks s
  K ++ ((s.liveBV.getD []).filter fun b ↦ !regionsApartB [b] K) ++ imageRanges s

/-- **The caller's step** (`CallerKeeps.quiet`, from the state after the late step): its stack is off the kept bytes. -/
def callerParts (R : Rec) (s : Stop) : Parts := [("the caller's stack is off the kept bytes", fun _ ↦ regionsApartB [callerRange s] (keptByteRanges R s ++ execObjs.readOnly))]

end

end

end ProverX64V3Clmul.Runtime.RealRun
