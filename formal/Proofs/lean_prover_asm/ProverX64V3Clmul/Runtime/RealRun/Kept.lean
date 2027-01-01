module

public import ProverX64V3Clmul.Runtime.RealRun.CallImage
public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Contract.Prove.ReadyStateDef

/-!
# The state that a call of Prove leaves, at a stop

`KeptState σ tb off M t m` (`Execute/ExecOnce/LaterCall.lean`) at the return of a call with a pool, and what the pool's threads and the caller change up to the next entry.

**The ghosts**, at the first call's return `s`:
- `σ`: `Stop.σP` of `s.quiet`: the workers' stacks are the runtime's, since a worker that wakes up or goes to sleep writes its stack, and no text gives other room for it. The blocks of the workers' spawns are
  the runtime's too (`spawnBlocks`). The second call's objects are the caller's, and not the runtime's (`laterOwn`). `σ.thr`: `recordsOf`;
- `T`, `pool`, `wp`, `sc`: as `Pool.lean` reads them; `tb`: the thread's FS base; `off`: `SCRATCH`'s `@DTPOFF`;
- `M`: the bytes of `heldRanges`: the pool's memory, the scratches, the threads' words and records, the dispatcher's own thread-locals, and `TABLES`' buffers;
- `t`: `none` if `TABLE`'s `Once` word is `3`. If it is `0`, the header's blocks (`tableBlocks`).

- `keptParts`: each field of `KeptState` with its parts; `namesParts`: `PoolNames`, by its clauses;
- `lateParts`: `Late` from `s` to the second entry `s2`, whose memory is taken with the caller's own stack as at `s`: `Between` has the caller's writes as a step of their own;
- `callerParts`: that step, `CallerKeeps`.

**The lemmas** are in `KeptOf.lean`: these checks give `KeptState`, `PoolNames` and `Late`. `KeptState` is for a stop where `TABLE` is not built: no check compares a built table with the model's.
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

/-- **`σ.thr`**: the record of each worker. A worker that has set its handle at `s` has it there. One that sets it by `s2` has it there. For the others, each takes one of the live blocks of
a record's size that are left: a choice, as the array does not name them. -/
def recordsOf (s s2 : Stop) : List (BitVec 64) :=
  let T := s.threadCount
  let known := (List.range T).map fun i ↦ if i = 0 then none else if s.started i then some (s.threadRec i) else if s2.started i then some (s2.threadRec i) else none
  let rest := ((s.liveBV.getD []).filter fun b ↦ b.2 == threadBytes && !known.contains (some b.1)).map (·.1)
  (known.zipIdx.foldl (fun (acc : List (BitVec 64) × List (BitVec 64)) x ↦
    match x.1 with
    | some a => (acc.1 ++ [a], acc.2)
    | none => if x.2 = 0 then (acc.1 ++ [0], acc.2) else (acc.1 ++ [acc.2.headD 0], acc.2.tail)) ([], rest)).1

/-- The workers but the dispatcher. -/
def othersOf (s : Stop) : List Nat := (List.range s.threadCount).filter (0 < ·)

/-- `StartMem`, the workers' records `rs`. -/
def startOf (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) :=
  (othersOf s).flatMap (fun i ↦ (rs.getD i 0, threadBytes) :: startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2)) ++ staticRanges startStatics

def idRangesOf (s : Stop) : List (BitVec 64 × Nat) := (othersOf s).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)

/-- `LateMem`. -/
def lateOf (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) := startOf rs s ++ idRangesOf s

/-- The workers' records, the thread-locals that a start writes, and their `WORKER_ID`s (`LateOwn`). -/
def lateOwnRanges (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) :=
  (othersOf s).flatMap (fun i ↦ (rs.getD i 0, threadBytes) :: startLocals.map fun l ↦ (s.tbs i + addrOf l.1, l.2)) ++ idRangesOf s

/-- **`PoolReady`**, as `poolReadyB` has it, but with the records `rs`, so that a worker may not have started. For two threads or more. -/
def readyParts (rs : List (BitVec 64)) (R : Rec) (s : Stop) : Parts :=
  let T := s.threadCount; let L := s.liveBV.getD []; let a := (s.workers, workerBytes * T); let late := lateOf rs s
  [("TopologyAt", fun _ ↦ topologyAtB s), ("PoolPre", fun _ ↦ decide (2 ≤ T) && poolPreB R s),
    ("PoolLive", fun _ ↦ L.contains (s.pool, poolBytes) && L.contains a && (othersOf s).all (fun i ↦ let b := (rs.getD i 0, threadBytes); L.contains b && decide (b ≠ a) && decide (b.1.toNat % 8 = 0)) &&
      (List.range T).all fun i ↦ !s.started i || (L.contains (s.threadRec i, threadBytes) && decide ((s.threadRec i, threadBytes) ≠ a) && (i == 0 || s.threadRec i == rs.getD i 0))),
    ("WORKER_ID", fun _ ↦ wordAtB s s.workerIdCell 8 0 && noWrapB s.workerIdCell 8), ("TlsScratch", fun _ ↦ tlsScratchB R s), ("POOL", fun _ ↦ mappedAtB s (addrOf poolLabel) poolStaticBytes && noPanicB s),
    ("CellsGot", fun _ ↦ cellsGotB s), ("LateOff", fun _ ↦ regionsApartB late ([(s.pool, poolBytes), a] ++ dispatchRanges s ++ [panicRange])),
    ("IN_TASK, the threads, ThreadRo", fun _ ↦ regionsApartB late [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] && (othersOf s).all (fun i ↦ decide (s.tbs i ≠ 0)) && regionsApartB threadRoRanges (poolRanges s ++ late)),
    ("WorkerIdsSet", fun _ ↦ workerIdsSetB s)]

/-- **The bytes that the clause of `PoolNames` speaks of**: `PoolMem`, the scratches, the threads' words, `LateOwn`. -/
def poolHeldRanges (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) :=
  poolRanges s ++ s.scratches.regions s.threadCount ++ (List.range s.threadCount).flatMap (wordRanges s) ++ if 2 ≤ s.threadCount then lateOwnRanges rs s else []

/-- `OwnThread`. -/
def ownThreadRanges (s : Stop) : List (BitVec 64 × Nat) :=
  let tb := s.tbs 0
  [(scratchCell tb scratchOff, scratchCellBytes), (s.workerIdCell, 8), (tb + addrOf inTaskDtpoffLabel, 1), (spawnHooksCell tb, 16)]

/-- **`M`.** -/
def heldRanges (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) := poolHeldRanges rs s ++ ownThreadRanges s ++ gPowBlocksOf s

/-- **The blocks of the workers' spawns**: live at `s`, with no byte of `M`. Each worker has some (its closure, its packet), and a worker frees or keeps them when it starts. So `Late` counts them as the runtime's
memory, and not as live blocks. In this process there are no others: the caller has no block of its own. -/
def spawnBlocks (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) := let M := heldRanges rs s; (s.liveBV.getD []).filter fun b ↦ regionsApartB [b] M

/-- The stop with the other threads' stacks and these blocks as the runtime's memory. -/
def Stop.without (s : Stop) (bs : List (BitVec 64 × Nat)) : Stop := { s.quiet with live := s.live.map fun L ↦ L.filter fun b ↦ !bs.contains (BitVec.ofNat 64 b.1, b.2) }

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
def placesParts (rs : List (BitVec 64)) (s : Stop) : Parts :=
  let T := s.threadCount; let ws := othersOf s; let cells := ws.map fun i ↦ (scratchCell (s.tbs i) scratchOff, scratchCellBytes)
  let ids := (List.range T).map fun i ↦ (s.tbs i + addrOf workerIdDtpoffLabel, 8)
  [("start", fun _ ↦ regionsApartB (startOf rs s) ids && ids.all fun r ↦ noWrapB r.1 r.2),
    ("lines", fun _ ↦ regionsApartB (lineRanges s) (poolRanges s ++ ws.map fun i ↦ (rs.getD i 0, threadBytes))),
    ("cells", fun _ ↦ regionsApartB cells (poolProgRanges s)), ("words", fun _ ↦ regionsApartB (cells ++ ws.flatMap (wordRanges s)) (topoStatics (s.tbs 0) ++ spawnStatics (s.tbs 0)))]

/-- **`PoolNames`**: the clause says that the pool's bytes are in `M` (they are, by its choice) and off `Still`. -/
def namesParts (rs : List (BitVec 64)) (R : Rec) (s : Stop) : Parts :=
  (readyParts rs R s).map (fun p ↦ ("PoolReady." ++ p.1, p.2)) ++ (placesParts rs s).map (fun p ↦ ("PoolPlaces." ++ p.1, p.2)) ++
    [("off Still", fun _ ↦ regionsApartB (poolHeldRanges rs s) (stillRanges s))]

def imageRanges (s : Stop) : List (BitVec 64 × Nat) := (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells (s.tbs 0)

/-- **The fields of `KeptState`**: field, part, check. -/
def keptParts (rs : List (BitVec 64)) (R : Rec) (s : Stop) : List (String × Parts) :=
  let live := (s.liveBV).getD []; let M := heldRanges rs s; let st := staticRanges startStatics; let ro := execObjs.readOnly
  [("ready", [("topology", fun _ ↦ topologyAtB s && decide (s.threadCount < 2 ^ 64))] ++ namesParts rs R s ++
      [("starts", fun _ ↦ st.all (fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2 && offOwnB R s r) && regionsApartB st live), ("tables", fun _ ↦ gPowTablesB R s), ("panic", fun _ ↦ noPanicB s),
        ("env", fun _ ↦ wordAtB s (addrOf envLockLabel) 4 0), ("random", fun _ ↦ randomStaticsB s), ("inTask", fun _ ↦ wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)]),
    ("safe", [("not the runtime's", fun _ ↦ M.all (offOwnB R s)), ("GotApart", fun _ ↦ regionsApartB M runtimeGotRanges), ("off the image", fun _ ↦ regionsApartB M (proveImageAll.fixed ++ proveImageAll.writable))]),
    ("map", [("mapped", fun _ ↦ M.all fun r ↦ mappedAtB s r.1 r.2)]),
    ("image", [("mapped", fun _ ↦ (imageRanges s).all fun r ↦ mappedAtB s r.1 r.2), ("not the runtime's", fun _ ↦ (imageRanges s).all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB (imageRanges s) live)]),
    ("hole", [("unmapped", fun _ ↦ fits s.dataRegions && holeB s)]),
    ("file", (fileParts s proveImageAll).take 4), ("loader", (fileParts s proveImageAll).drop 4),
    ("execFile", (fileParts s execObjs).take 4),
    ("table", [("place", fun _ ↦ mappedAtB s tableRange.1 tableRange.2 && noWrapB tableRange.1 tableRange.2 && offOwnB R s tableRange && gotApartB tableRange.1 tableRange.2)]),
    ("tableApart", [("apart", fun _ ↦ regionsApartB M (tableRange :: tableBlocks s))]), ("keys", [("apart", fun _ ↦ regionsApartB M [(s.tbs 0 + addrOf keysDtpoffLabel, 24)])]),
    ("objects", [("off M", fun _ ↦ regionsApartB M ro), ("mapped", fun _ ↦ ro.all fun r ↦ mappedAtB s r.1 r.2), ("not the runtime's", fun _ ↦ ro.all (offOwnB R s)), ("off the live blocks", fun _ ↦ regionsApartB ro live)])]

/-- The dispatcher's stack: the caller's own writes between the two calls are there. -/
def callerRange (s : Stop) : BitVec 64 × Nat := (BitVec.ofNat 64 s.thread.stackLo, s.thread.stackHi - s.thread.stackLo)

/-- `LateFree`: what a worker's start writes, the `WORKER_ID`s, and the array's entries but the dispatcher's. -/
def lateFreeRanges (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) := lateOf rs s ++ [(s.workers + BitVec.ofNat 64 workerBytes, workerBytes * (s.threadCount - 1))]

/-- The memory of `s2` is that of `s`, but the runtime's at `s`, what was not data memory there, and the regions `free`. -/
def sameButB (R : Rec) (s s2 : Stop) (free : List (BitVec 64 × Nat)) : List (String × (Unit → Bool)) :=
  let own := s.ownRanges R; let live := s.liveBV.getD []
  [("the program's regions and the stack", fun _ ↦ s.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own.contains r || sameOffB s s2 free r.1 r.2),
    ("the live blocks", fun _ ↦ live.all fun b ↦ sameOffB s s2 free b.1 b.2), ("the threads' variables", fun _ ↦ s.tlsRanges.all fun r ↦ sameOffB s s2 free r.1 r.2)]

/-- **The fields of `Late`** from `s` to `s2`, the caller's own stack taken as at `s`. `ob`: the later call's objects, which are the caller's and not the runtime's. -/
def lateParts (rs : List (BitVec 64)) (ob : List (BitVec 64 × Nat)) (R : Rec) (s s2 : Stop) : List (String × Parts) :=
  let T := s.threadCount
  [("rt", [("LiveApart, GotSlots", fun _ ↦ rtPreB R s2 8)]), ("live", [("the same blocks", fun _ ↦ decide (s2.liveBV = s.liveBV))]),
    ("threads", [("tls", fun _ ↦ s2.threads.map (·.fsBase) == s.threads.map (·.fsBase)), ("thr: a live block each", fun _ ↦ (othersOf s).all fun i ↦ (s2.liveBV.getD []).contains (rs.getD i 0, threadBytes))]),
    ("own", [("regions", fun _ ↦ (s2.ownRanges R).all (runtimeOrFreshB R s)), ("the threads' variables", fun _ ↦ s.tlsRanges.all s2.tlsRanges.contains)]),
    ("kept", [("the regions", fun _ ↦ s.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); (s.ownRanges R).contains r || mappedAtB s2 r.1 r.2),
      ("the threads' variables", fun _ ↦ s2.tlsRanges.all fun r ↦ mappedAtB s2 r.1 r.2), ("the first stop's memory", fun _ ↦ mappedAtB s s.workers 1),
      ("the caller's stack at the first stop", fun _ ↦ noWrapB (callerRange s).1 (callerRange s).2 && mappedAtB s (callerRange s).1 (callerRange s).2), ("the caller's stack at the second", fun _ ↦ mappedAtB s2 (callerRange s).1 (callerRange s).2), ("the caller's objects", fun _ ↦ ob.all fun r ↦ mappedAtB s2 r.1 r.2)]),
    ("same", sameButB R s s2 (callerRange s :: lateFreeRanges rs s) ++ [("the caller's objects", fun _ ↦ ob.all fun r ↦ sameOffB s s2 (callerRange s :: lateFreeRanges rs s) r.1 r.2)]), ("hole", [("unmapped", fun _ ↦ fits s2.dataRegions && holeB s2)]),
    ("woken", [("the same pool", fun _ ↦ decide (s2.threadCount = s.threadCount) && decide (s2.workers = s.workers)),
      ("the array", fun _ ↦ mappedAtB s2 s.workers (workerBytes * T) && regionsApartB [callerRange s] ((s.workers, workerBytes * T) :: idRangesOf s ++ runtimeGotRanges)),
      ("handles", fun _ ↦ decide (0 < s.workers.toNat) && (List.range T).all fun i ↦ i == 0 ||
        ((!s.started i || s2.started i) && (!s2.started i || s2.threadRec i == rs.getD i 0) && (!s.started i || s.threadRec i == rs.getD i 0)))]), ("ids", [("WorkerIdsSet", fun _ ↦ workerIdsSetB s2)])]

/-- How many bytes of `LateFree` changed from `s` to `s2`. -/
def lateChanged (rs : List (BitVec 64)) (s s2 : Stop) : Nat :=
  (lateFreeRanges rs s).foldl (fun n r ↦ n + ((List.range r.2).filter fun i ↦ let a := (r.1 + BitVec.ofNat 64 i).toNat; byteAt s.dataRegions a != byteAt s2.dataRegions a).length) 0

/-- **`KeptByte`**: `M`, `TABLE`, the live blocks with a byte of them, and the image. -/
def keptByteRanges (rs : List (BitVec 64)) (s : Stop) : List (BitVec 64 × Nat) :=
  let K := heldRanges rs s ++ tableRange :: tableBlocks s
  K ++ ((s.liveBV.getD []).filter fun b ↦ !regionsApartB [b] K) ++ imageRanges s

/-- **The caller's step** (`CallerKeeps.quiet`, from the state after the late step): its stack is off the kept bytes. -/
def callerParts (rs : List (BitVec 64)) (s : Stop) : Parts := [("the caller's stack is off the kept bytes", fun _ ↦ regionsApartB [callerRange s] (keptByteRanges rs s ++ execObjs.readOnly))]

/-- **The call's objects**: they are the caller's, and not the runtime's. -/
def laterOwn (s : Stop) (D : InputDec) : List (BitVec 64 × Nat) := D.regs ++ [(s.reg .rsi, 32), outBuf s]

/-- **The parts of `CallerInput`**, at the entry of a later call: those of `inputParts`. The runtime's memory is that of `Stop.σP` without `laterOwn`, so the objects are not in it. -/
def laterParts (R : Rec) (s : Stop) (D : InputDec) : Parts :=
  let out := (s.reg .rsi, 32); let b := outBuf s; let stk := callStackRange s
  [("InputAt", fun _ ↦ inputAtB s (s.reg .rdi) D),
    ("OutputAt", fun _ ↦ decide (s.reg .rsi ≠ 0) && decide ((s.reg .rsi).toNat % 8 = 0) && noWrapB (s.reg .rsi) 32 && bytesB s (s.reg .rsi) (leBytes 8 b.1.toNat) &&
      bytesB s (s.reg .rsi + 8#64) (leBytes 8 b.2) && mappedAtB s (s.reg .rsi) 32 && (decide (b.2 = 0) || (decide (b.1 ≠ 0) && mappedAtB s b.1 b.2 && noWrapB b.1 b.2))),
    ("align", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("df", fun _ ↦ dfB s), ("the stack", fun _ ↦ rtPreB R s (ProverX64V3Clmul.Shim.frameSize + callStack s)), ("the memory fits", fun _ ↦ fits s.dataRegions),
    ("the areas are off the output, the buffer and the stack", fun _ ↦ regionsApartB D.regs [out, b, stk]),
    ("the output is off the buffer and the stack", fun _ ↦ regionsApartB [out] [b, stk]),
    ("the buffer is off the stack", fun _ ↦ regionsApartB [b] [stk]), ("cap ≠ 0", fun _ ↦ decide (b.2 ≠ 0)),
    ("GotApart", fun _ ↦ regionsApartB (D.regs ++ [out, b]) runtimeGotRanges), ("StackOffLive", fun _ ↦ (s.liveBV.getD []).all fun l ↦ apartB l.1 l.2 stk.1 stk.2)]

end

end

end ProverX64V3Clmul.Runtime.RealRun
