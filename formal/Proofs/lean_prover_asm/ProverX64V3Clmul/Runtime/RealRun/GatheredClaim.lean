module

public import ProverX64V3Clmul.Runtime.RealRun.BuildArgs
public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Ntt.GatheredRun.LoopHead
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# A claim of `GatheredPass::run` on a record: the checks

Two stops of one thread: `s0`, the first arrival at the closure's entry (`m0`), and `s`, the head of the loop over the groups of eight lanes. No claim has begun before the first arrival, so the shared
memory at `s0` is the dispatch's.

**The ghosts.**
- The stops have their threads by the worker's number (`Stop.byWorker`: the `WORKER_ID` word of each thread), as `Pool.lean` reads the thread `i` for the worker `i`.
- `c`: the worker of the arriving thread, the tasks RSI to RDX. `y`: the job, from the environment at RDI (`gjobOf`); its message is left empty here, no check reads it.
- `D` (`gdisp` in `GatheredClaimOf.lean`): `T`, `tbs`, `off`, `lines`, `σ`: `Pool.lean`'s at `s0`; `mem`: the memory at `s0`; `job`: the pool's job words; `cell`: the arriving thread's `WORKER_ID`;
  `idAt w`: the worker `w`'s; `S`: `claimS`. `D.m`: the state at `drain`'s entry: RDI the pool, RSP from the environment's address, which is at a fixed offset of `transform`'s frame (`passSite.env`).
  `stk`: RSP at `s0` for the arriving worker; for the dispatcher, below `drain`'s frame; for another worker, below its RSP. `slot`, `priv`: none (they are the site's own slots, off all that the claim uses).
- `γ`: `σ` at `s`; the arriving worker's token is its line, the others' are theirs if they are live blocks; nothing is freed.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (GJob)

@[expose] public section

/-- `D.rt.budget`: chosen. -/
def claimBudget : Nat := 2048
/-- `N`: from here on `LoopCalls` holds (`NumPlaced.loopCalls`). -/
def claimN : Nat := 2384
/-- `D.S`. -/
def claimS : Nat := claimBudget + claimN

section
variable [Kraken.Labels]

/-- The number that the thread's `WORKER_ID` holds. -/
def workerOf (s : Stop) (t : Thread) : Nat := wordVal s (BitVec.ofNat 64 t.fsBase + addrOf workerIdDtpoffLabel) 8

/-- The stop with the threads in the order of the workers' numbers. -/
def Stop.byWorker (s : Stop) : Stop :=
  { s with threads := (List.range s.threadCount).map fun w ↦ (s.threads.find? fun t ↦ workerOf s t == w).getD { (default : Thread) with tid := 0 } }

/-- The claim at the closure's entry. -/
def claimOf (s : Stop) : Claim := { start := (s.reg .rsi).toNat, stop := (s.reg .rdx).toNat, worker := workerOf s s.thread }

/-- The arriving thread's `WORKER_ID` word. -/
def ownCell (s : Stop) : BitVec 64 := s.tbs (claimOf s).worker + addrOf workerIdDtpoffLabel

/-! ## The job -/

/-- The address in the word at `a`. -/
def ptrOf (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (usizeOf s a)

/-- The gathered pass, from its record and the window's. -/
def gpOf (s : Stop) (pass win : BitVec 64) : Gathered :=
  let n := usizeOf s (off pass 96)
  { D := usizeOf s (off pass 80) + Nat.log2 (usizeOf s (off pass 64)), layer := usizeOf s (off pass 80), g := usizeOf s (off pass 88), numNtts := n
    firstRow := usizeOf s (off win 24), held := usizeOf s (off win 8) / n }

/-- **The job at the closure's entry**, without the message's words. -/
def gjobOf (s : Stop) : GJob :=
  let env := s.reg .rdi; let pass := ptrOf s env; let win := ptrOf s (off env 8); let ntt := ptrOf s (off env 16)
  { gp := gpOf s pass win, msg := #[], msgPtr := ptrOf s (off pass 8), len := usizeOf s (off pass 16), nLanes := usizeOf s (off pass 24)
    stream := wordVal s (off pass 192) 1 == 1, env, pass, win, ntt, basep := ptrOf s (off env 24), w := ptrOf s (ptrOf s (off env 24))
    ev := vecPtr s ntt, tb := vecPtr s (off ntt 24) }

/-- `D.job`: the pool's words. -/
def poolJobOf (s : Stop) : Job :=
  let vt := ptrOf s (s.pool + BitVec.ofNat 64 (poolJob + 8))
  { data := ptrOf s (s.pool + BitVec.ofNat 64 poolJob), vtable := vt, tasks := usizeOf s (s.pool + BitVec.ofNat 64 (poolJob + 16)), entry := Int64.ofNat (usizeOf s (vt + BitVec.ofNat 64 vtableCall)) }

/-- RSP at `drain`'s entry: the environment is at 216 of `transform`'s frame, the return address below the frame. -/
def drainRsp (s : Stop) : BitVec 64 := s.reg .rdi - 224#64

/-- `D.stk`. -/
def stkOf (s : Stop) (w : Nat) : BitVec 64 :=
  if w = (claimOf s).worker then s.reg .rsp else if w = 0 then drainRsp s - BitVec.ofNat 64 drainFrame
  else BitVec.ofNat 64 (((s.threads[w]?.map fun (t : Thread) ↦ t.regs.get64 .rsp).getD 0).toNat / 16 * 16) - 1032#64

/-! ## The regions -/

/-- The claims' stacks, and the dispatcher's below `drain`'s frame (`Disp.Stacks`). -/
def stackRanges (s : Stop) : List (BitVec 64 × Nat) :=
  (drainRsp s - BitVec.ofNat 64 (claimS + drainFrame), claimS + drainFrame) :: (List.range s.threadCount).map fun w ↦ (stkOf s w - BitVec.ofNat 64 claimS, claimS + 8)

/-- `Disp.Id`. -/
def idRanges (s : Stop) : List (BitVec 64 × Nat) := (ownCell s, 8) :: (List.range s.threadCount).map fun w ↦ (s.tbs w + addrOf workerIdDtpoffLabel, 8)

/-- `Disp.Ctr`. -/
def ctrRanges (s : Stop) : List (BitVec 64 × Nat) :=
  (s.pool + BitVec.ofNat 64 poolCounter, 8) :: ((List.range s.threadCount).filter fun i ↦ decide (0 < i) && s.started i).map fun i ↦ (s.threadRec i + BitVec.ofNat 64 threadParker, 4)

def localRanges (s : Stop) : List (BitVec 64 × Nat) := stackRanges s ++ idRanges s ++ ctrRanges s

/-- `Disp.Barred`. -/
def barRanges (R : Rec) (s : Stop) : List (BitVec 64 × Nat) :=
  (s.pool, poolBytes) :: poolRanges s ++ ((List.range s.threadCount).filter fun i ↦ decide (0 < i) && s.started i).map (fun i ↦ (s.threadRec i, threadBytes)) ++
    [(gotAddr "__tls_get_addr", 8)] ++ if 2 ≤ s.threadCount then startRanges R s else []

/-- `Disp.Fixed`. -/
def fixRanges (s : Stop) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), ((poolJobOf s).vtable + BitVec.ofNat 64 vtableCall, 8), panicRange, (drainRsp s, 8)] ++ idRanges s ++ runtimeGotRanges ++
    if 2 ≤ s.threadCount then threadRoRanges else []

/-- The workers' lines. -/
def lineRanges (s : Stop) : List (BitVec 64 × Nat) := (List.range s.threadCount).map fun i ↦ lineBlock (s.scratches.lines i)

/-- Data memory, none of the runtime's (`¬ RtMem`). -/
def notRtB (R : Rec) (s : Stop) (rs : List (BitVec 64 × Nat)) : Bool := rs.all (fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r) && regionsApartB rs (lineRanges s)

/-- What every claim of the job reads (`GJob.R`). -/
def jobReads (y : GJob) : List (BitVec 64 × Nat) := y.reads ++ GJob.gotSyms.map fun l ↦ (gotAddr l, 8)

def jobWindow (y : GJob) : BitVec 64 × Nat := (y.w, y.winLen)

/-! ## The premises at the entry, by their parts -/

abbrev Parts := List (String × (Unit → Bool))

/-- `LocalJob.EntryOk D`. -/
def entryParts (R : Rec) (s : Stop) : Parts :=
  let cells := cellRanges s s.threadCount
  [("rt", fun _ ↦ rtPreB R s claimS), ("tls", fun _ ↦ tlsScratchB R s),
    ("loc", fun _ ↦ (localRanges s).all (fun r ↦ mappedAtB s r.1 r.2 && offOwnB R s r) && regionsApartB (localRanges s) (runtimeGotRanges ++ cells ++ lineRanges s)),
    ("cell", fun _ ↦ regionsApartB (idRanges s) (stackRanges s)), ("bar: stacks, numbers and scratches", fun _ ↦ regionsApartB (barRanges R s) (stackRanges s ++ idRanges s ++ cells)),
    ("bar: the runtime", fun _ ↦ notRtB R s (barRanges R s)), ("fix: stacks and scratches", fun _ ↦ regionsApartB (fixRanges s) (stackRanges s ++ cells)), ("fix: the runtime", fun _ ↦ notRtB R s (fixRanges s))]

/-- `GEnvAt`. -/
def genvParts (s : Stop) (y : GJob) : Parts :=
  [("the environment's words", fun _ ↦ [(0, y.pass), (8, y.win), (16, y.ntt), (24, y.basep)].all (fun w ↦ usizeAtB s (off y.env w.1) w.2.toNat) && usizeAtB s y.basep y.w.toNat),
    ("the pass's words", fun _ ↦ (gpassWords y.gp y.src y.stream).all fun w ↦ usizeAtB s (off y.pass w.1) w.2), ("the stream byte", fun _ ↦ bytesB s (off y.pass 192) [if y.stream then 1 else 0]),
    ("the window's record", fun _ ↦ usizeAtB s y.win y.w.toNat && usizeAtB s (off y.win 8) (y.gp.held * y.gp.numNtts) && usizeAtB s (off y.win 16) y.gp.numNtts && usizeAtB s (off y.win 24) y.gp.firstRow &&
      mappedAtB s (off y.win 32) 1 && noWrapB y.w (8 * (y.gp.held * y.gp.numNtts)) && decide (y.w.toNat % 8 = 0) && mappedAtB s y.w (8 * (y.gp.held * y.gp.numNtts)))]

/-- `GJob.Inv`. -/
def invParts (s : Stop) (y : GJob) : Parts :=
  genvParts s y ++ [("the NTT's tables", fun _ ↦ nttAtB s y.ntt y.gp.D), ("the read-only tables", fun _ ↦ transformTables.all fun t ↦ bytesB s (addrOf t.1) t.2),
    ("the message", fun _ ↦ mappedAtB s y.msgPtr (8 * y.len) && noWrapB y.msgPtr (8 * y.len))]

/-- `Site.bytes`. -/
def siteBytesParts (R : Rec) (s : Stop) (y : GJob) : Parts :=
  let rs := jobReads y ++ [jobWindow y]
  [("off the workers' own bytes", fun _ ↦ regionsApartB rs (localRanges s)), ("mapped and off the runtime", fun _ ↦ notRtB R s rs), ("off the pool's bytes", fun _ ↦ regionsApartB rs (barRanges R s)),
    ("off the scratches", fun _ ↦ regionsApartB rs (cellRanges s s.threadCount))]

/-- `Site.winOff`. -/
def winOffB (s : Stop) (y : GJob) : Bool := regionsApartB [jobWindow y] (jobReads y ++ fixRanges s)

/-- `Gathered.Ok`. -/
def gpOkB (gp : Gathered) : Bool := decide (gp.layer + gp.g ≤ gp.D) && decide (gp.firstRow % gp.B = 0) && decide (gp.held % gp.B = 0)

/-- `ClaimPre` at the entry. -/
def claimPreParts (s : Stop) : Parts :=
  let c := claimOf s
  [("RDI", fun _ ↦ s.reg .rdi == (poolJobOf s).data), ("StackOk", fun _ ↦ stackB s claimS), ("RSP is 8 modulo 16", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)),
    ("WORKER_ID", fun _ ↦ wordAtB s (ownCell s) 8 c.worker), ("DF", fun _ ↦ dfB s)]

/-! ## From the entry to the loop's head -/

/-- The first region that the `n` bytes from `a` meet, if it has them all. -/
def wholeOf (rs : List Region) (a n : Nat) : Option Region :=
  match rs.find? fun g ↦ decide (g.base < a + n) && decide (a < g.base + g.size) with
  | some g => if g.base ≤ a ∧ a + n ≤ g.base + g.size then some g else none
  | none => none

/-- The `n` bytes from `a` are data memory at both stops, and the same, but where `free` holds of the offset. -/
def sameOffBy (free : Nat → Bool) (s0 s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && match wholeOf s0.dataRegions a.toNat n, wholeOf s.dataRegions a.toNat n with
  | some g0, some g => let i0 := a.toNat - g0.base; let i := a.toNat - g.base; allBelow (fun j ↦ g0.get (i0 + j) == g.get (i + j) || free j) n
  | _, _ => allBelow (fun j ↦ (let b := byteAt s0.dataRegions (a + BitVec.ofNat 64 j).toNat; b.isSome && byteAt s.dataRegions (a + BitVec.ofNat 64 j).toNat == b) || free j) n

/-- The `n` bytes from `a` are data memory at both stops, and the same. -/
def sameBytesB (s0 s : Stop) (a : BitVec 64) (n : Nat) : Bool := sameOffBy (fun _ ↦ false) s0 s a n

/-- The rows of the window that the claim owns, as regions (`GJob.W`). -/
def claimRows (y : GJob) (c : Claim) : List (BitVec 64 × Nat) :=
  ((List.range y.gp.held).filter fun i ↦ let t := (y.gp.firstRow + i) % y.gp.step / 8; decide (c.start ≤ t ∧ t < c.stop)).map fun i ↦ (y.w + BitVec.ofNat 64 (8 * (i * y.gp.numNtts)), 8 * y.gp.numNtts)

/-- `Still.mem`. -/
def stillMemParts (s0 s : Stop) (y : GJob) (c : Claim) : Parts :=
  [("what the job reads", fun _ ↦ (jobReads y).all fun r ↦ sameBytesB s0 s r.1 r.2), ("the claim's rows", fun _ ↦ (claimRows y c).all fun r ↦ sameBytesB s0 s r.1 r.2)]

/-- `fr m0 o`. -/
def frOf (s0 : Stop) (o : Nat) : BitVec 64 := s0.reg .rsp - BitVec.ofNat 64 512 + BitVec.ofNat 64 o

/-- `proWords y m0`. -/
def proWordsOf (s0 : Stop) (y : GJob) : List (Nat × BitVec 64) :=
  [(64, s0.reg .rsi), (200, y.basep), (216, s0.reg .rdx), (224, y.win), (464, s0.reg .rbx), (472, s0.reg .r12), (480, s0.reg .r13), (488, s0.reg .r14), (496, s0.reg .r15), (504, s0.reg .rbp)]

/-- `bodyWords y m0 cell`. -/
def bodyWordsOf (s0 : Stop) (y : GJob) (cell : BitVec 64) : List (Nat × BitVec 64) := (32, y.pass) :: (152, cell) :: (168, y.ntt) :: proWordsOf s0 y

/-- `loopWords y m0 cell line`. -/
def loopWordsOf (s0 : Stop) (y : GJob) (cell : BitVec 64) (line : BitVec 64 × Nat) : List (Nat × BitVec 64) :=
  (56, line.1) :: (72, line.1 + BitVec.ofNat 64 (8 * y.group)) :: (80, BitVec.ofNat 64 y.group) :: (104, BitVec.ofNat 64 y.rest) :: (376, BitVec.ofNat 64 (y.gp.numNtts / 8)) :: (392, y.pass + 32#64) ::
    (416, BitVec.ofNat 64 (y.group / 8)) :: (424, BitVec.ofNat 64 (y.rest / 8)) :: (432, 0#64) :: (440, 0#64) :: bodyWordsOf s0 y cell

/-- The words `ws` of the frame, each a part, and the closure's return address. -/
def framePartsOf (s0 s : Stop) (ws : List (Nat × BitVec 64)) : Parts :=
  ws.map (fun w ↦ (s!"the word at {w.1} is {wordVal s (frOf s0 w.1) 8}, not {w.2.toNat}", fun _ ↦ wordAtB s (frOf s0 w.1) 8 w.2.toNat)) ++ [("the return address", fun _ ↦ sameBytesB s0 s (s0.reg .rsp) 8)]

/-- The arriving worker's `SCRATCH` cell. -/
def claimCell (s0 : Stop) : BitVec 64 := scratchCell (s0.tbs (claimOf s0).worker) scratchOff

/-- `line`. -/
def claimLine (s0 s : Stop) : BitVec 64 × Nat := s.scratches.lines (claimOf s0).worker

/-- `len`. -/
def claimLen (s0 s : Stop) : Nat := wordVal s (claimCell s0 + 24#64) 8

/-- `ScratchF`. -/
def scratchFB (s : Stop) (cell : BitVec 64) (line : BitVec 64 × Nat) (f len : Nat) : Bool :=
  let b := wordVal s (cell + 32#64) 1
  wordAtB s cell 8 f && wordAtB s (cell + 8#64) 8 line.2 && wordAtB s (cell + 16#64) 8 line.1.toNat && wordAtB s (cell + 24#64) 8 len && decide (len ≤ line.2) && wordAtB s (cell + 32#64) 1 b &&
    decide (b = 0 ∨ b = 1) && decide (line.1.toNat % lineBytes = 0) && noWrapB line.1 (lineBytes * line.2) && mappedAtB s line.1 (lineBytes * line.2) && mappedAtB s cell scratchCellBytes && noWrapB cell scratchCellBytes

/-! ## The runtime's ghost state at the loop's head -/

/-- `γ.tok`: the arriving worker's line, and of another worker the line if it is a live block. -/
def tokOf (s0 s : Stop) (w : Nat) : List (BitVec 64 × Nat) :=
  let b := lineTok (s.scratches.lines w)
  if w = (claimOf s0).worker then b else b.filter ((s.liveBV.getD []).contains ·)

/-- The tokens are live blocks, no two workers have the same. -/
def tokLiveB (s0 s : Stop) : Bool := (List.range s.threadCount).all fun w ↦ (tokOf s0 s w).all ((s.liveBV.getD []).contains ·)
def tokApartB (s0 s : Stop) : Bool :=
  (List.range s.threadCount).all fun w ↦ (List.range s.threadCount).all fun w' ↦ w == w' || (tokOf s0 s w).all fun b ↦ !(tokOf s0 s w').contains b

/-- The blocks of `a` that are not in `b`, for lists in the order of the addresses: one walk of both. -/
def goneOf : List (BitVec 64 × Nat) → List (BitVec 64 × Nat) → List (BitVec 64 × Nat)
  | [], _ => []
  | a, [] => a
  | x :: a, y :: b => if x = y then goneOf a b else if y.1.toNat < x.1.toNat then goneOf (x :: a) b else x :: goneOf a (y :: b)
termination_by a b => a.length + b.length

/-- Each data region of `s0` that meets the region is one of the runtime's at `s0`. -/
def runtimeOrFreshB (R : Rec) (s0 : Stop) (r : BitVec 64 × Nat) : Bool :=
  let own := s0.ownRanges R
  noWrapB r.1 r.2 && s0.dataRegions.all fun g ↦ let g' := (BitVec.ofNat 64 g.base, g.size); apartB g'.1 g'.2 r.1 r.2 || own.contains g'

/-- `RtMem` at `s0` for each byte of the region: a worker's line, or bytes that are in no data region or in the runtime's, off the live blocks and the threads' variables but for the lines. -/
def rtMemB (R : Rec) (s0 : Stop) (r : BitVec 64 × Nat) : Bool :=
  (lineRanges s0).contains r || (runtimeOrFreshB R s0 r && regionsApartB [r] (((s0.liveBV.getD []).filter fun b ↦ !(lineRanges s0).contains b) ++ s0.tlsRanges))

/-- **`Solid`**, by its parts. -/
def solidParts (R : Rec) (s0 s : Stop) : Parts :=
  let own0 := s0.ownRanges R; let gone := goneOf (s0.liveBV.getD []) (s.liveBV.getD [])
  [("each data region but the runtime's is still data memory", fun _ ↦ s0.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own0.contains r || mappedAtB s r.1 r.2),
    ("each live block but the lines is live", fun _ ↦ gone.all (lineRanges s0).contains), ("the live blocks are mapped", fun _ ↦ liveMappedB s (s.liveBV.getD [])),
    ("the runtime's regions are its own, or fresh", fun _ ↦ (s.ownRanges R).all (runtimeOrFreshB R s0)), ("the threads' variables are the same", fun _ ↦ s0.tlsRanges.all s.tlsRanges.contains),
    ("the threads' variables are mapped", fun _ ↦ s.tlsRanges.all fun r ↦ mappedAtB s r.1 r.2)]

end

end

end ProverX64V3Clmul.Runtime.RealRun
