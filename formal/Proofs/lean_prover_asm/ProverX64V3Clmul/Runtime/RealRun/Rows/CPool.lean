module

public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Runtime.RealRun.Rows.CTopology
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register
public import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow

/-!
# C12.08: `POOL`'s setup in a first call, on a record

`coldPoolReturn`: from the entry of `POOL`'s setup (`poolInitLabel`), with `PoolInitPre rt rt.budget σ T tb off m` and `ColdPool rt.budget σ T tb cell off line m`, the call
returns with the pool ready, or is at a `PoolSetupEnd`. One stop: the first arrival at the setup's entry (every trace reaches it).

**Variables**: `rt` is free; `rt.budget = poolB`, `Sc = poolSc`; `σ = Stop.σT` with the dispatcher's thread-locals (`poolTl`: `WORKER_ID`, `SCRATCH`, `KEYS`, `SPAWN_HOOKS`, its
`startLocals`) taken out of the runtime's memory; `tb` = the arriving thread's FS base; `T` = `Stop.threadCount`; `cell = tb + dtpoff(WORKER_ID)`; `off = dtpoff(SCRATCH)`;
`line` = the buffer and capacity in the dispatcher's `SCRATCH` cell; `m` the stop's state.

**Checked**: `PoolInitPre` but its clause `2 ≤ T → …` (holds vacuously on a one-thread run; with more threads it is `not checked` here), and every part of `ColdPool`: `.topology`, `.worker`, `.cellAt`, `.cellNoWrap`,
`.scratch` and `.cells` (for one thread: `tlsScratchTB`, `cellsGotTB`), `.live`, `.got`, `.prog`, `.starts`, `.keeps`, each with its lemma in `ColdPoolOf.lean` (apart from this file, which must not import the setup's proofs).
**Open**: `PoolInitPre.forall#4` for `2 ≤ T`; the placed code is checked, `LoopPlaced` too.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime

@[expose] public section

def poolB : Nat := 12288
def poolSc : Nat := 2048
def poolSym : String := poolInitLabel

def poolA [Kraken.Labels] : BitVec 64 := addrOf poolLabel

/-- The dispatcher's thread-locals that the setup names. -/
def poolTl [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tb + addrOf workerIdDtpoffLabel, 8), (scratchCell tb scratchOff, scratchCellBytes), (tb + addrOf keysDtpoffLabel, 24), (spawnHooksCell tb, 16)] ++
    startLocals.map fun l ↦ (tb + addrOf l.1, l.2)

/-- No byte of the region is the chosen runtime's, or it is inside `tl`. -/
def offOwnTB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Bool :=
  regionsApartB [r] (s.ownRanges R) || insideB r.1 r.2 tl

/-- `PoolInitSep` at the stop. -/
def poolInitSepB [Kraken.Labels] (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) : Bool :=
  noWrapB (addrOf topologyLabel) topoBytes && ownedOffTB R s tl S (addrOf topologyLabel) topoBytes &&
    regionsApartB [(addrOf topologyLabel, topoBytes)] [(addrOf poolLabel, poolStaticBytes)] &&
    offOwnTB R s tl (addrOf poolLabel, poolStaticBytes) &&
    ownedOffTB R s tl S (addrOf globalPanicCountLabel) 8 &&
    regionsApartB [(addrOf globalPanicCountLabel, 8)] [(addrOf poolLabel, poolStaticBytes)]

/-- The cell of `WORKER_ID` is data memory, not the runtime's, apart from the statics a worker's start writes. -/
def poolCellB [Kraken.Labels] (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (cell : BitVec 64) : Bool :=
  mappedAtB s cell 8 && offOwnTB R s tl (cell, 8) && regionsApartB [(cell, 8)] (startStatics.map fun l ↦ (addrOf l.1, l.2))

/-- The buffer and the capacity in the dispatcher's `SCRATCH` cell (`line` of `ColdPool`). -/
def poolLine [Kraken.Labels] (s : Stop) : BitVec 64 × Nat :=
  let c := scratchCell s.tbOf scratchOff
  (BitVec.ofNat 64 (wordVal s (c + 16#64) 8), wordVal s (c + 8#64) 8)

/-- The dispatcher's `SCRATCH` cell. -/
def poolCell [Kraken.Labels] (s : Stop) : BitVec 64 × Nat := (scratchCell s.tbOf scratchOff, scratchCellBytes)

/-- The dispatcher's `WORKER_ID`. -/
def poolWid [Kraken.Labels] (s : Stop) : BitVec 64 × Nat := (s.tbOf + addrOf workerIdDtpoffLabel, 8)

/-- `ColdPool.scratch`: `TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) m.dmem`, for `σ = Stop.σT`. -/
def tlsScratchTB [Kraken.Labels] (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) : Bool :=
  let L := (s.σT R tl).live; let c := poolCell s; let l := poolLine s; let w := poolWid s
  scratchAtB s c.1 l && (decide (l.2 = 0) || L.contains (lineBlock l)) && offOwnTB R s tl c && regionsApartB [c] [lineBlock l] &&
    decide ((s.σT R tl).tls 0 = s.tbOf) && (mappedAtB s w.1 w.2 && offOwnTB R s tl w) && regionsApartB [w] [c] && regionsApartB [c, w] L

/-- `ColdPool.cells`: `CellsGot 1 (fun _ ↦ tb) off`. -/
def cellsGotTB [Kraken.Labels] (s : Stop) : Bool := regionsApartB [poolCell s, poolWid s] runtimeGotRanges

/-- What a dispatch reads, `IN_TASK`, and what a start only reads. -/
def poolReadRanges [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), poolWid s, panicRange, (s.tbOf + addrOf inTaskDtpoffLabel, 1)] ++ threadRoRanges

/-- The program's bytes that `PoolProg` names. -/
def poolProgRanges [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  poolReadRanges s ++ startStatics.map fun l ↦ (addrOf l.1, l.2)

/-- `ColdPool.prog`. -/
def poolProgB [Kraken.Labels] (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) : Bool :=
  (poolProgRanges s).all fun r ↦ mappedAtB s r.1 r.2 && offOwnTB R s tl r

/-- `ColdPool.starts`. -/
def poolStartsB [Kraken.Labels] (s : Stop) : Bool :=
  startStatics.all fun l ↦ regionsApartB [(addrOf l.1, l.2)] (poolReadRanges s)

/-- The regions that `ColdPool.keeps` names: `TOPOLOGY`, `WORKER_ID`, the scratch's cell and lines. -/
def poolKeptRanges [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  [(addrOf topologyLabel, topoBytes), poolWid s, poolCell s, lineBlock (poolLine s)]

/-- What the setup writes: `POOL`, and with more threads the spawn's statics. -/
def poolWrittenRanges [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  (addrOf poolLabel, 16) :: if 2 ≤ s.threadCount then spawnStatics s.tbOf else []

/-- `ColdPool.keeps`. -/
def poolKeepsB [Kraken.Labels] (s : Stop) (S : Nat) : Bool :=
  offStackB s S (poolKeptRanges s) && regionsApartB (poolKeptRanges s) (poolWrittenRanges s)

end

public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem offOwnT_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} (h : offOwnTB R s tl r = true)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ (s.σT R tl).own p := by
  simp only [offOwnTB, Bool.or_eq_true] at h
  intro ho
  rcases h with h | h
  · exact regionsApart_of h p ⟨_, List.mem_singleton_self _, hp⟩ ho.1.1
  · exact ho.2 (inside_of h hp)

omit [Kraken.Labels] in
theorem tlsGt_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} (h : decide (s.threads.length ≤ 1) = true) :
    ∀ i, 0 < i → (s.σT R tl).tls i = 0 := by
  intro i hi
  have h := of_decide_eq_true h
  show (s.σ R).tls i = 0
  simp [Stop.σ, List.getElem?_eq_none (show s.threads.length ≤ i by omega)]

/-- **`PoolInitSep`** from its check. -/
theorem poolInitSep_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} (h : poolInitSepB R s tl S = true) :
    PoolInitSep S (s.σT R tl) s.data := by
  simp only [poolInitSepB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨noWrap_of h1, fun q hq ↦ ?_, fun q hq ↦ offOwnT_of h4 hq, fun q hq ↦ ?_⟩
  · have := ownedOffT_of h2 q hq
    exact ⟨this.2, this.1, fun hin ↦ regionsApart_of h3 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_singleton_self _, hin⟩⟩
  · have := ownedOffT_of h5 q hq
    exact ⟨this.2, this.1, fun hin ↦ regionsApart_of h6 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_singleton_self _, hin⟩⟩

/-- **The cell of `WORKER_ID`**: `PoolInitPre`'s clause on its eight bytes. -/
theorem poolCell_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {cell : BitVec 64} (h : poolCellB R s tl cell = true) :
    ∀ q, InRange cell 8 q → (s.data.dmem.get? q).isSome ∧ ¬ (s.σT R tl).own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q := by
  simp only [poolCellB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro q hq
  exact ⟨isSome_of_mapped (mappedAt_of h1) hq, offOwnT_of h2 hq, fun l hl hin ↦
    regionsApart_of h3 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hin⟩⟩

end

end

@[expose] public section

/-- **C12.08, `coldPoolReturn`.** -/
def rowC1208 : Row where
  id := "C12.08"
  thm := "Deployment.C12.Target.coldPoolReturn"
  work := ["C12.08"]
  stops := [{ id := poolSym, sym := some poolSym }]
  premises :=
    let e := poolSym
    let g := fun (s : Stop) ↦ s!"rt.budget = {poolB}, Sc = {poolSc}, tb = {s.tbOf.toNat}"
    let one := fun (name : String) (f : ∀ [Host], Rec → Stop → Bool) (why : String) ↦
      ({ name, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (f c.rcd s) why, g s) } : Premise)
    [placedP "Placed" ProverX64V3Clmul.Pool.ParallelPoolClosure0.code,
     placedP "Placed#2" ProverX64V3Clmul.Isa.OnceCall.code,
     { name := "LoopPlaced", stops := [e]
       check := fun c ↦ c.at e fun _ ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (([ProverX64V3Clmul.Pool.ParallelPoolClosure02.code, ProverX64V3Clmul.Runtime.ThreadNew.code, ProverX64V3Clmul.Runtime.CStringFromVec.code, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code, ProverX64V3Clmul.Runtime.Register.code, ProverX64V3Clmul.Runtime.Getenv0.code].all placedB) && setupCodeB) "a function of LoopPlaced is not placed", "") },
     .notChecked "ProcessorsFew" "a premise on every run from the entry",
     .notChecked "IdsLeft" "a premise on every run from the entry",
     .notChecked "AttrsTaken" "a premise on every run from the entry",
     .notChecked "current" "free: rt (rt.current is a field of the runtime that the row chooses)",
     -- `initStack Sc = Sc + closureFrame + onceFrame + initFrame = Sc + 1376 + 112 + 48` (Hints/TableRun.lean, Hints/Contract.lean)
     { name := "le", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide (poolSc + 1376 + 112 + 48 ≤ poolB)) "", g s) },
     { name := "le#2", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide ((poolSc - 400) + 400 ≤ poolSc)) "", s!"S0 = {poolSc - 400}; {g s}") },
     { name := "le#3", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide (416 ≤ poolSc)) "", g s) },
     { name := "Ne", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (decide (poolA ≠ 0)) "POOL is at 0", g s) },
     .notChecked "SpawnExternal.libc" "a contract of the C library and the kernel over all states",
     .notChecked "SpawnExternal.create" "a contract of the C library and the kernel over all states",
     .notChecked "SpawnExternal.getenv" "a contract of the C library over all states",
     .notChecked "SpawnExternal.stack" "free: rt, Sw, lib: the stack left to a new thread is a bound on the runtime's ghosts and the model's stacks",
     .notChecked "SpawnExternal.worker" "a contract of a new thread's start over all states",
     .notChecked "MallocSpec" "a contract of the C library over all states",
     .notChecked "ReallocSpec" "a contract of the C library over all states",
     .notChecked "PosixMemalignSpec" "a contract of the C library over all states",
     .notChecked "MemcpySpec" "a contract of the C library over all states",
     .notChecked "CxaThreadAtexitSpec" "a contract of the C library over all states",
     .notChecked "TlsGetAddrSpec" "a contract of the C library over all states",
     .notChecked "PltJmp" "a contract of the C library over all states",
     one "PoolInitPre.RtPre" (fun R s ↦ rtPreB R s poolB) "RtPre fails",
     { name := "PoolInitPre.tls", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide ((s.σ c.rcd).tls 0 = s.tbOf)) "tls 0 is not fs_base", g s) },
     { name := "PoolInitPre.forall", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide (s.threads.length ≤ 1)) s!"{s.threads.length} threads", g s) },
     { name := "PoolInitPre.forall#2", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (poolCellB c.rcd s (poolTl s.tbOf) (s.tbOf + addrOf workerIdDtpoffLabel)) "the cell of WORKER_ID", g s) },
     { name := "PoolInitPre.TopologyAt", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (topologyAtB s) "TOPOLOGY is not initialized", g s) },
     { name := "PoolInitPre.lt", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (decide (s.threadCount < 2 ^ 64)) "", g s) },
     { name := "PoolInitPre.PoolUninit", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (wordAtB s (poolA + 8#64) 4 3) s!"the Once word is {wordVal s (poolA + 8#64) 4}", g s) },
     { name := "PoolInitPre.NoPanic", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (noPanicB s) "GLOBAL_PANIC_COUNT is not 0", g s) },
     one "PoolInitPre.PoolInitSep" (fun R s ↦ poolInitSepB R s (poolTl s.tbOf) poolB) "PoolInitSep fails",
     one "PoolInitPre.OnceVtable" (fun R s ↦ onceVtableB R s (poolTl s.tbOf) poolB poolOnceVtableLabel poolOnceClosureLabel (poolA + 8#64)) "OnceVtable fails",
     { name := "PoolInitPre.Mapped", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (mappedAtB s poolA 16) "", g s) },
     { name := "PoolInitPre.NoWrap", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (noWrapB poolA 16) "", g s) },
     one "PoolInitPre.forall#3" (fun R s ↦ ownedOffTB R s (poolTl s.tbOf) poolB poolA 16) "POOL is the runtime's or on the stack",
     { name := "PoolInitPre.GotApart", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (gotApartB poolA 16) "", g s) },
     { name := "PoolInitPre.forall#4", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h;
         if s.threadCount < 2 then (.holds, g s)
         else (.notChecked "OPEN: 2 ≤ T; needs PoolImage, WorkerImage, PoolSlots, SpawnHooksIndex, ScratchDtpoff and the spawn statics (this record has more than one thread)", g s) },
     { name := "PoolInitPre.OnceErrnoSlot", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (onceErrnoB s poolB) "", g s) },
     { name := "PoolInitPre.Apart", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (apartB poolA 16 (gotAddr "__errno_location") 8) "", g s) },
     { name := "PoolInitPre.df", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (dfB s) "df is set", g s) },
     { name := "PoolInitPre.eq_hMod", stops := [e], check := fun c ↦ c.at e fun s ↦ (verdictOf (decide ((s.reg .rsp).toNat % 16 = 8)) "", g s) },
     { name := "ColdPool.topology", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (topologyAtB s) "", g s) },
     { name := "ColdPool.worker", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (wordAtB s (s.tbOf + addrOf workerIdDtpoffLabel) 8 0) "WORKER_ID is not 0", g s) },
     { name := "ColdPool.cellAt", stops := [e], check := fun c ↦ c.at e fun s ↦ (.holds, s!"cell = tb + dtpoff(WORKER_ID) by the choice; {g s}") },
     { name := "ColdPool.cellNoWrap", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (noWrapB (s.tbOf + addrOf workerIdDtpoffLabel) 8) "", g s) },
     one "ColdPool.scratch" (fun R s ↦ tlsScratchTB R s (poolTl s.tbOf)) "TlsScratch of the dispatcher's scratch fails",
     { name := "ColdPool.cells", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (cellsGotTB s) "the scratch cell or a thread word is on a GOT slot", g s) },
     one "ColdPool.live" (fun R s ↦ rtPreB R s poolB) "LiveApart is in RtPre",
     one "ColdPool.got" (fun R s ↦ rtPreB R s poolB) "GotSlots is in RtPre",
     one "ColdPool.prog" (fun R s ↦ poolProgB R s (poolTl s.tbOf)) "a byte of PoolProg is unmapped or the runtime's",
     { name := "ColdPool.starts", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (poolStartsB s) "a static of a worker's start meets what a dispatch reads", g s) },
     { name := "ColdPool.keeps", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (poolKeepsB s poolB) "TOPOLOGY, WORKER_ID or the scratch is on the setup's stack or writes", g s) }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
