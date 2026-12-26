module

public import ProverX64V3Clmul.Execute.ExecOnce.DispEnv
public import ProverAsm.Runtime.DispatchRt
public import Bridge.ProverAsm.StatementX64.Image

/-!
# The pool's environment of `segments::run` (x86-64)

`runEnv tb off`, the instance of `DispatchEnv` for a whole run, `SCRATCH` at the `@DTPOFF` `off`. The dispatcher's block
of thread-local storage is `tb`, in both states, and the state is one of

- `Cold`: `POOL` not set up, with what its setup needs (`PoolInitSpec`): the dispatcher's thread-local words, its
  scratch, and with two threads or more std's statics (`StdUsable`, `ColdLayout`);
- `Up`: the pool ready (`PoolReady`), its threads' memory in place.

The runtime's state names the blocks: the dispatcher's is `σ.tls 0`, worker `i`'s `σ.tls i`: the setup makes those, and
the runtime's state names them, so nothing here is chosen before the setup. In both states the bytes read (`RunReads`)
are data memory, none of them the runtime's, and a live block with one is a block of the pool (`RunOk`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (poolMem_congr threadOf_congr once_congr TopologyAt.of_agree)

@[expose] public section

/-- The heap block `b` of the scratch at `sc` in memory `d`: its lines' buffer, if it holds a line. -/
def LineAt (d : DataMem) (sc : BitVec 64) (b : Region) : Prop :=
  ∃ line : BitVec 64 × Nat, WordAt d (sc + 8#64) 8 line.2 ∧ WordAt d (sc + 16#64) 8 line.1.toNat ∧ 0 < line.2 ∧
    b = lineBlock line

section
variable [Kraken.Labels]

/-- The dispatcher's `IN_TASK`. -/
def itOf (σ : RtState) : BitVec 64 := σ.tls 0 + addrOf inTaskDtpoffLabel

/-- The dispatcher's `WORKER_ID`. -/
def cellOf (σ : RtState) : BitVec 64 := σ.tls 0 + addrOf workerIdDtpoffLabel

/-- The workers' scratches, holding `lines`. -/
def scOf (σ : RtState) (off : Nat) (lines : Nat → BitVec 64 × Nat) : Scratches := ⟨σ.tls, off, lines⟩

/-- **The dispatcher's fixed bytes**: `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT`, whole, its `IN_TASK`, `WORKER_ID` and
`SCRATCH` cell. -/
def DispFix (off : Nat) (σ : RtState) (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf poolLabel) 16 q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
    InRange (itOf σ) 1 q ∨ InRange (cellOf σ) 8 q ∨ InRange (scratchCell (σ.tls 0) off) scratchCellBytes q

/-- **The loaded image's read-only regions that the pool's setup reads**, with its callees and a worker's start: the GOT
slots of the C library's functions, the constants, and the word of the vtable that `Once::call` calls through. -/
def setupRo : List (BitVec 64 × Nat) :=
  (poolLibcSyms ++ workerLibcSyms).map (fun l ↦ (gotAddr l, 8)) ++ (poolConsts.map (fun r ↦ (addrOf r.1, r.2)) ++
    (workerConsts ++ [(addrOf spawnHooksTlsIndexLabel, 16), (addrOf poolOnceVtableLabel + 32#64, 8)]))

/-- **The words of `setupRo`** that the setup's contract states: each slot its function, the constants' bytes, the
vtables' words, the offsets in the `tls_index`es `0`. -/
structure SetupImage (d : DataMem) : Prop where
  slots : ∀ l ∈ poolLibcSyms ++ workerLibcSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  template : BytesAt d (addrOf poolNameTemplateLabel) poolNameTemplate
  minStack : BytesAt d (addrOf minStackNameLabel) minStackName
  digits : BytesAt d (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194") topoDigits
  widths : BytesAt d (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.199") topoUtf8Widths
  writeStr : WordAt d (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat
  current : WordAt d (addrOf currentTlsIndexLabel + 8#64) 8 0
  workerId : WordAt d (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  start : WordAt d (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat
  handle : WordAt d (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat
  errno : WordAt d (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat
  hooks : WordAt d (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0
  once : WordAt d (addrOf poolOnceVtableLabel + 32#64) 8 (Kraken.label! poolOnceClosureLabel).toBitVec.toNat

/-- **What the pool's setup and its threads use besides**: the statics it writes, the image's regions that it reads, the
GOT slots of `Once::call` and of the threads' code. -/
def StdBytes (σ : RtState) (q : BitVec 64) : Prop :=
  InStatics (spawnStatics (σ.tls 0)) q ∨ InStatics setupRo q ∨
    InRange (gotAddr "__errno_location") 8 q ∨ ThreadGot q

/-- **The bytes of a pool that is set up**: its memory, its workers' thread-local storage, its threads' memory. -/
def PoolBytes (off : Nat) (σ : RtState) (T : Nat) (p wp : BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ (∃ i < T, TlsByte (scOf σ off fun _ ↦ scratchEmpty) i q) ∨ WorkerMem σ wp T σ.tls d q

/-- `F` of the pool on two threads or more that `d` holds. -/
def OnPool (d : DataMem) (F : Nat → BitVec 64 → BitVec 64 → Prop) : Prop :=
  ∃ T, TopologyAt T d ∧ 2 ≤ T ∧ ∃ p wp, PoolAt p wp T d ∧ F T p wp

/-- `F` if `d` has two threads or more. -/
def OnThreads (d : DataMem) (F : Prop) : Prop := ∃ T, TopologyAt T d ∧ 2 ≤ T ∧ F

/-- **The bytes the pool's state depends on.** -/
def RunReads (off : Nat) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  DispFix off σ q ∨ OnThreads d (StdBytes σ q) ∨ OnPool d fun T p wp ↦ PoolBytes off σ T p wp d q

/-- **The scratches' lines.** -/
def RunLine (off : Nat) (σ : RtState) (d : DataMem) (b : Region) : Prop :=
  LineAt d (scratchCell (σ.tls 0) off) b ∨ OnPool d fun T _ _ ↦ ∃ i < T, LineAt d (scratchCell (σ.tls i) off) b

/-- **The pool's blocks**: the `Pool`, the workers' array, each worker's thread record, started or not. -/
def PoolNeeds (σ : RtState) (T : Nat) (p wp : BitVec 64) (d : DataMem) (b : Region) : Prop :=
  b = (p, poolBytes) ∨ b = (wp, workerBytes * T) ∨
    (∃ i < T, WordAt d (onceAddr wp i) 4 0 ∧ b = (threadOf d wp i, threadBytes)) ∨
    ∃ i, 0 < i ∧ i < T ∧ b = (σ.thr i, threadBytes)

/-- **The live blocks the pool's state names.** -/
def RunNeeds (off : Nat) (σ : RtState) (d : DataMem) (b : Region) : Prop :=
  RunLine off σ d b ∨ OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b

/-- **The thread-local storage of the workers that the pool's setup started** (`TlsByte`): their scratches' cells and
their words. -/
def RunLate (off : Nat) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  OnPool d fun T _ _ ↦ ∃ i, 0 < i ∧ i < T ∧ TlsByte (scOf σ off fun _ ↦ scratchEmpty) i q

/-- **The bytes a dispatch or the pool's setup writes**: `IN_TASK`, the scratches' cells and lines, and with two threads
or more `POOL`, while no pool is there the statics a setup writes, the pool's memory and what a worker's start
writes. -/
def RunWrites (off : Nat) (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (itOf σ) 1 q ∨ InRange (scratchCell (σ.tls 0) off) scratchCellBytes q ∨
    (∃ b, RunLine off σ d b ∧ InRange b.1 b.2 q) ∨
    OnThreads d (InRange (addrOf poolLabel) 16 q ∨
      (¬ OnPool d fun _ _ _ ↦ True) ∧ InStatics (spawnStatics (σ.tls 0)) q) ∨
    OnPool d fun T p wp ↦ PoolMem p wp T d q ∨
      (∃ i < T, InRange (scratchCell (σ.tls i) off) scratchCellBytes q) ∨
      StartMem σ T σ.tls q ∨ ∃ i, 0 < i ∧ i < T ∧ ThreadWord σ.tls i q

/-- **Where the setup's memory lies**: facts about addresses alone.
- `statics`, `pair`, `statOff`: std's statics do not wrap around, are off the runtime's GOT slots, pairwise apart and
  none of the dispatcher's fixed bytes (`StaticsReady` without memory, stack and runtime);
- `poolNw`, `poolGot`, `poolOff`: `POOL` does not wrap around, is off the GOT slots, and is apart from the other fixed
  bytes and from `__errno_location`'s slot (`slotNw`: it does not wrap around);
- `cellNw`, `cellGot`, `cellOff`, `scGot`: `WORKER_ID` and the `SCRATCH` cell are apart, and off the GOT slots;
- `topoNw`: `TOPOLOGY`'s bytes that a dispatch reads do not wrap around;
- `roNw`, `roOff`, `roGot`: the image's regions that the setup reads (`setupRo`) do not wrap around, are off `POOL` and
  std's statics, and those of a worker's start off the GOT slots;
- `cxa`, `dtp`, `vecAl`, `errAl`, `dtorsAl`: `__cxa_thread_atexit_impl` is linked, `off` is `SCRATCH`'s, and three
  objects are aligned. -/
structure ColdLayout (off : Nat) (σ : RtState) : Prop where
  statics : ∀ r ∈ spawnStatics (σ.tls 0), NoWrap r.1 r.2 ∧ GotApart r.1 r.2
  pair : (spawnStatics (σ.tls 0)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
  statOff : ∀ q, InStatics (spawnStatics (σ.tls 0)) q → ¬ DispFix off σ q
  poolNw : NoWrap (addrOf poolLabel) 16
  poolGot : GotApart (addrOf poolLabel) 16
  poolOff : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ InRange (addrOf topologyLabel) 24 q ∧
    ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧ ¬ InRange (itOf σ) 1 q ∧ ¬ InRange (cellOf σ) 8 q ∧
    ¬ InRange (scratchCell (σ.tls 0) off) scratchCellBytes q
  poolSlot : Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8
  slotNw : NoWrap (gotAddr "__errno_location") 8
  cellNw : NoWrap (cellOf σ) 8
  cellGot : ∀ q, InRange (cellOf σ) 8 q → GotApart q 1
  cellOff : ∀ q, InRange (cellOf σ) 8 q → ¬ InRange (scratchCell (σ.tls 0) off) scratchCellBytes q
  scGot : GotApart (scratchCell (σ.tls 0) off) scratchCellBytes
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  roNw : ∀ r ∈ setupRo, NoWrap r.1 r.2
  roOff : ∀ q, InStatics setupRo q → ¬ InStatics (spawnStatics (σ.tls 0)) q ∧ ¬ InRange (addrOf poolLabel) 16 q
  roGot : ∀ r ∈ workerConsts ++ (addrOf spawnHooksTlsIndexLabel, 16) :: workerLibcSyms.map (fun l ↦ (gotAddr l, 8)),
    GotApart r.1 r.2
  cxa : CxaThreadAtexitLinked
  dtp : ScratchDtpoff off
  vecAl : (addrOf ".LCPI1071_0").toNat % 16 = 0
  errAl : (addrOf hrkPathError).toNat % 4 = 0
  dtorsAl : (addrOf dtorsKeyLabel).toNat % 8 = 0

/-- **The pool not set up**, `T` threads: `POOL` all as the image holds it, the dispatcher no pool task, its number `0`,
its scratch in place, no worker's thread, and with two threads or more a count that is a word (`TOPOLOGY`'s setup
gives it), std's statics and the image as the setup needs them. -/
structure Cold (off : Nat) (σ : RtState) (d : DataMem) (T : Nat) : Prop where
  uninit : PoolUninit d
  fresh : ProverAsm.Statement.X64.Fresh d poolLabel
  noPanic : NoPanic d
  inTask : WordAt d (itOf σ) 1 0
  cell : WordAt d (cellOf σ) 8 0
  tls : ∃ line, TlsScratch σ 1 σ.tls off (fun _ ↦ line) d
  alone : ∀ i, 0 < i → σ.tls i = 0
  std : 2 ≤ T → T < 2 ^ 64 ∧ StdUsable (σ.tls 0) d ∧ ColdLayout off σ ∧ SetupImage d

/-- **The pool ready**, `T` threads, at `p`, its workers' array at `wp`, the scratches holding `lines`: `PoolReady`, the
dispatcher no pool task, no line one of the pool's blocks, the other workers' thread-local storage apart from the
dispatcher's fixed bytes, and what a worker's start writes off every `WORKER_ID` (`StartApart`); none of the
dispatcher's fixed bytes in a block of the pool (`fixOff`: a worker that starts later makes its record's words the
pool's); std's environment lock free, and written by no dispatch (`env`). -/
structure UpAt (off : Nat) (σ : RtState) (d : DataMem) (T : Nat) (p wp : BitVec 64)
    (lines : Nat → BitVec 64 × Nat) : Prop where
  ready : PoolReady σ T p wp (cellOf σ) (scOf σ off lines) d
  inTask : WordAt d (itOf σ) 1 0
  linesOff : 2 ≤ T → ∀ i < T, 0 < (lines i).2 → ¬ PoolNeeds σ T p wp d (lineBlock (lines i))
  apart : ∀ i, 0 < i → i < T → ∀ q, TlsByte (scOf σ off fun _ ↦ scratchEmpty) i q → ¬ DispFix off σ q
  start : 2 ≤ T → StartApart σ T σ.tls
  fixOff : 2 ≤ T → ∀ q, DispFix off σ q → ∀ b, PoolNeeds σ T p wp d b → ¬ InRange b.1 b.2 q
  env : 2 ≤ T → WordAt d (addrOf envLockLabel) 4 0 ∧
    ∀ q, InRange (addrOf envLockLabel) 12 q → ¬ RunWrites off σ d q

/-- The pool ready. -/
def Up (off : Nat) (σ : RtState) (d : DataMem) (T : Nat) : Prop := ∃ p wp lines, UpAt off σ d T p wp lines

/-- **The pool's state at a dispatch or between two**, on `T` threads: `TOPOLOGY`'s counts; the bytes read data memory,
none the runtime's, a live block with one of them the pool's; the pool not set up, or ready. -/
structure RunOk (off : Nat) (σ : RtState) (d : DataMem) (T : Nat) : Prop where
  topo : TopologyAt T d
  reads : ∀ q, RunReads off σ d q → ¬ σ.own q ∧ (d.get? q).isSome ∧
    ∀ b ∈ σ.live, InRange b.1 b.2 q → OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b
  pool : Cold off σ d T ∨ Up off σ d T

end

end

public section

/-! ## Uniqueness and agreement -/

section
variable [Kraken.Labels] {off T T' : Nat} {σ σ' : RtState} {d d' : DataMem} {p wp p' wp' : BitVec 64}

/-- `TOPOLOGY` holds one count. -/
theorem topo_eq (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨a, b, h1, h2, -, h3, -⟩ := h
  obtain ⟨a', b', h1', h2', -, h3', -⟩ := h'
  rw [h3, h3', ← h1.2, ← h2.2, h1'.2, h2'.2]

/-- `POOL` holds one pool. -/
theorem pool_eq (h : PoolAt p wp T d) (h' : PoolAt p' wp' T d) : p = p' ∧ wp = wp' := by
  have e1 : p = p' := BitVec.eq_of_toNat_eq (h.1.2.symm.trans h'.1.2)
  subst e1
  exact ⟨rfl, BitVec.eq_of_toNat_eq (h.2.2.2.2.2.2.2.1.2.symm.trans h'.2.2.2.2.2.2.2.1.2)⟩

/-- A pool that is not set up is at no address. -/
theorem no_pool (h : PoolUninit d) : ¬ PoolAt p wp T d := fun h' ↦ by
  have := h.2.symm.trans h'.2.1.2
  omega

omit [Kraken.Labels] in
/-- The scratch's words name one line. -/
theorem line_eq {sc : BitVec 64} {l l' : BitVec 64 × Nat} (h1 : WordAt d (sc + 8#64) 8 l.2)
    (h2 : WordAt d (sc + 16#64) 8 l.1.toNat) (h1' : WordAt d (sc + 8#64) 8 l'.2)
    (h2' : WordAt d (sc + 16#64) 8 l'.1.toNat) : l = l' :=
  Prod.ext (BitVec.eq_of_toNat_eq (h2.2.symm.trans h2'.2)) (h1.2.symm.trans h1'.2)

omit [Kraken.Labels] in
/-- Byte `i < n` past `a` is in the `n` bytes from `a`. -/
theorem inR {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Kraken.Labels] in
/-- A word inside `N` bytes from `a` on which the memories agree. -/
theorem word_in {a : BitVec 64} {N o n v : Nat} (hN : o + n ≤ N)
    (hag : ∀ q, InRange a N q → d'.get? q = d.get? q) (h : WordAt d (a + BitVec.ofNat 64 o) n v) :
    WordAt d' (a + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ hag _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inR (by omega))

omit [Kraken.Labels] in
/-- The first word of `N` bytes on which the memories agree. -/
theorem word_in0 {a : BitVec 64} {N n v : Nat} (hN : n ≤ N) (hag : ∀ q, InRange a N q → d'.get? q = d.get? q)
    (h : WordAt d a n v) : WordAt d' a n v :=
  h.of_agree fun _ hi ↦ hag _ (inR (by omega))

omit [Kraken.Labels] in
/-- `LineAt` reads the scratch's cell. -/
theorem lineAt_congr {sc : BitVec 64} {b : Region}
    (hag : ∀ q, InRange sc scratchCellBytes q → d'.get? q = d.get? q) : LineAt d' sc b ↔ LineAt d sc b := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨l, word_in (o := 8) (by decide) (fun q hq ↦ (hag q hq).symm) h1,
      word_in (o := 16) (by decide) (fun q hq ↦ (hag q hq).symm) h2, h3⟩
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨l, word_in (o := 8) (by decide) hag h1, word_in (o := 16) (by decide) hag h2, h3⟩

/-- `TOPOLOGY` where the memories agree on the dispatcher's fixed bytes. -/
theorem topo_congr (hag : ∀ q, DispFix off σ q → d'.get? q = d.get? q) (h : TopologyAt T d) : TopologyAt T d' :=
  TopologyAt.of_agree h fun _ hi ↦ hag _ (.inl (inR (Nat.lt_of_lt_of_le hi (by decide))))

/-- **A byte of the dispatcher's is written by the setup or a dispatch, or one of the pool's variables** (`PoolVars`),
with two threads or more: read-only data off both is off all of `DispFix`. -/
theorem dispFix_writes (h : TopologyAt T d) (hT : 2 ≤ T) {q : BitVec 64} (hq : DispFix off σ q) :
    RunWrites off σ d q ∨ PoolVars σ q := by
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact .inr (.inl hq)
  · exact .inl (.inr (.inr (.inr (.inl ⟨T, h, hT, .inl hq⟩))))
  · exact .inr (.inr (.inl hq))
  · exact .inl (.inl hq)
  · exact .inr (.inr (.inr hq))
  · exact .inl (.inr (.inl hq))

/-- `OnThreads` on memories that hold the same count. -/
theorem onThreads_congr {F : Prop} (h : TopologyAt T d) (h' : TopologyAt T d') : OnThreads d' F ↔ OnThreads d F :=
  ⟨fun ⟨_, ht, h2, hf⟩ ↦ ⟨T, h, topo_eq ht h' ▸ h2, hf⟩, fun ⟨_, ht, h2, hf⟩ ↦ ⟨T, h', topo_eq ht h ▸ h2, hf⟩⟩

theorem onThreads_iff {F F' : Prop} (h : F ↔ F') : OnThreads d F ↔ OnThreads d F' := by rw [propext h]

/-- std's environment lock is one of the statics a setup writes. -/
theorem env_stat {tb q : BitVec 64} (h : InRange (addrOf envLockLabel) 12 q) : InStatics (spawnStatics tb) q :=
  ⟨(addrOf envLockLabel, 12), List.mem_append_left _ (by simp), h⟩

/-- With two threads or more the environment reads std's environment lock. -/
theorem env_reads (h : TopologyAt T d) (hT : 2 ≤ T) {q : BitVec 64} (hq : InRange (addrOf envLockLabel) 12 q) :
    RunReads off σ d q :=
  .inr (.inl ⟨T, h, hT, .inl (env_stat hq)⟩)

/-- **std's environment lock is none of the pool's bytes and none that a worker's start writes**, started or late. -/
theorem UpAt.env_pool {lines : Nat → BitVec 64 × Nat} (hu : UpAt off σ d T p wp lines) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : InRange (addrOf envLockLabel) 12 q) : ¬ PoolMem p wp T d q ∧ ¬ LateMem σ T σ.tls q := by
  have key : ∀ {F : Prop}, (F → PoolMem p wp T d q ∨
      (∃ i < T, InRange (scratchCell (σ.tls i) off) scratchCellBytes q) ∨
      StartMem σ T σ.tls q ∨ ∃ i, 0 < i ∧ i < T ∧ ThreadWord σ.tls i q) → ¬ F := fun h hf ↦
    (hu.env hT).2 q hq (.inr (.inr (.inr (.inr ⟨T, hu.ready.1.1, hT, p, wp, (hu.ready.1.2.1 hT).pool, h hf⟩))))
  exact ⟨key .inl, key fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h)))
    fun ⟨i, h0, hi, h⟩ ↦ .inr (.inr (.inr ⟨i, h0, hi, .inl h⟩))⟩

/-- `OnPool` on memories that hold the same count and pool. -/
theorem onPool_congr {F F' : Nat → BitVec 64 → BitVec 64 → Prop} (h : TopologyAt T d) (h' : TopologyAt T d')
    (hp : 2 ≤ T → ∀ p wp, PoolAt p wp T d' ↔ PoolAt p wp T d)
    (hF : 2 ≤ T → ∀ p wp, PoolAt p wp T d → (F' T p wp ↔ F T p wp)) : OnPool d' F' ↔ OnPool d F := by
  constructor
  · rintro ⟨T1, ht, h2, p, wp, hpa, hf⟩
    obtain rfl := topo_eq ht h'
    have hpa' := (hp h2 p wp).mp hpa
    exact ⟨_, h, h2, p, wp, hpa', (hF h2 p wp hpa').mp hf⟩
  · rintro ⟨T1, ht, h2, p, wp, hpa, hf⟩
    obtain rfl := topo_eq ht h
    exact ⟨_, h', h2, p, wp, (hp h2 p wp).mpr hpa, (hF h2 p wp hpa).mpr hf⟩

/-- What the environment reads, writes and names depends on the runtime's state only through its threads. -/
theorem of_threads (h : SameThreads σ σ') : RunReads off σ' = RunReads off σ ∧ RunWrites off σ' = RunWrites off σ ∧
    RunNeeds off σ' = RunNeeds off σ ∧ RunLine off σ' = RunLine off σ ∧ PoolNeeds σ' = PoolNeeds σ ∧
    itOf σ' = itOf σ ∧ cellOf σ' = cellOf σ ∧ (∀ l, scOf σ' off l = scOf σ off l) ∧ DispFix off σ' = DispFix off σ ∧
    ColdLayout off σ' = ColdLayout off σ := by
  obtain ⟨o, l, t, r, a⟩ := σ
  obtain ⟨o', l', t', r', a'⟩ := σ'
  have h1 : t' = t := h.1
  have h2 : r' = r := h.2
  subst h1 h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl,
    propext ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩ ↦
        ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩ ↦
        ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u⟩⟩⟩

end

/-! ## A step that keeps the bytes read -/

section
variable [Kraken.Labels] {off T : Nat} {σ σ' : RtState} {d d' : DataMem}

namespace RunOk

/-- The pool in `d'` is the one in `d`. -/
theorem pool_iff (h : RunOk off σ d T) (hag : ∀ q, RunReads off σ d q → d'.get? q = d.get? q) (hT : 2 ≤ T)
    (p wp : BitVec 64) : PoolAt p wp T d' ↔ PoolAt p wp T d := by
  have hfix : ∀ q, DispFix off σ q → d'.get? q = d.get? q := fun q hq ↦ hag q (.inl hq)
  have hps : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q := fun q hq ↦ hfix q (.inr (.inl hq))
  rcases h.pool with hc | ⟨p0, wp0, lines, hu⟩
  · refine ⟨fun hp ↦ absurd hp (no_pool (word_in (o := 8) (by decide) hps hc.uninit)),
      fun hp ↦ absurd hp (no_pool hc.uninit)⟩
  · have hp0 := (hu.ready.1.2.1 hT).pool
    have hp0' : PoolAt p0 wp0 T d' := PoolAt.of_agree hT hp0 fun q hq _ ↦ by
      rcases hq with hq | hq | hq
      · exact hag q (.inr (.inr ⟨T, h.topo, hT, p0, wp0, hp0, .inl hq⟩))
      · exact hps q (Nat.lt_of_lt_of_le hq (by decide))
      · exact hfix q (.inr (.inr (.inl hq)))
    constructor
    · intro hp
      obtain ⟨rfl, rfl⟩ := pool_eq hp hp0'
      exact hp0
    · intro hp
      obtain ⟨rfl, rfl⟩ := pool_eq hp hp0
      exact hp0'

/-- **The bytes read and the pool's blocks after a step that keeps the pool's place and the workers' array** are those
before it, whatever the scratches hold. -/
theorem same_pool (h : RunOk off σ d T) (ht' : TopologyAt T d')
    (hpi : 2 ≤ T → ∀ p wp, PoolAt p wp T d' ↔ PoolAt p wp T d)
    (harr : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) :
    (∀ q, RunReads off σ d' q ↔ RunReads off σ d q) ∧
      ∀ b, OnPool d' (fun T p wp ↦ PoolNeeds σ T p wp d' b) ↔ OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b := by
  have honce : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ i < T,
      (WordAt d' (onceAddr wp i) 4 0 ↔ WordAt d (onceAddr wp i) 4 0) ∧
      threadOf d' wp i = threadOf d wp i := fun hT p wp hp i hi ↦
    ⟨⟨once_congr hi fun q hq ↦ (harr hT p wp hp q hq).symm, once_congr hi (harr hT p wp hp)⟩,
      threadOf_congr hi (harr hT p wp hp)⟩
  refine ⟨fun q ↦ ?_, fun b ↦ ?_⟩
  · refine or_congr Iff.rfl (or_congr (onThreads_congr h.topo ht') (onPool_congr h.topo ht' hpi fun hT p wp hp ↦ ?_))
    refine or_congr (poolMem_congr (harr hT p wp hp) q) (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ by
      rw [(honce hT p wp hp i hi).1, (honce hT p wp hp i hi).2]
  · exact onPool_congr h.topo ht' hpi fun hT p wp hp ↦ or_congr Iff.rfl (or_congr Iff.rfl (or_congr
      (exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [(honce hT p wp hp i hi).1, (honce hT p wp hp i hi).2])
      Iff.rfl))

/-- **The bytes and blocks after a step that keeps the pool's place, the workers' array and the scratches' cells** are
those before it. -/
theorem same_of (h : RunOk off σ d T) (ht' : TopologyAt T d')
    (hpi : 2 ≤ T → ∀ p wp, PoolAt p wp T d' ↔ PoolAt p wp T d)
    (harr : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q)
    (hcell0 : ∀ q, InRange (scratchCell (σ.tls 0) off) scratchCellBytes q → d'.get? q = d.get? q)
    (hcell : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ i < T, ∀ q,
      InRange (scratchCell (σ.tls i) off) scratchCellBytes q → d'.get? q = d.get? q) :
    (∀ q, RunReads off σ d' q ↔ RunReads off σ d q) ∧ (∀ q, RunWrites off σ d' q ↔ RunWrites off σ d q) ∧
      (∀ b, RunNeeds off σ d' b ↔ RunNeeds off σ d b) ∧ (∀ b, RunLine off σ d' b ↔ RunLine off σ d b) ∧
      ∀ b, OnPool d' (fun T p wp ↦ PoolNeeds σ T p wp d' b) ↔ OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b := by
  obtain ⟨hread, hneed⟩ := h.same_pool ht' hpi harr
  have hline : ∀ b, RunLine off σ d' b ↔ RunLine off σ d b := fun b ↦
    or_congr (lineAt_congr hcell0)
      (onPool_congr h.topo ht' hpi fun hT p wp hp ↦ exists_congr fun i ↦ and_congr_right fun hi ↦
        lineAt_congr (hcell hT p wp hp i hi))
  refine ⟨hread, fun q ↦ ?_, fun b ↦ or_congr (hline b) (hneed b), hline, hneed⟩
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr (exists_congr fun b ↦ and_congr_left' (hline b)) (or_congr
      ((onThreads_congr h.topo ht').trans (onThreads_iff (or_congr Iff.rfl (and_congr_left' (not_congr
        (onPool_congr h.topo ht' hpi fun _ _ _ _ ↦ Iff.rfl)))))) (onPool_congr h.topo ht' hpi fun hT p wp hp ↦ ?_))))
  exact or_congr (poolMem_congr (harr hT p wp hp) q) Iff.rfl

/-- **The bytes and blocks after a step that keeps the bytes read** are those before it. -/
theorem same (h : RunOk off σ d T) (hag : ∀ q, RunReads off σ d q → d'.get? q = d.get? q) :
    (∀ q, RunReads off σ d' q ↔ RunReads off σ d q) ∧ (∀ q, RunWrites off σ d' q ↔ RunWrites off σ d q) ∧
      (∀ b, RunNeeds off σ d' b ↔ RunNeeds off σ d b) ∧ (∀ b, RunLine off σ d' b ↔ RunLine off σ d b) ∧
      ∀ b, OnPool d' (fun T p wp ↦ PoolNeeds σ T p wp d' b) ↔ OnPool d fun T p wp ↦ PoolNeeds σ T p wp d b := by
  have hfix : ∀ q, DispFix off σ q → d'.get? q = d.get? q := fun q hq ↦ hag q (.inl hq)
  have ht' := topo_congr hfix h.topo
  -- The workers' array and their cells agree.
  have harr : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q :=
    fun hT p wp hp q hq ↦ hag q (.inr (.inr ⟨T, h.topo, hT, p, wp, hp, .inl ⟨hT, .inr (.inl hq)⟩⟩))
  have hcell : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ i < T, ∀ q,
      InRange (scratchCell (σ.tls i) off) scratchCellBytes q → d'.get? q = d.get? q :=
    fun hT p wp hp i hi q hq ↦ hag q (.inr (.inr ⟨T, h.topo, hT, p, wp, hp, .inr (.inl ⟨i, hi, .inl hq⟩)⟩))
  exact h.same_of ht' (fun hT ↦ h.pool_iff hag hT) harr (fun q hq ↦ hfix q (.inr (.inr (.inr (.inr (.inr hq)))))) hcell

/-- **The blocks named are live.** -/
theorem needs_live (h : RunOk off σ d T) {b : Region} (hb : RunNeeds off σ d b) : b ∈ σ.live := by
  have hT1 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.topo
    exact h1
  -- A line that a scratch in place names.
  have lineL : ∀ {n : Nat} {lines : Nat → BitVec 64 × Nat} {i : Nat}, TlsScratch σ n σ.tls off lines d → i < n →
      LineAt d (scratchCell (σ.tls i) off) b → b ∈ σ.live := by
    rintro n lines i htls hi ⟨l, h1, h2, hpos, rfl⟩
    obtain ⟨⟨-, g1, g2, -⟩, hl, -⟩ := htls i hi
    obtain rfl := line_eq g1 g2 h1 h2
    exact hl hpos
  rcases h.pool with hc | ⟨p, wp, lines, hu⟩
  · obtain ⟨line, htls⟩ := hc.tls
    rcases hb with (hb | ⟨_, -, -, _, _, hp, -⟩) | ⟨_, -, -, _, _, hp, -⟩
    · exact lineL htls (by decide) hb
    · exact absurd hp (no_pool hc.uninit)
    · exact absurd hp (no_pool hc.uninit)
  · have htls : TlsScratch σ T σ.tls off lines d := hu.ready.1.2.2.2.1
    rcases hb with (hb | ⟨T1, ht, h2, _, _, -, i, hi, hb⟩) | ⟨T1, ht, h2, p1, wp1, hp, hb⟩
    · exact lineL htls hT1 hb
    · obtain rfl := topo_eq ht h.topo
      exact lineL htls hi hb
    · obtain rfl := topo_eq ht h.topo
      obtain ⟨rfl, rfl⟩ := pool_eq hp (hu.ready.1.2.1 h2).pool
      obtain ⟨hl1, hl2, hl3, hl4⟩ := hu.ready.1.2.2.2.2.2.2.1 h2
      rcases hb with rfl | rfl | ⟨i, hi, ho, rfl⟩ | ⟨i, h0, hi, rfl⟩
      · exact hl1
      · exact hl2
      · exact (hl3 i hi ho).1
      · exact (hl4 i h0 hi).1

end RunOk

end

end

end ProverX64V3Clmul.Execute.ExecOnce
