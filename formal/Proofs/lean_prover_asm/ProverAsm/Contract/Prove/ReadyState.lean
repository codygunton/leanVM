module

public import ProverAsm.Contract.Prove.ImageReturn
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.X64.PoolInitReady
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Contract.Commit.Layout
public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# The mutable state between two calls

A legal call is the process's first one, or one that starts after an earlier call returned. The immutable image is the
same for both (`CallImage`). The statics are not: the first call finds them as the file holds them. A later one finds
the pool, `TOPOLOGY` and `TABLES` as an earlier call left them.

- `ReadyState`: the statics at a legal call, each cold or as a call leaves it. `M` is the memory that they hold.
- `PoolStatics`: the statics that the pool's threads write (`startStatics`). They are writable objects of the image, so
  they have their own part of `ReadyState` and are not in `M`. `lateMem_iff` splits what the threads write
  (`LateMem`) into them and the threads' own memory (`LateOwn`), which is in `M`.
- `MemSafe`: `M` is off the runtime's memory, the GOT slots and the image.
- `LoadedImage.ready`, `ownThread_safe`: the cold case, from `LoadedImage` and `ProcessStart`.
- `PoolWarm.of_dispatchRt`: the pool after the last dispatch of a call (`DispatchRt`).
- `ReadyState.kept`: the caller's own code between two calls keeps it, if it leaves `Held` alone.
- `next_call`: a return with `ReadyState` gives the next legal call its `EntryPre`, `CallImage` and `ReadyState`.

It covers calls one after the other on the process's first thread. It does not cover a call from inside a pool task, two
calls at the same time, or a caller that takes memory from the runtime between the calls: the next call's objects are
off all that the runtime and the statics hold at the return.

It also does not cover a worker that starts between the calls: `next_call` asks that all held bytes keep their values
from the return to the next entry, and such a worker writes some (`LateMem`).

**Not covered.** `bounded_dlog`'s static `TABLE`: no contract of the package says what it holds once it is built.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input InputAt OutputAt EntryPre)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady DispatchRt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-- **The writable statics whose values a call reads**, with their sizes. -/
def readyStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (spawnMinLabel, 8), (minStackDlsymLabel, 8),
    (envLockLabel, 12), (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1), (gPowTablesLabel, 56)]

/-- **The image lists what the cold case needs**: the statics, those of the pool's threads, the three `Once` words,
`TABLES`' alignment and the dispatcher's thread-locals. -/
structure HasStatics (I : Image) : Prop where
  statics : ∀ l ∈ readyStatics, l ∈ I.statics
  starts : ∀ l ∈ startStatics, l ∈ I.statics
  topology : (topologyLabel, 16) ∈ I.onces
  pool : (poolLabel, 8) ∈ I.onces
  tables : (gPowTablesLabel, 48) ∈ I.onces
  align : (gPowTablesLabel, 8) ∈ I.aligns
  scratch : (scratchDtpoffLabel, scratchCellBytes) ∈ I.locals
  worker : (workerIdDtpoffLabel, 8) ∈ I.locals
  inTask : (inTaskDtpoffLabel, 1) ∈ I.locals
  hooks : (spawnHooksDtpoffLabel, 16) ∈ I.locals

theorem executeImage_statics : HasStatics executeImage where
  statics := by decide +kernel
  starts := by decide +kernel
  topology := by decide +kernel
  pool := by decide +kernel
  tables := by decide +kernel
  align := by decide +kernel
  scratch := by decide +kernel
  worker := by decide +kernel
  inTask := by decide +kernel
  hooks := by decide +kernel

theorem HasStatics.mono {I J : Image} (hs : I.Sub J) (h : HasStatics I) : HasStatics J where
  statics l hl := hs.statics (h.statics l hl)
  starts l hl := hs.statics (h.starts l hl)
  topology := hs.onces h.topology
  pool := hs.onces h.pool
  tables := hs.onces h.tables
  align := hs.aligns h.align
  scratch := hs.locals h.scratch
  worker := hs.locals h.worker
  inTask := hs.locals h.inTask
  hooks := hs.locals h.hooks

theorem proveImage_statics : HasStatics proveImage := executeImage_statics.mono execute_sub_prove

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off n unit : Nat}
  {R M : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData} {d d' : DataMem}

/-! ## The state -/

/-- **The dispatcher's thread-locals**, the byte `p` of them: `SCRATCH`, `WORKER_ID` at `cell`, `IN_TASK` and
`SPAWN_HOOKS`. -/
def OwnThread (tb cell : BitVec 64) (off : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell tb off) scratchCellBytes p ∨ InRange cell 8 p ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRange (spawnHooksCell tb) 16 p

/-- **The pool before its first use**: `POOL` is not set up, std's statics are usable, the dispatcher's number is `0`,
no worker's thread exists, and the dispatcher's `SCRATCH` holds a line in `M` that is none of `TABLES`' buffers, or none. -/
structure PoolCold (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  once : PoolUninit d
  std : StdUsable tb d
  worker : ProverAsm.Runtime.WordAt d cell 8 0
  threads : ∀ i, 0 < i → σ.tls i = 0
  scratch : ∃ line, TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d ∧
    ∀ p, InRange (lineBlock line).1 (lineBlock line).2 p → M p ∧ ¬ InRegions (gPowBlocks d) p

/-- The byte `p` is in one of the statics that the code of the pool's threads can write. -/
def StartStatic (p : BitVec 64) : Prop := ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 p

/-- **The threads' own part of what they write between two dispatches**: each worker's record, the thread-locals that
its start writes, and its `WORKER_ID`. -/
def LateOwn (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  (∃ i, 0 < i ∧ i < T ∧
      (InRange (σ.thr i) threadBytes p ∨ ∃ l ∈ startLocals, InRange (tbs i + addrOf l.1) l.2 p)) ∨
    ∃ i, 0 < i ∧ i < T ∧ InRange (tbs i + addrOf workerIdDtpoffLabel) 8 p

/-- **What the pool's threads write is their own memory and the statics of `PoolStatics`.** -/
theorem lateMem_iff {T : Nat} {tbs : Nat → BitVec 64} {p : BitVec 64} :
    LateMem σ T tbs p ↔ LateOwn σ T tbs p ∨ StartStatic p := by
  constructor
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

/-- **The statics of the pool's threads** (`startStatics`), in the memory `d` with the runtime at `σ`. By label:

- `ThreadId::new`'s `COUNTER`, 8 bytes: the last thread id given. Each spawn takes one, so the pool's setup writes it.
- the thread-local destructors' key `enable::DTORS`, 16 bytes: a thread writes it at its start if it is `0`.
- `SPIN_LOCK` and `LOCK` of the table of the guard pages, 8 bytes each: a thread takes and gives them back when it ends.

**Who writes them, and when**: before the pool's setup only the calling thread. After it, with two threads or more, a
worker too, at any time, also between two calls (`LateMem`, `lateMem_iff`). So no value is stated. What holds at each
time is that they are data memory, off the runtime's memory and the live blocks. -/
structure PoolStatics (σ : RtState) (d : DataMem) : Prop where
  mapped : ∀ l ∈ startStatics, Mapped d (addrOf l.1) l.2
  noWrap : ∀ l ∈ startStatics, NoWrap (addrOf l.1) l.2
  off : ∀ p, StartStatic p → ¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p

/-- **Where the pool and its threads are, beside `PoolReady`**, with two threads or more. Each clause compares places that the pool's setup fixed, or that
the allocator handed out while the others were live; the runtime's contracts say it at the setup, a dispatch keeps it (`PoolPlaces.of_dispatchRt`), and
`PoolReady` alone does not give it (a scratch's lines could be the `Pool` itself).

- `start`: what a worker's start writes is off every worker's `WORKER_ID`;
- `lines`: no scratch's line is in the pool's memory or in a thread's record;
- `cells`: a worker's `SCRATCH` cell is none of the program's bytes that a dispatch or a start names (`PoolProg`: the statics, `IN_TASK`). -/
structure PoolPlaces (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop where
  start : StartApart σ T sc.tbs
  lines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
    ¬ PoolMem pool wp T d q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ.thr j) threadBytes q
  cells : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ PoolProg (sc.tbs 0) cell q

/-- **What this state reads and no dispatch writes**: `TABLES`' buffers, the statics whose values a call reads, the dispatcher's `SPAWN_HOOKS`. -/
def Still (tb : BitVec 64) (d : DataMem) (p : BitVec 64) : Prop :=
  InRegions (gPowBlocks d) p ∨ (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 p) ∨ InRange (spawnHooksCell tb) 16 p

/-- **The pool between two dispatches**: `PoolReady`, `PoolPlaces`, and all that its threads can write or keep is in `M`, but for the
statics of `PoolStatics`, and off what no dispatch writes (`Still`). -/
def PoolWarm (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧
    (2 ≤ T → PoolPlaces σ T pool wp cell sc d) ∧ ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p → M p ∧ ¬ Still tb d p

/-- **The statics at a legal call**, in the memory `d` with the runtime at `σ`, the memory that they hold in `M`:

- `topology`: `TOPOLOGY` not detected, or detected with a number of threads below `2 ^ 64`;
- `pool`: the pool before its first use, or between two dispatches;
- `starts`: the statics that the pool's threads write, which are not in `M`;
- `tables`, `tablesMem`: `g_pow`'s `TABLES` not built, or built with its buffers live and in `M`;
- `panic`, `env`, `random`, `inTask`: no thread panics, std's lock of the environment is free, the statics of
  `hashmap_random_keys` are usable, and the dispatcher is in no task. -/
structure ReadyState (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  topology : ProverAsm.Runtime.WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨
    ∃ T < 2 ^ 64, TopologyAt T d
  pool : PoolCold σ tb cell off M d ∨ PoolWarm σ tb cell off M d
  starts : PoolStatics σ d
  tables : GPowTablesAt σ d
  tablesMem : ∀ p, InRegions (gPowBlocks d) p → M p
  panic : NoPanic d
  env : ProverAsm.Runtime.WordAt d (addrOf envLockLabel) 4 0
  random : RandomStatics d
  inTask : ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  thread : ∀ p, OwnThread tb cell off p → M p

/-- **What the threads of a warm pool write** is in `M` or in one of the statics of `PoolStatics`. -/
theorem PoolWarm.late (h : PoolWarm σ tb cell off M d) : ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧
    PoolReady σ T pool wp cell sc d ∧ (2 ≤ T → ∀ p, LateMem σ T sc.tbs p → M p ∨ StartStatic p) := by
  obtain ⟨T, pool, wp, sc, h1, h2, h3, -, h4⟩ := h
  exact ⟨T, pool, wp, sc, h1, h2, h3, fun h2 p hp =>
    (lateMem_iff.mp hp).imp_left fun hp => (h4 p (.inr (.inr (.inr ⟨h2, hp⟩)))).1⟩

/-- **The statics' memory is the program's**: none of it is the runtime's, a GOT slot's or the image's. -/
def MemSafe (I : Image) (σ : RtState) (M : BitVec 64 → Prop) : Prop :=
  ∀ p, M p → ¬ σ.own p ∧ GotApart p 1 ∧ ¬ InRegions (I.fixed ++ I.writable) p

/-! ## A change of memory that leaves the state alone -/

theorem gPowBlocks_built (h : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0) :
    gPowBlocks d = (List.range 2).map fun k ↦
      (BitVec.ofNat 64 (wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 8) := ite_eq_left h

theorem gPowBlocks_none (h : ¬ wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0) : gPowBlocks d = [] := ite_eq_right h

/-- `TABLES`' buffers depend on its 56 bytes only. -/
theorem gPowBlocks_same (ha : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
    d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)) : gPowBlocks d' = gPowBlocks d := by
  have hw : ∀ k n, k + n ≤ 56 → wordOf d' (addrOf gPowTablesLabel + BitVec.ofNat 64 k) n =
      wordOf d (addrOf gPowTablesLabel + BitVec.ofNat 64 k) n := fun k n hkn =>
    ProverAsm.Runtime.wordOf_congr fun i hi => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ha _ (by omega)
  have h48 : wordOf d' (addrOf gPowTablesLabel + 48#64) 4 = wordOf d (addrOf gPowTablesLabel + 48#64) 4 :=
    hw 48 4 (by omega)
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  · rw [gPowBlocks_built h0, gPowBlocks_built (h48.trans h0)]
    refine List.map_congr_left fun k hk => ?_
    have hk2 : k < 2 := List.mem_range.mp hk
    exact Prod.ext (congrArg (BitVec.ofNat 64) (hw (24 * k + 8) 8 (by omega)))
      (congrArg (8 * ·) (hw (24 * k) 8 (by omega)))
  · rw [gPowBlocks_none h0, gPowBlocks_none fun h => h0 (h48.symm.trans h)]

/-- **`TABLES` survives** a change of memory that keeps its 56 bytes and its buffers. -/
theorem gPowTables_same (h : GPowTablesAt σ d)
    (ha : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (gPowBlocks d) p → d'.get? p = d.get? p) : GPowTablesAt σ d' := by
  obtain ⟨hown, hmap, hnw, hal, hst⟩ := h
  have hw : ∀ k, ∀ i < 8, k + 8 ≤ 56 → d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k i hi hk => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ha _ (by omega)
  have h48 : ∀ v, ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 v →
      ProverAsm.Runtime.WordAt d' (addrOf gPowTablesLabel + 48#64) 4 v := fun _ hv =>
    hv.of_agree fun i hi => hw 48 i (by omega) (by omega)
  refine ⟨hown, fun i hi => by
    rw [ha i hi]
    exact hmap i hi, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hv⟩
  · exact .inl (h48 3 h3)
  refine .inr ⟨h48 0 h0, fun k hk2 => ?_⟩
  obtain ⟨buf, cap, hc, hp, hl, hle, hlive, hks⟩ := hv k hk2
  have hbuf : ((buf, 8 * cap) : BitVec 64 × Nat) ∈ gPowBlocks d := by
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, Prod.ext ?_ ?_⟩
    · exact (congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    · exact congrArg (8 * ·) e2
  refine ⟨buf, cap, ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi => hw (24 * k) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hp fun i hi => hw (24 * k + 8) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hl fun i hi => hw (24 * k + 16) i hi (by omega),
    hle, hlive, hks.1, fun i hi => (hb _ ⟨_, hbuf, ProverAsm.Runtime.inRange_add ?_⟩).trans (hks.2 i hi)⟩
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range] at hi
  show i < 8 * cap
  omega

/-- **The cold pool survives** a change of memory that keeps the statics' bytes, but for `TOPOLOGY`'s, and `M`. -/
theorem PoolCold.kept (h : PoolCold σ tb cell off M d) (hk : Kept d d') (hth : ∀ p, OwnThread tb cell off p → M p)
    (hM : ∀ p, M p → d'.get? p = d.get? p)
    (hs : ∀ l ∈ readyStatics, l.1 ≠ topologyLabel → ∀ i < l.2, d'.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      d.get? (addrOf l.1 + BitVec.ofNat 64 i)) : PoolCold σ tb cell off M d' where
  once := ProverAsm.Runtime.WordAt.of_agree h.once fun i hi => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hs (poolLabel, 16) (by decide +kernel) (by decide +kernel) _
      (show 8 + i < 16 by omega)
  std := by
    obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h.std
    have hhook : ∀ i < 16, d'.get? (spawnHooksCell tb + BitVec.ofNat 64 i) =
        d.get? (spawnHooksCell tb + BitVec.ofNat 64 i) := fun _ hi =>
      hM _ (hth _ (.inr (.inr (.inr (ProverAsm.Runtime.inRange_add hi)))))
    have hmin : ∀ i < 8, d'.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i) =
        d.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i) :=
      hs (minStackDlsymLabel, 8) (by decide +kernel) (by decide +kernel)
    have hsp : ∀ i < 8, d'.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i) =
        d.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i) :=
      hs (spawnMinLabel, 8) (by decide +kernel) (by decide +kernel)
    refine ⟨h1.of_agree fun i hi => hs (envLockLabel, 12)
        (by decide +kernel) (by decide +kernel) i (show i < 12 by omega),
      h2.imp (fun h => h.of_agree hmin) fun h => h.imp (fun h => h.of_agree hmin) fun h => h.of_agree hmin,
      h3.of_agree fun i hi => hhook i (by omega), ⟨b, hb, h4.of_agree fun i hi => ?_⟩,
      h5.imp (fun h => h.of_agree hsp) fun h => h.of_agree hsp⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hhook _ (by omega)
  worker := h.worker.of_agree fun _ hi => hM _ (hth _ (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
  threads := h.threads
  scratch := by
    obtain ⟨line, ht, hl⟩ := h.scratch
    refine ⟨line, fun i hi => ?_, fun p hp => by rw [gPowBlocks_same (hs (gPowTablesLabel, 56) (by decide +kernel) (by decide +kernel))]; exact hl p hp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ht i hi
    exact ⟨ScratchAt.of_sameOutside h1 hk (R := fun q => d'.get? q ≠ d.get? q) (fun _ hq => Classical.not_not.mp hq)
      fun _ hj _ e => e (hM _ (hth _ (.inl (ProverAsm.Runtime.inRange_add hj)))), h2, h3, h4, h5,
      fun p hp => ⟨hk p (h6 p hp).1, (h6 p hp).2⟩, h7⟩

/-- **`PoolPlaces` in another memory**, at a runtime with the same threads, where the pool's memory is what it was. -/
theorem PoolPlaces.of_mem {σ' : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (h : PoolPlaces σ T pool wp cell sc d) (ht : SameThreads σ σ')
    (hp : ∀ q, PoolMem pool wp T d' q → PoolMem pool wp T d q) : PoolPlaces σ' T pool wp cell sc d' where
  start := by
    have := h.start
    unfold StartApart StartMem at this ⊢
    rwa [ht.2]
  lines i hi q hq := by
    obtain ⟨h1, h2⟩ := h.lines i hi q hq
    exact ⟨fun hx => h1 (hp q hx), by rw [ht.2]; exact h2⟩
  cells := h.cells

/-- **A dispatch keeps `PoolPlaces`**, if the blocks that the call may free have no byte of the pool or of a thread's record: a byte of a new line was the
runtime's, unmapped, an old line's or in such a block, and the pool's blocks are none of these. -/
theorem PoolPlaces.of_dispatchRt {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {freed : List (BitVec 64 × Nat)}
    {lines : Nat → BitVec 64 × Nat} {m0 m : MachineData} (h0 : PoolPlaces σ0 T pool wp cell sc m0.dmem) (hT : 2 ≤ T) (hla : LiveApart σ0 m0.dmem)
    (hr : PoolReady σ0 T pool wp cell sc m0.dmem) (h : DispatchRt rt σ0 σ pool wp cell T sc freed lines m0 m)
    (hf : ∀ q, InRegions freed q → ¬ PoolMem pool wp T m0.dmem q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ0.thr j) threadBytes q) :
    PoolPlaces σ T pool wp cell { sc with lines := lines } m.dmem := by
  obtain ⟨-, -, -, hpm, hln, -, -, ht⟩ := h
  obtain ⟨-, -, -, hlv⟩ := hr.1.2.2.2.2.2.2.1 hT
  have thr : ∀ j, 0 < j → j < T → ∀ {q}, InRange (σ0.thr j) threadBytes q → ¬ (σ0.own q ∨ (m0.dmem.get? q).isNone) := fun j j0 hj q hq hx => by
    obtain ⟨hk, he⟩ : (q - σ0.thr j).toNat < threadBytes ∧ σ0.thr j + BitVec.ofNat 64 (q - σ0.thr j).toNat = q :=
      ⟨hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    have h1 := hla.1 _ (hlv j j0 hj).1 _ hk
    have h2 := (hla.2.2 _ (hlv j j0 hj).1).1 _ hk
    dsimp only at h1 h2
    rw [he] at h1 h2
    exact hx.elim h1 fun hx => by rw [Option.isNone_iff_eq_none.mp hx] at h2; cases h2
  have pm : ∀ {q}, PoolMem pool wp T m0.dmem q → ¬ (σ0.own q ∨ (m0.dmem.get? q).isNone) := fun {q} hq hx => by
    have hp := hr.1.2.1 hT
    have h2 := hp.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact hx.elim (hp.own q hq) fun hx => by rw [Option.isNone_iff_eq_none.mp hx] at h2; cases h2
  have key : ∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      ¬ PoolMem pool wp T m0.dmem q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ0.thr j) threadBytes q := fun i hi q hq => by
    rcases hln i hi q hq with (ho | hn | ⟨k, hk, hl⟩) | hf'
    · exact ⟨fun hx => pm hx (.inl ho), fun j j0 hj hx => thr j j0 hj hx (.inl ho)⟩
    · exact ⟨fun hx => pm hx (.inr hn), fun j j0 hj hx => thr j j0 hj hx (.inr hn)⟩
    · exact h0.lines k hk q hl
    · exact hf q hf'
  refine ⟨?_, fun i hi q hq => ?_, h0.cells⟩
  · have := h0.start
    unfold StartApart StartMem at this ⊢
    rwa [ht.2]
  · obtain ⟨h1, h2⟩ := key i hi q hq
    exact ⟨fun hx => (hpm q hx).elim h1 fun ⟨j, j0, hj, hx⟩ => h2 j j0 hj hx, by rw [ht.2]; exact h2⟩

/-- **The pool between two dispatches survives** such a change. -/
theorem PoolWarm.kept (h : PoolWarm σ tb cell off M d) (hk : Kept d d') (hla : LiveApart σ d')
    (hth : ∀ p, OwnThread tb cell off p → M p) (hM : ∀ p, M p → d'.get? p = d.get? p)
    (hs : ∀ l ∈ readyStatics, ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q) :
    PoolWarm σ tb cell off M d' := by
  obtain ⟨T, pool, wp, sc, htb, hoff, hp, hpl, hin'⟩ := h
  have hin := fun p hp => (hin' p hp).1
  have hgp : gPowBlocks d' = gPowBlocks d := gPowBlocks_same fun i hi => hs (gPowTablesLabel, 56) (by decide +kernel) _ (ProverAsm.Runtime.inRange_add hi)
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hq =>
    hM q (hin q (.inl ⟨h2, .inr (.inl hq)⟩))
  refine ⟨T, pool, wp, sc, htb, hoff, ProverAsm.Runtime.PoolReady.of_agree hp ⟨rfl, rfl⟩ hla
    (fun p _ h => hk p h) (fun q hq _ => ?_) (fun _ hb => hb) (fun _ hb => hb) fun _ ho => .inl ho,
    fun h2 => (hpl h2).of_mem ⟨rfl, rfl⟩ fun p => (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp, fun p hx => by
      unfold Still
      rw [hgp]
      exact hin' p (hx.imp_left fun h => (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp h)⟩
  rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
  · exact hM q (hin q (.inl h))
  · refine hs (topologyLabel, 24) (by decide +kernel) q ?_
    show InRange (addrOf topologyLabel) 24 q
    exact Nat.lt_of_lt_of_le h (by decide)
  · refine hs (poolLabel, 16) (by decide +kernel) q ?_
    show InRange (addrOf poolLabel) 16 q
    exact Nat.lt_of_lt_of_le h (by decide)
  · exact hM q (hth q (.inr (.inl h)))
  · exact hs (globalPanicCountLabel, 8) (by decide +kernel) q h
  · exact hM q (hin q (.inr (.inl
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩)))

/-- **The ready state with the values of `TOPOLOGY` and of the pool given** (`ht`, `hp`), after a change of memory that keeps the other statics' bytes, the
dispatcher's thread-locals and `TABLES`' buffers. -/
theorem ReadyState.kept_but (h : ReadyState σ tb cell off M d) (hk : Kept d d')
    (ht : ProverAsm.Runtime.WordAt d' (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T d')
    (hp : PoolCold σ tb cell off M d' ∨ PoolWarm σ tb cell off M d') (hth : ∀ p, OwnThread tb cell off p → d'.get? p = d.get? p)
    (hg : ∀ p, InRegions (gPowBlocks d) p → d'.get? p = d.get? p)
    (hb : ∀ l ∈ readyStatics, l.1 ≠ topologyLabel → ∀ i < l.2, d'.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      d.get? (addrOf l.1 + BitVec.ofNat 64 i)) : ReadyState σ tb cell off M d' := by
  have hgp : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
    hb (gPowTablesLabel, 56) (by decide +kernel) (by decide +kernel)
  have hdev : ∀ i < 4, d'.get? (addrOf hrkDevice + BitVec.ofNat 64 i) = d.get? (addrOf hrkDevice + BitVec.ofNat 64 i) :=
    fun i hi => hb (hrkDevice, 8) (by decide +kernel) (by decide +kernel) i
      (show i < 8 by omega)
  exact {
    topology := ht
    pool := hp
    starts := ⟨fun l hl _ hi => hk _ (h.starts.mapped l hl _ hi), h.starts.noWrap, h.starts.off⟩
    tables := gPowTables_same h.tables hgp hg
    tablesMem := fun p hp => h.tablesMem p (by rwa [gPowBlocks_same hgp] at hp)
    panic := ProverAsm.Runtime.WordAt.of_agree h.panic
      (hb (globalPanicCountLabel, 8) (by decide +kernel) (by decide +kernel))
    env := h.env.of_agree fun i hi => hb (envLockLabel, 12)
      (by decide +kernel) (by decide +kernel) i (show i < 12 by omega)
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb', h2⟩, h3⟩ := h.random
      exact ⟨⟨a, ha, h1.of_agree (hb (hrkAvail, 1)
          (by decide +kernel) (by decide +kernel))⟩,
        ⟨b, hb', h2.of_agree (hb (hrkInsecure, 1)
          (by decide +kernel) (by decide +kernel))⟩,
        h3.imp (fun h => h.of_agree hdev) fun h => h.of_agree hdev⟩
    inTask := h.inTask.of_agree fun _ hi =>
      hth _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
    thread := h.thread }

/-- **The caller keeps the ready state**, if its own code between two calls changes no byte of `M` and of the statics,
unmaps nothing, and leaves the live blocks. -/
theorem ReadyState.kept (h : ReadyState σ tb cell off M d) (hk : Kept d d') (hla : LiveApart σ d')
    (hM : ∀ p, M p → d'.get? p = d.get? p)
    (hs : ∀ l ∈ readyStatics, ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q) :
    ReadyState σ tb cell off M d' := by
  have hb : ∀ l ∈ readyStatics, ∀ i < l.2, d'.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      d.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun l hl _ hi => hs l hl _ (ProverAsm.Runtime.inRange_add hi)
  have htop : ∀ i < 24, d'.get? (addrOf topologyLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    hb (topologyLabel, 24) (by decide +kernel)
  refine h.kept_but hk ?_ (h.pool.imp (fun hp => hp.kept hk h.thread hM fun l hl _ => hb l hl) fun hp => hp.kept hk hla h.thread hM hs)
    (fun p hp => hM p (h.thread p hp)) (fun p hp => hM p (h.tablesMem p hp)) fun l hl _ => hb l hl
  rcases h.topology with h | ⟨T, hT, h⟩
  · refine .inl (h.of_agree fun i hi => ?_)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact htop _ (by omega)
  · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi =>
      htop i (by unfold topoBytes at hi; omega)⟩

/-- **`TOPOLOGY`'s bytes are nobody else's**: in no live block, no other static of the ready state, and none of the dispatcher's thread-locals. -/
structure TopoApart (σ : RtState) (tb cell : BitVec 64) (off : Nat) : Prop where
  live : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ InRange (addrOf topologyLabel) 24 p
  stat : ∀ l ∈ readyStatics, l.1 ≠ topologyLabel → ∀ p, InRange (addrOf l.1) l.2 p → ¬ InRange (addrOf topologyLabel) 24 p
  thread : ∀ p, OwnThread tb cell off p → ¬ InRange (addrOf topologyLabel) 24 p

/-- **The ready state with `TOPOLOGY` detected**: from a state where it was not, in a memory that differs in `TOPOLOGY` only. -/
theorem ReadyState.detect {T : Nat} (h : ReadyState σ tb cell off M d) (ha : TopoApart σ tb cell off)
    (hc : ProverAsm.Runtime.WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (addrOf topologyLabel) 24)) (hT : T < 2 ^ 64) (ht : TopologyAt T d')
    (hg : ∀ b ∈ gPowBlocks d, b ∈ σ.live) : ReadyState σ tb cell off M d' := by
  have hb : ∀ l ∈ readyStatics, l.1 ≠ topologyLabel → ∀ i < l.2, d'.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      d.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun l hl hn _ hi => hs _ (ha.stat l hl hn _ (ProverAsm.Runtime.inRange_add hi))
  refine h.kept_but hk (.inr ⟨T, hT, ht⟩) (.inl ?_) (fun p hp => hs p (ha.thread p hp)) (fun p ⟨b, hb, hp⟩ => hs p (ha.live b (hg b hb) p hp)) hb
  have hp := h.pool.resolve_right fun ⟨_, _, _, _, _, _, hr, _⟩ => by
    obtain ⟨_, _, -, -, h0, -⟩ := hr.1.1
    exact absurd (hc.2.symm.trans h0.2) (by decide)
  -- the pool's own memory without `TOPOLOGY`
  obtain ⟨line, h1, h2⟩ := hp.scratch
  have hp' : PoolCold σ tb cell off (fun p => M p ∧ ¬ InRange (addrOf topologyLabel) 24 p) d :=
    { hp with scratch := ⟨line, h1, fun p hq => ⟨⟨(h2 p hq).1, ha.live _ ((h1 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h0 => by
        simp [InRange, lineBlock, h0] at hq)) p hq⟩, (h2 p hq).2⟩⟩ }
  have hq := hp'.kept hk (fun p hp => ⟨h.thread p hp, ha.thread p hp⟩) (fun p hp => hs p hp.2) hb
  obtain ⟨line', h3, h4⟩ := hq.scratch
  exact { hq with scratch := ⟨line', h3, fun p hp => ⟨(h4 p hp).1.1, (h4 p hp).2⟩⟩ }

/-! ## The two ways into the state -/

/-- **The pool after the last dispatch of a call** is a warm one, for any `M` that holds what its threads keep, if this is off what no dispatch writes. -/
theorem PoolWarm.of_dispatchRt {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    {freed : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}
    (h : DispatchRt rt σ0 σ pool wp cell T sc freed lines m0 m)
    (hP : 2 ≤ T → PoolPlaces σ T pool wp cell { sc with lines := lines } m.dmem)
    (hM : ∀ p, PoolMem pool wp T m.dmem p ∨ InRegions (({ sc with lines := lines } : Scratches).regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p → M p ∧ ¬ Still (sc.tbs 0) m.dmem p) :
    PoolWarm σ (sc.tbs 0) cell sc.off M m.dmem :=
  ⟨T, pool, wp, { sc with lines := lines }, rfl, rfl, h.2.2.1, hP, hM⟩

/-- **The process before its first call**, beside `FirstState`: the dispatcher's `SCRATCH` is as `.tdata` holds it, the
runtime's state names the calling thread's block, and it names no worker. `PoolInitSpec` asks the last two. -/
structure ProcessStart (σ : RtState) (tb : BitVec 64) (off : Nat) (d : DataMem) : Prop where
  scratch : ScratchAt d (scratchCell tb off) scratchEmpty
  main : σ.tls 0 = tb
  workers : ∀ i, 0 < i → σ.tls i = 0

/-- A byte of the dispatcher's thread-locals is in one of the image's cells. -/
theorem ownThread_cell (hS : HasStatics I) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel) {p : BitVec 64}
    (hp : OwnThread tb (tb + addrOf workerIdDtpoffLabel) off p) : ∃ c ∈ I.cells tb, InRange c.1 c.2 p := by
  rcases hp with hp | hp | hp | hp
  · unfold scratchCell at hp
    rw [ho] at hp
    exact ⟨_, List.mem_map.mpr ⟨_, hS.scratch, rfl⟩, hp⟩
  · exact ⟨_, List.mem_map.mpr ⟨_, hS.worker, rfl⟩, hp⟩
  · exact ⟨_, List.mem_map.mpr ⟨_, hS.inTask, rfl⟩, hp⟩
  · exact ⟨_, List.mem_map.mpr ⟨_, hS.hooks, rfl⟩, hp⟩

/-- Each byte of the dispatcher's thread-locals is data memory, off the runtime's memory and the live blocks. -/
theorem ownThread_off (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) {p : BitVec 64}
    (hp : OwnThread tb (tb + addrOf workerIdDtpoffLabel) off p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p := by
  obtain ⟨c, hc, hin⟩ := ownThread_cell hS h.loader.scratch hp
  obtain ⟨hmap, hof⟩ := h.held.cells c hc
  exact ⟨BarFix.mapped hmap hin, (hof _ hin).1, (hof _ hin).2.1⟩

/-- The dispatcher's thread-locals are the program's own memory. -/
theorem ownThread_safe (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) :
    MemSafe I σ (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) := by
  intro p hp
  obtain ⟨c, hc, hin⟩ := ownThread_cell hS h.loader.scratch hp
  refine ⟨(ownThread_off h hS hp).2.1, (h.held.cellsGot c hc).at_byte hin, ?_⟩
  rintro ⟨r, hr, hq⟩
  exact h.held.cellsOff r hr c hc p hq hin

omit [Kraken.Labels] in
/-- The empty scratch has no lines. -/
theorem no_line (p : BitVec 64) : ¬ InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 p := by
  have h0 : (lineBlock scratchEmpty).2 = 0 := rfl
  rw [h0]
  exact Nat.not_lt_zero _

/-- `WORKER_ID` is off `SCRATCH`. -/
theorem worker_off_scratch (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) {p : BitVec 64}
    (hc : InRange (scratchCell tb off) scratchCellBytes p) :
    ¬ InRange (tb + addrOf workerIdDtpoffLabel) 8 p := by
  have ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel := h.loader.scratch
  have hne : ((scratchDtpoffLabel, scratchCellBytes) : Label × Nat) ≠ (workerIdDtpoffLabel, 8) := by decide +kernel
  unfold scratchCell at hc
  rw [ho] at hc
  exact h.held.cellsApart _ hS.scratch _ hS.worker hne p hc

/-- **The dispatcher's scratch before the first call**: `TlsScratch` for the one thread. -/
theorem scratch_cold (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I)
    (hP : ProcessStart σ tb off m.dmem) : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ scratchEmpty) m.dmem := by
  intro i hi
  obtain rfl : i = 0 := by omega
  have hword : ∀ p, ThreadWord (fun _ ↦ tb) 0 p → InRange (tb + addrOf workerIdDtpoffLabel) 8 p := by
    rintro p (hp | ⟨h0, -⟩)
    · exact hp
    · exact absurd h0 (Nat.lt_irrefl 0)
  refine ⟨hP.scratch, ?_, ?_, ?_, hP.main, ?_, ?_⟩
  · intro h0
    exact absurd h0 (Nat.lt_irrefl 0)
  · intro j hj hne
    exact absurd (show 0 = j by omega) hne
  · intro p hp
    exact ⟨(ownThread_off h hS (.inl hp)).2.1, no_line p⟩
  · intro p hp
    have hq := ownThread_off h hS (.inr (.inl (hword p hp)))
    exact ⟨hq.1, hq.2.1, fun _ _ hc => worker_off_scratch h hS hc (hword p hp)⟩
  · intro p hp
    rcases hp with hp | hp
    · exact (ownThread_off h hS (.inl hp)).2.2
    · exact (ownThread_off h hS (.inr (.inl (hword p hp)))).2.2

/-- A listed `Once` word at the first call. It is stated for a variable label and offset, so that its uses at closed
labels need no unfolding. -/
theorem once_at (h : LoadedImage I σ tb off n unit R buf cap m) {l : Label} {o : Nat} (ho : (l, o) ∈ I.onces) :
    ProverAsm.Runtime.WordAt m.dmem (addrOf l + BitVec.ofNat 64 o) 4 3 := h.first.once (l, o) ho

/-- A listed static: data memory that does not wrap around and is none of the runtime's. -/
theorem static_at (h : LoadedImage I σ tb off n unit R buf cap m) {l : Label} {k : Nat} (hl : (l, k) ∈ I.statics) :
    Mapped m.dmem (addrOf l) k ∧ NoWrap (addrOf l) k ∧ ∀ i < k, ¬ σ.own (addrOf l + BitVec.ofNat 64 i) := by
  have hr : (addrOf l, k) ∈ I.fixed ++ I.writable :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(l, k), hl, rfl⟩)
  obtain ⟨hmap, hoff⟩ := h.held.held (addrOf l, k) hr
  exact ⟨hmap, h.link.noWrap (addrOf l, k) hr, fun _ hi => (hoff _ (ProverAsm.Runtime.inRange_add hi)).1⟩

/-- A listed alignment. -/
theorem align_at (h : LoadedImage I σ tb off n unit R buf cap m) {l : Label} {k : Nat} (hl : (l, k) ∈ I.aligns) :
    (addrOf l).toNat % k = 0 := h.link.align (l, k) hl

/-- The pool before the first call. -/
theorem pool_cold (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I)
    (hP : ProcessStart σ tb off m.dmem) : PoolCold σ tb (tb + addrOf workerIdDtpoffLabel) off
      (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) m.dmem where
  once := once_at h hS.pool
  std := h.first.std
  worker := h.first.worker
  threads := hP.workers
  scratch := ⟨scratchEmpty, scratch_cold h hS hP, fun p hp => absurd hp (no_line p)⟩

/-- `TABLES`' `Once` word before the first call. -/
theorem tables_word (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) :
    ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 3 := once_at h hS.tables

theorem gPowTables_new (hown : ∀ i < 56, ¬ σ.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hmap : Mapped d (addrOf gPowTablesLabel) 56) (hnw : NoWrap (addrOf gPowTablesLabel) 56)
    (hal : (addrOf gPowTablesLabel).toNat % 8 = 0)
    (h3 : ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 3) : GPowTablesAt σ d :=
  ⟨hown, hmap, hnw, hal, .inl h3⟩

/-- `TABLES` before the first call. -/
theorem tables_cold (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) : GPowTablesAt σ m.dmem := by
  have hs : (gPowTablesLabel, 56) ∈ I.statics := hS.statics (gPowTablesLabel, 56) (by decide +kernel)
  have hw := tables_word h hS
  have ha := align_at h hS.align
  obtain ⟨hmap, hnw, hown⟩ := static_at h hs
  exact gPowTables_new hown hmap hnw ha hw

/-- `TABLES` has no buffers before the first call. -/
theorem no_buffers (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) {p : BitVec 64} :
    ¬ InRegions (gPowBlocks m.dmem) p := by
  have hne : ¬ wordOf m.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 = 0 := by
    rw [(tables_word h hS).2]
    decide
  rw [gPowBlocks_none hne]
  rintro ⟨r, hr, -⟩
  exact absurd hr List.not_mem_nil

/-- The statics of the pool's threads, from the image. -/
theorem poolStatics_of (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) : PoolStatics σ m.dmem := by
  have hr : ∀ l ∈ startStatics, (addrOf l.1, l.2) ∈ I.fixed ++ I.writable := fun l hl =>
    List.mem_append_right _ (List.mem_map.mpr ⟨l, hS.starts l hl, rfl⟩)
  refine ⟨fun l hl => (h.held.held _ (hr l hl)).1, fun l hl => h.link.noWrap _ (hr l hl), fun p hp => ?_⟩
  obtain ⟨l, hl, hp⟩ := hp
  exact ⟨((h.held.held _ (hr l hl)).2 p hp).1, ((h.held.held _ (hr l hl)).2 p hp).2.1⟩

/-- **The cold case**: at the process's first call the statics are ready, and the memory that they hold is the
dispatcher's thread-locals. -/
theorem LoadedImage.ready (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I)
    (hP : ProcessStart σ tb off m.dmem) :
    ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off)
      m.dmem where
  topology := .inl (once_at h hS.topology)
  pool := .inl (pool_cold h hS hP)
  starts := poolStatics_of h hS
  tables := tables_cold h hS
  tablesMem _ hp := absurd hp (no_buffers h hS)
  panic := h.first.panic
  env := h.first.std.1
  random := h.first.random
  inTask := h.first.inTask
  thread _ hp := hp

end

/-! ## Two calls in a row -/

section
variable [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off S Sw n unit : Nat} {x : Input}
  {R M : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {mr m : MachineData} {retAddr : Int64}

/-- **What a return leaves**, in the memory of the state `mr` at the return, the runtime at `σ`: the runtime's own
state, the statics ready with their memory `M` safe, the static bytes and the loader's words in place, each object of
the image and of the dispatcher's thread-locals mapped and off the runtime's memory and the live blocks, and the hole
unmapped. `CallImage.after` gives `file` and `loader` from the frame of the return. -/
structure LeftReady (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (mr : MachineData) : Prop where
  run : RtAt rt σ mr.dmem
  ready : ReadyState σ tb cell off M mr.dmem
  safe : MemSafe I σ M
  file : FileAt I mr.dmem
  loader : LoaderAt I off mr
  image : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, Mapped mr.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped mr.dmem

/-- **The bytes that the runtime and the statics hold between two calls**: the caller leaves them alone, and no
object of the next call is there. -/
def Held (I : Image) (σ : RtState) (tb : BitVec 64) (M : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  σ.own p ∨ M p ∨ InRegions ((I.fixed ++ I.writable) ++ I.cells tb) p ∨ (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 p) ∨
    InHole p ∨ ∃ b ∈ σ.live, InRange b.1 b.2 p

/-- **Two calls in a row.** From what a return leaves (`LeftReady`) and the image's linked addresses and cells, a state
`m` that keeps the held bytes and the mapped bytes, with the next call's input, output, buffer, stack and return address
in place and none of these a held byte, meets the entries' premise `EntryPre`, the image's condition `CallImage` and
`ReadyState`.

`Witness/WarmProve.lean` has a state with two threads that meets the premise, but for `RuntimeContracts`. -/
theorem next_call (hc : RuntimeContracts rt S Sw tb cell off) (hl : LeftReady I rt σ tb cell off M mr)
    (hlink : LinkOk I) (hcw : ∀ r ∈ I.cells tb, NoWrap r.1 r.2) (hcg : ∀ r ∈ I.cells tb, GotApart r.1 r.2)
    (hco : ∀ r ∈ I.fixed ++ I.writable, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q)
    (hca : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
      ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q)
    (hstat : ∀ l ∈ readyStatics, l ∈ I.statics)
    (hk : Kept mr.dmem m.dmem) (hag : ∀ p, Held I σ tb M p → m.dmem.get? p = mr.dmem.get? p)
    (hobj : ∀ p, CallByte n unit R buf cap m p → ¬ Held I σ tb M p) (hS : S ≤ n)
    (hin : InputAt R m.dmem (reg m .rdi) x) (hout : OutputAt m.dmem (reg m .rsi) buf cap unit)
    (hst : StackOk m n) (halign : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hret : BytesAt m.dmem (rspOf m)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hR : ∀ p, R p → ¬ InRange (reg m .rsi) 32 p ∧ ¬ InRange buf (unit * cap) p ∧ ¬ scratchRet m n p)
    (hO : ∀ p, InRange (reg m .rsi) 32 p → ¬ InRange buf (unit * cap) p ∧ ¬ scratchRet m n p)
    (hB : ∀ p, InRange buf (unit * cap) p → ¬ scratchRet m n p) :
    EntryPre S Sw n unit x R σ.own buf cap m retAddr ∧ CallImage I σ tb off n unit R buf cap m ∧
      ReadyState σ tb cell off M m.dmem := by
  have hown : ∀ p, CallByte n unit R buf cap m p → ¬ σ.own p := fun p hp ho => hobj p hp (.inl ho)
  have hstk : ∀ p, scratchRet m S p → CallByte n unit R buf cap m p := fun p hp => by
    refine .inr (.inr (.inr ?_))
    have h1 := hst.1
    have hr := (rspOf m).isLt
    have hq := p.isLt
    unfold scratchRet InRange at hp ⊢
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
    omega
  have himg : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, ∀ q, InRange r.1 r.2 q →
      m.dmem.get? q = mr.dmem.get? q := fun r hr q hq => hag q (.inr (.inr (.inl ⟨r, hr, hq⟩)))
  have hla : LiveApart σ m.dmem :=
    ⟨hl.run.2.1.1, hl.run.2.1.2.1, fun b hb => ⟨fun i hi => hk _ ((hl.run.2.1.2.2 b hb).1 i hi),
      (hl.run.2.1.2.2 b hb).2⟩⟩
  have hgot : GotSlots σ m.dmem := ProverAsm.Runtime.LibcWitness.GotSlots.frame hl.run.2.2 fun l hl' _ hi =>
    hag _ (.inr (.inr (.inr (.inl ⟨l, hl', ProverAsm.Runtime.inRange_add hi⟩))))
  have hoff : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, Mapped m.dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q := fun r hr =>
    ⟨fun i hi => hk _ ((hl.image r hr).1 i hi), fun q hq => ⟨((hl.image r hr).2 q hq).1, ((hl.image r hr).2 q hq).2,
      fun hx => hobj q hx (.inr (.inr (.inl ⟨r, hr, hq⟩)))⟩⟩
  refine ⟨?_, ⟨hlink, hl.file.of_same fun r hr => himg r (List.mem_append_left _ (List.mem_append_left _ hr)),
      hl.loader.of_same fun r hr => himg r (List.mem_append_left _ (List.mem_append_left _ hr)),
      ⟨fun r hr => hoff r (List.mem_append_left _ hr), fun r hr => hoff r (List.mem_append_right _ hr), hcw, hcg, hco,
        hca⟩⟩,
    hl.ready.kept hk hla (fun p hp => hag p (.inr (.inl hp))) fun l hl' => himg _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨l, hstat l hl', rfl⟩)))⟩
  unfold EntryPre
  exact ⟨hin, hout, hst, halign, hdf, hret, ⟨rt, σ, tb, cell, off, hc, ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hS,
      rt.inv_frame σ _ _ hl.run.1 fun p hp => hag p (.inl hp), hla, fun p hp => hown p (hstk p hp), hgot,
      fun l hl' _ hi hp => hobj _ (hstk _ hp)
        (.inr (.inr (.inr (.inl ⟨l, hl', ProverAsm.Runtime.inRange_add hi⟩))))⟩, rfl⟩,
    fun p hp => ⟨(hR p hp).1, (hR p hp).2.1, (hR p hp).2.2, hown p (.inl hp)⟩,
    fun p hp => ⟨(hO p hp).1, (hO p hp).2, hown p (.inr (.inl hp))⟩,
    fun p hp => ⟨hB p hp, hown p (.inr (.inr (.inl hp)))⟩,
    fun p hp => by rw [hag p (.inr (.inr (.inr (.inr (.inl hp)))))]; exact hl.hole p hp⟩

/-- **An object that the caller held at the first call is legal at the next one**: a byte that was mapped at the first
entry `m0`, and that neither the runtime, the statics, the image nor the live blocks held there, is not held at the
return, when they grew only from the runtime's memory and from unmapped bytes. -/
theorem not_held {σ0 : RtState} {M0 : BitVec 64 → Prop} {m0 : MachineData}
    (ho : ∀ p, σ.own p → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    (hM : ∀ p, M p → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    (hlv : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p →
      (∃ b ∈ σ0.live, InRange b.1 b.2 p) ∨ σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    {p : BitVec 64} (hp : (m0.dmem.get? p).isSome) (h0 : ¬ Held I σ0 tb M0 p) : ¬ Held I σ tb M p := by
  have key : ¬ (σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone) := by
    rintro (h | h | h)
    · exact h0 (.inl h)
    · exact h0 (.inr (.inl h))
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hp
      cases hp
  rintro (h | h | h | h | h | ⟨b, hb, h⟩)
  · exact key (ho p h)
  · exact key (hM p h)
  · exact h0 (.inr (.inr (.inl h)))
  · exact h0 (.inr (.inr (.inr (.inl h))))
  · exact h0 (.inr (.inr (.inr (.inr (.inl h)))))
  · rcases hlv b hb p h with h | h
    · exact h0 (.inr (.inr (.inr (.inr (.inr h)))))
    · exact key h

end

end

#guard_axioms lateMem_iff
#guard_axioms PoolWarm.late
#guard_axioms ReadyState.kept
#guard_axioms PoolWarm.of_dispatchRt
#guard_axioms PoolPlaces.of_dispatchRt
#guard_axioms ReadyState.detect
#guard_axioms LoadedImage.ready
#guard_axioms ownThread_safe
#guard_axioms proveImage_statics
#guard_axioms next_call
#guard_axioms not_held

end ProverAsm.Contract.Prove.EntryImage
