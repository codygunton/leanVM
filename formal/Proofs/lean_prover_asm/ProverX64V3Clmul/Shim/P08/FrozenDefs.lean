import ProverAsm.Contract.Prove.PoolPlacesFrozen
import ProverAsm.Contract.Prove.LinkPairwise
import ProverAsm.Contract.Prove.TableShared
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.RunRepr
import ProverAsm.Heavy

/-!
# The definitions below the fixed text of the publication, as that text has them (x86-64)

The fixed text of the publication (`FrozenPublication.lean`) was written on the tree `eb503720c4`. Four definitions that it reads have another text on this tree:

| definition | there | here |
| --- | --- | --- |
| `TraceBody`, `TraceAt` | the buffer of `bytecode_count` is at a multiple of 8 (`VecAt`) | at a multiple of 4 (`Vec32At`) |
| `LinkOk` | all objects of a group are pairwise apart | two tables of equal bytes can be at one address (`GroupApart`) |
| `PoolPlaces` | three clauses | also `words`: the workers' thread-locals are off the statics that a setup writes |

`LinkOkPairwise`, `ImageLinkPairwise`, `PoolPlacesFrozen`, `PoolWarmFrozen` and `ReadyStateFrozen` are the older forms of the last two and of what stands on them. This file has the other definitions that reach one of the four, with their
older meaning and their own names, in the namespace `Frozen.P08`:

- `TraceAt`, `ExecAt`, `BuildArgs.At`, `TraceBody`, `RunAt`, `runRepr`: the run and the build's arguments in memory;
- `ImageHere`: the image at a call;
- `ReadySharedAt`, `readyShared`, `PoolNames`, `ExecWrites`, `ExecFrees`, `readyVocab`: the shared memory.

Each docstring names the file of the source. The definitions are word for word. The proofs inside `readyShared`, `readyVocab` and `runRepr` are proofs, so they can differ.

**The two forms**: `CountsAligned` is the whole difference for the counts (`execAt_iff`, `at_of`), `ImageHere.today` and `ImageHere.frozen` relate the image, `readyVocab_today` the shared memory (`SetupWordsOff`).
-/

namespace Frozen.P08

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Contract.Layout (RowsAt XrowAt SrowAt DrowAt JrowAt KrowAt U32At CellsAt ProgAt BlocksAt BuildLoc CellAt)
open ProverAsm.Contract.Prove (RunTrace RunPtrs RowsBody runBlocks LanesAt ExecRepr)
open ProverAsm.Contract.Bus.Callees (LayoutAt)
open ProverAsm.Model.Orch (Execution)
open ProverAsm.Model.End (EntryTypes HeapBlock)

/-! ## The run and the build's arguments -/

/-- `cpu::trace::Trace` at `a`, 224 bytes: the six tables' rows at `0`, `32`, …, `160`, `bytecode_count` (a `Vec<u32>`) at `192`, `counts` at `216`. Source: `eb503720c4`, `ProverAsm/Contract/Layout/Build.lean`. -/
def TraceAt (d : DataMem) (a : BitVec 64) (tr : ProverAsm.Model.Witness.Tables.Trace) (bytecodeCount : Array Nat)
    (counts : Nat) : Prop :=
  RowsAt 24 XrowAt d a tr.xor ∧ RowsAt 24 XrowAt d (off a 32) tr.mul ∧ RowsAt 16 SrowAt d (off a 64) tr.set ∧
    RowsAt 24 DrowAt d (off a 96) tr.deref ∧ RowsAt 24 JrowAt d (off a 128) tr.jump ∧
    RowsAt 176 KrowAt d (off a 160) tr.keccak ∧
    (∃ p, VecAt d (off a 192) p bytecodeCount.size ∧
      ∀ i (h : i < bytecodeCount.size), U32At d (off p (4 * i)) bytecodeCount[i]) ∧
    UsizeAt d (off a 216) counts

/-- The execution at `e` holds the arguments. Source: `eb503720c4`, `ProverAsm/Contract/Layout/Build.lean`. -/
def ExecAt (d : DataMem) (e : BitVec 64) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop :=
  CellsAt d e a.mem a.pages a.pagesBuf ∧ UsizeAt d e a.pagesCap ∧
    UsizeAt d (off e 32) a.urCap ∧ UsizeAt d (off e 40) a.urBuf.toNat ∧ UsizeAt d (off e 48) 0 ∧
    TraceAt d (off e 56) a.trace a.bytecodeCount a.counts ∧ UsizeAt d (off e 280) a.cycles ∧
    UsizeAt d (off e 288) a.memUsed

/-- The arguments hold in `d`: the execution, the program, the steps, the layout. Source: `eb503720c4`, `ProverAsm/Contract/Layout/Build.lean`. -/
def BuildArgs.At (a : ProverAsm.Contract.Layout.BuildArgs) (loc : BuildLoc) (m : MachineData) (d : DataMem) : Prop :=
  ExecAt d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧ BlocksAt d (loc.blocks m) a.blocksBuf a.blocks ∧
    UsizeAt d (loc.blocks m) a.blocksCap ∧ LayoutAt d (loc.layout m) a.layout

/-- `TraceAt` but that its tables' structs do not wrap around. Source: `eb503720c4`, `ProverAsm/Contract/Prove/RunRepr.lean`. -/
def TraceBody (d : DataMem) (a : BitVec 64) (t : RunTrace) : Prop :=
  RowsBody 24 XrowAt d (off a 0) t.rows.xor ∧ RowsBody 24 XrowAt d (off a 32) t.rows.mul ∧
    RowsBody 16 SrowAt d (off a 64) t.rows.set ∧ RowsBody 24 DrowAt d (off a 96) t.rows.deref ∧
    RowsBody 24 JrowAt d (off a 128) t.rows.jump ∧ RowsBody 176 KrowAt d (off a 160) t.rows.keccak ∧
    (∃ p, VecAt d (off a 192) p t.bytecodeCount.size ∧
      ∀ i (h : i < t.bytecodeCount.size), U32At d (off p (4 * i)) t.bytecodeCount[i]) ∧
    UsizeAt d (off a 216) t.counts

variable {Block : Type}

/-- **The `cpu::Execution` at `a`**, 296 bytes, holds `e`, its heap at `g`. Source: `eb503720c4`, `ProverAsm/Contract/Prove/RunRepr.lean`. -/
structure RunAt (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes RunTrace Block)) (g : RunPtrs) : Prop where
  pagesCap : UsizeAt d a g.pagesCap
  pagesBuf : UsizeAt d (off a 8) g.pagesBuf.toNat
  np : UsizeAt d (off a 16) e.mem.pages
  npLe : e.mem.pages ≤ g.pagesCap
  cap63 : g.pagesCap < 2 ^ 63
  bufOk : g.pagesBuf ≠ 0 ∧ g.pagesBuf.toNat % 8 = 0 ∧ NoWrap g.pagesBuf (8 * e.mem.pages)
  memLen : UsizeAt d (off a 24) e.mem.len
  page : ∀ p < e.mem.pages, UsizeAt d (off g.pagesBuf (8 * p)) (g.pages p).toNat ∧ g.pages p ≠ 0 ∧
    NoWrap (g.pages p) (32 * 2 ^ 16) ∧ ∀ i < 2 ^ 16, CellAt d (off (g.pages p) (32 * i))
      ⟨(e.mem.cells (2 ^ 16 * p + i)).word, (e.mem.cells (2 ^ 16 * p + i)).count⟩
  urCap : UsizeAt d (off a 32) g.urCap
  urBuf : UsizeAt d (off a 40) g.urBuf.toNat
  urLen : UsizeAt d (off a 48) e.unconstrainedReads.length
  urLe : e.unconstrainedReads.length ≤ g.urCap
  reads : ∀ i (h : i < e.unconstrainedReads.length), U32At d (off g.urBuf (4 * i)) e.unconstrainedReads[i]
  trace : TraceBody d (off a 56) e.trace
  cycles : UsizeAt d (off a 280) e.cycles
  memUsed : UsizeAt d (off a 288) e.memUsed


/-- **The buffer of the `bytecode_count` in the trace at `a` is at a multiple of 8.** `TraceBody` and `TraceAt` of this tree ask for a multiple of 4. -/
def CountsAligned (d : DataMem) (a : BitVec 64) : Prop := ProverAsm.Runtime.wordOf d (off a 200) 8 % 8 = 0

section
variable {d d' : DataMem} {a a' ea ptr : BitVec 64} {n : Nat}

private theorem addr_200 : off (off a 192) 8 = off a 200 := ProverAsm.Runtime.add_ofNat_add _ _ _

theorem vecAt_iff : VecAt d (off a 192) ptr n ↔ ProverAsm.Contract.Layout.Vec32At d (off a 192) ptr n ∧ ptr.toNat % 8 = 0 :=
  ⟨fun ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨⟨cap, h1, h2, h3, h4, h5, h6, by omega⟩, h7⟩, fun ⟨⟨cap, h1, h2, h3, h4, h5, h6, _⟩, h7⟩ ↦ ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩⟩

theorem ptr_word (h : ProverAsm.Contract.Layout.Vec32At d (off a 192) ptr n) : ProverAsm.Runtime.wordOf d (off a 200) 8 = ptr.toNat := by
  obtain ⟨_, _, h, _⟩ := h
  rw [← addr_200]
  exact (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2

theorem traceBody_iff {t : RunTrace} : TraceBody d a t ↔ ProverAsm.Contract.Prove.TraceBody d a t ∧ CountsAligned d a := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, ⟨p, hp, h7⟩, h8⟩
    obtain ⟨hp, h9⟩ := vecAt_iff.1 hp
    exact ⟨⟨h1, h2, h3, h4, h5, h6, ⟨p, hp, h7⟩, h8⟩, (congrArg (· % 8) (ptr_word hp)).trans h9⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, ⟨p, hp, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, ⟨p, vecAt_iff.2 ⟨hp, (congrArg (· % 8) (ptr_word hp)).symm.trans h9⟩, h7⟩, h8⟩

theorem traceAt_of {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {c : Nat} (h : ProverAsm.Contract.Layout.TraceAt d a tr bc c) (ha : CountsAligned d a) : TraceAt d a tr bc c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨p, hp, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨p, vecAt_iff.2 ⟨hp, (congrArg (· % 8) (ptr_word hp)).symm.trans ha⟩, h7⟩, h8⟩

theorem runAt_iff {e : Execution (EntryTypes RunTrace Block)} {g : RunPtrs} : RunAt d a e g ↔ ProverAsm.Contract.Prove.RunAt d a e g ∧ CountsAligned d (off a 56) := by
  constructor
  · intro h
    have ht := traceBody_iff.1 h.trace
    exact ⟨⟨h.pagesCap, h.pagesBuf, h.np, h.npLe, h.cap63, h.bufOk, h.memLen, h.page, h.urCap, h.urBuf, h.urLen, h.urLe, h.reads, ht.1, h.cycles, h.memUsed⟩, ht.2⟩
  · rintro ⟨h, ha⟩
    exact ⟨h.pagesCap, h.pagesBuf, h.np, h.npLe, h.cap63, h.bufOk, h.memLen, h.page, h.urCap, h.urBuf, h.urLen, h.urLe, h.reads, traceBody_iff.2 ⟨h.trace, ha⟩, h.cycles, h.memUsed⟩

/-- The 8 bytes of the pointer at another place. -/
theorem CountsAligned.move (h : CountsAligned d (off a 56)) (he : ∀ i < 296, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : CountsAligned d' (off a' 56) := by
  unfold CountsAligned at h ⊢
  rwa [show ProverAsm.Runtime.wordOf d' (off (off a' 56) 200) 8 = ProverAsm.Runtime.wordOf d (off (off a 56) 200) 8 from ProverAsm.Contract.Prove.Moved.word fun i hi ↦ by
    simp only [off, ProverAsm.Runtime.add_ofNat_add]
    exact he _ (by omega)]

end

/-- **`ExecRepr`'s instance: the pinned build's `Execution` and lanes** (`RunAt`, `LanesAt`). The run's blocks are `runBlocks`, at distinct addresses. Source: `eb503720c4`, `ProverAsm/Contract/Prove/RunRepr.lean`. -/
def runRepr (Block : Type) : ExecRepr RunTrace Block where
  execAt d a e bl := ∃ g, RunAt d a e g ∧ bl = runBlocks d a e g ∧ bl.Pairwise fun b b' ↦ b.1 ≠ b'.1
  execAt_move := by
    rintro d d' a a' e bl ⟨g, h, h1, h2⟩ he hb
    obtain ⟨h, ha⟩ := runAt_iff.1 h
    obtain ⟨g', h', h3⟩ := (ProverAsm.Contract.Prove.runRepr Block).execAt_move ⟨g, h, h1, h2⟩ he hb
    exact ⟨g', runAt_iff.2 ⟨h', ha.move he⟩, h3⟩
  lanesAt := LanesAt
  lanesAt_frame := (ProverAsm.Contract.Prove.runRepr Block).lanesAt_frame
  lanesAt_ptr := (ProverAsm.Contract.Prove.runRepr Block).lanesAt_ptr

/-- **A run in memory, in the two forms.** -/
theorem execAt_iff {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {bl : List HeapBlock} :
    (runRepr Block).execAt d a e bl ↔ (ProverAsm.Contract.Prove.runRepr Block).execAt d a e bl ∧ CountsAligned d (off a 56) :=
  ⟨fun ⟨g, h, h1⟩ ↦ ⟨⟨g, (runAt_iff.1 h).1, h1⟩, (runAt_iff.1 h).2⟩, fun ⟨⟨g, h, h1⟩, ha⟩ ↦ ⟨g, runAt_iff.2 ⟨h, ha⟩, h1⟩⟩

/-- **The build's arguments, from this tree's form.** -/
theorem at_of {a : ProverAsm.Contract.Layout.BuildArgs} {loc : BuildLoc} {m : MachineData} {d : DataMem} (h : a.At loc m d) (ha : CountsAligned d (off (loc.exec m) 56)) : BuildArgs.At a loc m d :=
  let ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  ⟨⟨h1, h2, h3, h4, h5, traceAt_of h6 ha, h7⟩, h8⟩

end Frozen.P08

namespace Frozen.P08

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (DlogTableAt GPowHdr TableMem tableLabel tableBytes onceOff)

/-! ## The image -/

/-- **The image in the memory of `m`**, the runtime at `σ`, the dispatcher's thread-local storage at `tb`, during a call entered at `m` with `S` bytes of stack. Source: `eb503720c4`, `ProverAsm/Contract/Prove/ImageHere.lean`. -/
structure ImageHere [Kraken.Labels] (I : Image) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (m : MachineData) : Prop where
  sub : setupImage.Sub I
  link : ImageLinkPairwise I tb
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  image : ∀ r ∈ imageRegions I tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m.dmem
  stk : ∀ q, scratchRet m S q → ¬ InRegions (imageRegions I tb) q

section
variable [Kraken.Labels] {I : Image} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {m : MachineData}

theorem ImageHere.today (h : ImageHere I S σ tb off m) : ProverAsm.Contract.Prove.EntryImage.ImageHere I S σ tb off m :=
  ⟨h.sub, h.link.imageLink, h.file, h.loader, h.image, h.hole, h.stk⟩

/-- The addresses are the program's: the fixed form of them at one call is the fixed form at each. -/
theorem ImageHere.frozen (hl : ImageLinkPairwise I tb) (h : ProverAsm.Contract.Prove.EntryImage.ImageHere I S σ tb off m) : ImageHere I S σ tb off m :=
  ⟨h.sub, hl, h.file, h.loader, h.image, h.hole, h.stk⟩

end

/-! ## The shared memory -/

section
variable [Kraken.Labels]

/-- **The ready state with the memory `H` that it holds**, since the start `ms` with the runtime at `σs`. Source: `eb503720c4`, `ProverAsm/Contract/Prove/ReadyShared.lean`. -/
def ReadySharedAt (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (σ : RtState) (d : DataMem)
    (H : BitVec 64 → Prop) : Prop :=
  (∃ M, ReadyStateFrozen σ tb cell off M d ∧ ∀ p, H p ↔ M p ∨ StatByte tb p) ∧
    (∀ p, H p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1) ∧ cell = tb + addrOf workerIdDtpoffLabel ∧
    ThreadsStep σs σ ms { ms with dmem := d }

/-- **The pool's names `(T, pool, wp, sc)` in `d`**: the pool ready, all that a dispatch writes in `H` and off `Still`. `PoolWarm` is
that there are such names. Source: `eb503720c4`, `ProverAsm/Contract/Prove/ReadyShared.lean`. -/
def PoolNames (σ : RtState) (tb cell : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (d : DataMem) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) : Prop :=
  sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧ (2 ≤ T → PoolPlacesFrozen σ T pool wp cell sc d) ∧
    ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p → H p ∧ ¬ Still tb d p

/-- **What `execute_with` changes of the shared memory** `H`; each part with its condition (the module's table). Source: `eb503720c4`, `ProverAsm/Contract/Prove/ReadyShared.lean`. -/
def ExecWrites (tb cell : BitVec 64) (off : Nat) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) (p : BitVec 64) :
    Prop :=
  ((¬ ∃ T, TopologyAt T d) ∧ (InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics tb) p)) ∨
  (PoolToStart d ∧ (InRange (addrOf poolLabel) 16 p ∨ InStatics (spawnStatics tb) p ∨ StartStatic p ∨
    ∃ line, OwnScratch σ tb off H d line ∧ InScratch (scratchCell tb off) line p)) ∨
  ∃ T pool wp sc, 2 ≤ T ∧ PoolNames σ tb cell off H d T pool wp sc ∧
    (PoolMem pool wp T d p ∨ LateMem σ T sc.tbs p ∨ InRegions (sc.regions T) p)

/-- **The blocks of the shared memory that `execute_with` may free**: the scratches' lines, by `drain`'s contract. Source: `eb503720c4`, `ProverAsm/Contract/Prove/ReadyShared.lean`. -/
def ExecFrees (tb cell : BitVec 64) (off : Nat) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) (b : HeapBlock) :
    Prop :=
  (PoolToStart d ∧ ∃ line, OwnScratch σ tb off H d line ∧ b = lineBlock line) ∨
  ∃ T pool wp sc, 2 ≤ T ∧ PoolNames σ tb cell off H d T pool wp sc ∧ b ∈ sc.blocks T

end

section
variable [Kraken.Labels] {σ σ' σs : RtState} {tb cell : BitVec 64} {off : Nat} {M H : BitVec 64 → Prop} {d d' : DataMem} {ms : MachineData}

theorem poolPlaces_of_mem {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (h : PoolPlacesFrozen σ T pool wp cell sc d) (ht : SameThreads σ σ')
    (hp : ∀ q, PoolMem pool wp T d' q → PoolMem pool wp T d q) : PoolPlacesFrozen σ' T pool wp cell sc d' where
  start := by
    have := h.start
    unfold StartApart StartMem at this ⊢
    rwa [ht.2]
  lines i hi q hq := by
    obtain ⟨h1, h2⟩ := h.lines i hi q hq
    exact ⟨fun hx ↦ h1 (hp q hx), by rw [ht.2]; exact h2⟩
  cells := h.cells

/-- **The pool between two dispatches stays**, with its names. -/
theorem poolNames_step {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (h : PoolNames σ tb cell off M d T pool wp sc)
    (hq : Quiet σ σ' d d' H) (hM : ∀ p, M p → H p) (hS : ∀ p, StatByte tb p → H p)
    (hth : ∀ p, OwnThread tb cell off p → H p) : PoolNames σ' tb cell off M d' T pool wp sc := by
  obtain ⟨htb, hoff, hp, hpl, hin'⟩ := h
  have hin := fun p hp ↦ (hin' p hp).1
  have hs : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q :=
    fun hl q hx ↦ hq.same q (hS q (stat_ready hl hx))
  have hMs : ∀ q, M q → d'.get? q = d.get? q := fun q hx ↦ hq.same q (hM q hx)
  have hreg : ∀ i < T, ∀ q, InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q → M q := fun i hi q hx ↦
    hin q (.inr (.inl (hx.elim (fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩)
      fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩)))
  have hbyte : ∀ i < T, ∀ q, TlsByte sc i q → M q := fun i hi q hx ↦
    hx.elim (fun hx ↦ hreg i hi q (.inl hx)) fun hx ↦ hin q (.inr (.inr (.inl ⟨i, hi, hx⟩)))
  have hin2 := hin'
  unfold Still at hin2
  rw [← hq.gPow hS] at hin2
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hx ↦
    hMs q (hin q (.inl ⟨h2, .inr (.inl hx)⟩))
  refine ⟨htb, hoff, PoolReady.of_agree_lines hp hq.threads hq.live (fun i hi q hx ↦ ?_)
    (fun q hx _ ↦ ?_) (fun i hi h0 hb ↦ ?_) (fun b hb hx ↦ ?_) (fun q hx ho ↦ ?_) (fun b hb ↦ ?_)
    (fun q ⟨i, _, hi, hx⟩ ↦ hMs q (hin q (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))),
    fun h2 ↦ poolPlaces_of_mem (hpl h2) hq.threads fun p ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp, fun p hx ↦ hin2 p ?_⟩
  · rw [hMs q (hbyte i hi q (.inr hx))]
    exact ((hp.1.2.2.2.1 i hi).2.2.2.2.2.1 q hx).1
  · rcases hx with (h | h | h | h | h) | ⟨i, hi, h⟩
    · exact hMs q (hin q (.inl h))
    · exact hs (l := (topologyLabel, 24)) (by decide +kernel) q (Nat.lt_of_lt_of_le h (by decide))
    · exact hs (l := (poolLabel, 16)) (by decide +kernel) q (Nat.lt_of_lt_of_le h (by decide))
    · exact hq.same q (hth q (.inr (.inl h)))
    · exact hs (l := (globalPanicCountLabel, 8)) (by decide +kernel) q h
    · exact hMs q (hbyte i hi q (.inl h))
  · have hx : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 := by
      unfold InRange lineBlock lineBytes
      simp only [BitVec.sub_self, BitVec.toNat_ofNat]
      omega
    exact hq.keep _ hb ⟨_, hM _ (hreg i hi _ (.inr hx)), hx⟩
  · rcases hx with ⟨q, hqb, hqp⟩ | ⟨i, h0, hi, rfl⟩
    · exact hq.keep b hb ⟨q, hM q (hin q (.inl hqp)), hqb⟩
    · have hx : InRange (σ.thr i) threadBytes (σ.thr i) := inRange_self (by decide)
      exact hq.keep _ hb ⟨_, hM _ (hin _ (.inr (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hx⟩⟩)))), hx⟩
  · refine absurd ho (hq.own q (hM q ?_))
    rcases hx with hx | ⟨i, hi, hx⟩
    · exact hin q (.inl hx)
    · exact hbyte i hi q hx
  · exact (hq.new b hb).imp_right fun hn i hi q hx hqb ↦ hn ⟨q, hM q (hbyte i hi q hx), hqb⟩
  · rcases hx with hx | hx | hx | ⟨h2, hx⟩
    · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp hx)
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · refine .inr (.inr (.inr ⟨h2, ?_⟩))
      unfold LateOwn at hx ⊢
      rwa [hq.threads.2] at hx

theorem poolWarm_step (h : PoolWarmFrozen σ tb cell off M d) (hq : Quiet σ σ' d d' H) (hM : ∀ p, M p → H p)
    (hS : ∀ p, StatByte tb p → H p) (hth : ∀ p, OwnThread tb cell off p → M p) : PoolWarmFrozen σ' tb cell off M d' := by
  obtain ⟨T, pool, wp, sc, h⟩ := h
  exact ⟨T, pool, wp, sc, poolNames_step h hq hM hS fun p hp ↦ hM p (hth p hp)⟩

/-- **The ready state stays across a call that leaves its memory alone.** -/
theorem readyState_step (h : ReadyStateFrozen σ tb cell off M d) (hq : Quiet σ σ' d d' H)
    (hH : ∀ p, H p ↔ M p ∨ StatByte tb p) (hcw : cell = tb + addrOf workerIdDtpoffLabel) :
    ReadyStateFrozen σ' tb cell off M d' := by
  have hM : ∀ p, M p → H p := fun p hp ↦ (hH p).mpr (.inl hp)
  have hS : ∀ p, StatByte tb p → H p := fun p hp ↦ (hH p).mpr (.inr hp)
  have hs : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ p, InRange (addrOf l.1) l.2 p → H p :=
    fun hl p hp ↦ hS p (stat_ready hl hp)
  have htop := hs (l := (topologyLabel, 24)) (by decide +kernel)
  have hgp := hs (l := (gPowTablesLabel, 56)) (by decide +kernel)
  have hdev : ∀ p, InRange (addrOf hrkDevice) 4 p → H p := fun p hp ↦
    hs (l := (hrkDevice, 8)) (by decide +kernel) p (Nat.lt_of_lt_of_le hp (by decide))
  exact {
    topology := by
      rcases h.topology with h | ⟨T, hT, h⟩
      · exact .inl (hq.wordAt (N := 24) h (by decide) htop)
      · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦
          hq.same _ (htop _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))))⟩
    pool := h.pool.imp (fun hp ↦ hp.step hq hM hS h.thread hcw) fun hp ↦ poolWarm_step hp hq hM hS h.thread
    starts := by
      have hst : ∀ p, StartStatic p → H p := fun p hp ↦ hS p (.inr (.inl hp))
      refine ⟨fun l hl i hi ↦ ?_, h.starts.noWrap, fun p hp ↦ ⟨hq.own p (hst p hp), fun b hb hin ↦ ?_⟩⟩
      · rw [hq.same _ (hst _ ⟨l, hl, inRange_add hi⟩)]
        exact h.starts.mapped l hl i hi
      · exact (hq.new b hb).elim (fun hb ↦ (h.starts.off p hp).2 b hb hin) fun hn ↦ hn ⟨p, hst p hp, hin⟩
    tables := gPowTables_step h.tables hq hgp fun p hp ↦ hM p (h.tablesMem p hp)
    tablesMem := fun p hp ↦ h.tablesMem p (by
      rwa [gPowBlocks_same fun i hi ↦ hq.same _ (hgp _ (inRange_add hi))] at hp)
    panic := hq.word h.panic (hs (l := (globalPanicCountLabel, 8)) (by decide +kernel))
    env := hq.word h.env fun p hp ↦ hs (l := (envLockLabel, 12)) (by decide +kernel) p
      (Nat.lt_of_lt_of_le hp (by decide))
    random := by
      obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := h.random
      exact ⟨⟨a, ha, hq.word h1 (hs (l := (hrkAvail, 1)) (by decide +kernel))⟩,
        ⟨b, hb, hq.word h2 (hs (l := (hrkInsecure, 1)) (by decide +kernel))⟩,
        h3.imp (fun h ↦ hq.word h hdev) fun h ↦ hq.word h hdev⟩
    inTask := hq.word h.inTask fun p hp ↦ hM p (h.thread p (.inr (.inr (.inl hp))))
    thread := h.thread }

/-- **The ready state as a state of the shared memory.** Source: `eb503720c4`, `ProverAsm/Contract/Prove/ReadyShared.lean`. -/
def readyShared (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) : Shared where
  At := ReadySharedAt tb cell off σs ms
  off h p hp := h.2.1 p hp
  step := by
    rintro σ σ' d d' H ⟨⟨M, hr, hH⟩, hoff, hcw, ht⟩ hthr hla hsame hown hkeep hnew
    have hq : Quiet σ σ' d d' H := ⟨hthr, hla, hsame, hown, hkeep, hnew⟩
    refine ⟨⟨M, readyState_step hr hq hH hcw, hH⟩, fun p hp ↦ ⟨by rw [hsame p hp]; exact (hoff p hp).1, hown p hp,
      (hoff p hp).2.2⟩, hcw, ht.trans ⟨congrFun hthr.1 0, fun hu ↦ ⟨hthr, fun hu' ↦ hu ?_⟩⟩⟩
    refine WordAt.of_agree hu' fun i hi ↦ ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hsame _ ((hH _).mpr (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel)
      (inRange_add (by show 8 + i < 16; omega)))))).symm

/-- What the executor changes of the ready state's memory is held. -/
theorem execWrites_held (hS : ∀ p, StatByte tb p → H p) {p : BitVec 64} (hw : ExecWrites tb cell off σ d H p) :
    HeldMem σ H p := by
  rcases hw with ⟨-, hp | hp⟩ | ⟨-, hp | hp | hp | ⟨line, hl, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩
  · exact .inl (hS p (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hp))
  · exact .inl (hS p (.inr (.inr (.inl hp))))
  · exact .inl (hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp))
  · exact .inl (hS p (.inr (.inr (.inr hp))))
  · exact .inl (hS p (.inr (.inl hp)))
  · exact .inl (hl.2 p hp)
  · rcases hp with hp | hp | hp
    · exact .inl (hn.2.2.2.2 p (.inl hp)).1
    · exact (lateMem_iff.mp hp).elim (fun hp ↦ .inl (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hp⟩)))).1)
        fun hp ↦ .inl (hS p (.inr (.inl hp)))
    · exact .inl (hn.2.2.2.2 p (.inr (.inl hp))).1

/-- What the executor may free of it is held and live. -/
theorem execFrees_held {b : HeapBlock} (h : ExecFrees tb cell off σ d H b) (hpos : 0 < b.2) :
    b ∈ σ.live ∧ Meets H b := by
  rcases h with ⟨-, line, hl, rfl⟩ | ⟨T, pool, wp, sc, -, hn, hb⟩
  · obtain ⟨h0, hx⟩ := line_first hpos
    exact ⟨(hl.1 0 (by decide)).2.1 h0, _, hl.2 _ (.inr hx), hx⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi := List.mem_range.mp hi
    obtain ⟨h0, hx⟩ := line_first hpos
    exact ⟨(hn.2.2.1.1.2.2.2.1 i hi).2.1 h0, _, (hn.2.2.2.2 _ (.inr (.inl ⟨_, List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩))).1, hx⟩

/-- **The two sets read only the held memory**: with the same held bytes, a set of the later memory is one of the
earlier memory. -/
theorem execSets_congr {M : BitVec 64 → Prop} {d' : DataMem} (hr : ReadyStateFrozen σ tb cell off M d)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hH : ∀ p, M p ∨ StatByte tb p → H p) (ho : ∀ p, H p → ¬ σ.own p) (hl : LiveApart σ d)
    (hs : ∀ p, H p → d'.get? p = d.get? p) :
    (∀ p, ExecWrites tb cell off σ d' H p → ExecWrites tb cell off σ d H p) ∧
      ∀ b, ExecFrees tb cell off σ d' H b → ExecFrees tb cell off σ d H b := by
  have hq : Quiet σ σ d' d H := ⟨⟨rfl, rfl⟩, hl, fun p hp ↦ (hs p hp).symm, ho, fun _ hb _ ↦ hb, fun _ hb ↦ .inl hb⟩
  have hS : ∀ p, StatByte tb p → H p := fun p hp ↦ hH p (.inr hp)
  have hth : ∀ p, OwnThread tb cell off p → H p := fun p hp ↦ hH p (.inl (hr.thread p hp))
  have htop : ∀ T, TopologyAt T d → TopologyAt T d' := fun T h ↦
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ hs _ (hS _ (stat_ready (l := (topologyLabel, 24))
      (by decide +kernel) (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))
  have hun : PoolToStart d' → PoolToStart d := fun ⟨h1, h2⟩ ↦
    ⟨hq.wordAt (N := 16) h1 (by decide) fun p hp ↦ hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp),
      fun h ↦ h2 (htop 1 h)⟩
  have hown : ∀ line, OwnScratch σ tb off H d' line → OwnScratch σ tb off H d line := fun line h ↦
    h.step hq fun p hp ↦ ownWord_held hth hcw hp
  have hnam : ∀ T pool wp sc, PoolNames σ tb cell off H d' T pool wp sc → PoolNames σ tb cell off H d T pool wp sc :=
    fun T pool wp sc h ↦ poolNames_step h hq (fun _ hp ↦ hp) hS hth
  refine ⟨fun p hw ↦ ?_, fun b hf ↦ ?_⟩
  · rcases hw with ⟨hn, hp⟩ | ⟨hu, hp | hp | hp | ⟨line, hl, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩
    · exact .inl ⟨fun ⟨T, h⟩ ↦ hn ⟨T, htop T h⟩, hp⟩
    · exact .inr (.inl ⟨hun hu, .inl hp⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inl hp)⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inl hp))⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inr ⟨line, hown line hl, hp⟩))⟩)
    · refine .inr (.inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hp.imp_left fun hp ↦ ?_⟩)
      exact (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 q hx ↦ hs q (hn.2.2.2.2 q (.inl ⟨h2, .inr (.inl hx)⟩)).1)
          p).mp hp
  · rcases hf with ⟨hu, line, hl, hb⟩ | ⟨T, pool, wp, sc, h2, hn, hb⟩
    · exact .inl ⟨hun hu, line, hown line hl, hb⟩
    · exact .inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hb⟩

/-- **The names of `execute_with`'s contract for the pinned prover**, since the start `ms` with the runtime at `σs`: the
ready state and `TABLE`; what the call changes of them, each part with its condition; what it may free. Source: `eb503720c4`, `ProverAsm/Contract/Prove/TableShared.lean`. -/
def readyVocab (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) : ExecVocab where
  Sh := (readyShared tb cell off σs ms).and tableShared
  writes σ d H p := ExecWrites tb cell off σ d H p ∨ TableCold d ∧ InRange (addrOf tableLabel) tableBytes p
  frees := ExecFrees tb cell off
  topology := by
    rintro σ d H ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, -, -, hH⟩ p hp
    exact (hH p).mpr (.inl ((hH₁ p).mpr (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hp))))
  writes_held := by
    rintro σ d H p ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, ⟨t, -, hH₂, -⟩, -, hH⟩ (hw | ⟨-, hp⟩)
    · exact execWrites_held (fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr (.inr hp)))) hw
    · exact .inl ((hH p).mpr (.inr ((hH₂ p).mpr (.inl hp))))
  frees_held _ h hpos := execFrees_held h hpos
  congr := by
    rintro σ d d' H ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, ho₁, hcw, -⟩, ⟨t, -, hH₂, ho₂⟩, -, hH⟩ hl hs
    have hm : ∀ p, M p ∨ StatByte tb p → H p := fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr hp))
    obtain ⟨h1, h2⟩ := execSets_congr hr hcw hm
      (fun p hp ↦ ((hH p).mp hp).elim (fun h ↦ (ho₁ p h).2.1) fun h ↦ (ho₂ p h).2.1) hl hs
    exact ⟨fun p hw ↦ hw.imp (h1 p) fun ⟨hc, hp⟩ ↦ ⟨hc.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact (hs _ ((hH _).mpr (.inr ((hH₂ _).mpr (.inl (inRange_add (by show 656 + i < 664; omega))))))).symm, hp⟩, h2⟩


/-- **The shared memory's state, in the two forms**: `SetupWordsOff` is the difference. -/
theorem readyVocab_today (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hw : SetupWordsOff σ tb cell off d) :
    (ProverAsm.Contract.Prove.EntryImage.readyVocab tb cell off σs ms).Sh.At σ d H := by
  obtain ⟨H₁, H₂, ⟨⟨M, hr, h1⟩, h2⟩, h3⟩ := h
  exact ⟨H₁, H₂, ⟨⟨M, readyState_iff.2 ⟨hr, hw⟩, h1⟩, h2⟩, h3⟩

end

end Frozen.P08

#guard_axioms Frozen.P08.execAt_iff
#guard_axioms Frozen.P08.at_of
#guard_axioms Frozen.P08.readyVocab_today
