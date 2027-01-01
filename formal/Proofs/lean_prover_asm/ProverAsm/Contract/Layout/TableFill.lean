module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Contract.Layout.FillStops
public import ProverAsm.Contract.Layout.PoolAtStart
public import ProverAsm.Runtime.BarNet

/-!
# `Table::fill`'s contract, on the runtime's current contracts

A call of a table's fill (`Call`): the runtime, its stack, its state, the pool's threads, the pool, its workers, `WORKER_ID`'s cell, the thread's
block, the workers' scratches, the table, the arguments, the entry state, and whether a pool is set up (`PoolAtStart`).

- `Entry c`: the precondition, by name. The bytes it speaks of are the ones the fill writes (`Call.ws`: the windows, `filled`, `IN_TASK`) and the ones
  that it or its claims read (`Call.Src`); each is `Usable` (data memory that is neither the runtime's nor the pool's, nor the call's stack), and no
  byte is both.
- `FillPost c m'`: the postcondition: a dispatch's (`DispatchPostAt`), with the same live blocks and the same workers' lines, the hole still unmapped,
  `TABLES` in place, `IN_TASK` clear, `filled` the column count, and each window of the height its column of the model's fill.
- `FillClause`, `FillsSpec`: one table's contract, and every table's; `FillClauseS`, `FillsSpecS`: with the stops as a
parameter. `TablesBuilt` is a clause of the precondition:
`Program::new` builds `TABLES` before the first fill.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- A call of a table's fill: its parameters and the entry state. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tb : BitVec 64
  sc : Scratches
  kind : TableKind
  a : FillArgs
  m0 : MachineData
  /-- `none`: the pool is ready. `some n`: no pool is set up, `n` threads are detected, and `T = 1`. -/
  cold : Option Nat

namespace Call

variable [Kraken.Labels] (c : Call)

/-- The context (RSI). -/
abbrev ctx : BitVec 64 := reg c.m0 .rsi

/-- The windows' slices (RDX). -/
abbrev wsl : BitVec 64 := reg c.m0 .rdx

/-- The thread's `IN_TASK` byte. -/
abbrev it : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel

/-- The column count. -/
abbrev n : Nat := c.kind.nCommittedColumns

/-- The bytes the fill writes besides its frame: the windows, `filled`, `IN_TASK`. -/
abbrev ws : List (BitVec 64 × Nat) := c.a.regions ++ [(off c.ctx 96, 8), (c.it, 1)]

/-- **The bytes that the fill or its claims read** besides the runtime's and the pool's: the arguments' (`reads`), the read-only data, `TABLES` and its
buffers, the `call` slots of the jobs' vtables, `IN_TASK`'s `tls_index`. -/
def Src (q : BitVec 64) : Prop :=
  c.a.reads q ∨ InRegions fillRodata q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks c.m0.dmem) q ∨
    (∃ v ∈ tableFillVtables, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q) ∨ InRange (addrOf inTaskTlsIndexLabel) 16 q

/-- **A byte that the caller may give to the fill**: data memory, none of the pool's or its threads' (the statics of a
dispatch are read-only, so they
are not barred), none of the runtime's or the workers' scratches', and not on the call's stack. -/
structure Usable (q : BitVec 64) : Prop where
  mapped : (c.m0.dmem.get? q).isSome
  pool : ¬ BarFix.PoolNet c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  off : OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines q
  stack : ¬ scratchRet c.m0 c.S q

end Call

/-- **`Table::fill`'s precondition.** -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  -- the machine, the runtime and the pool
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  rtPre : RtPre c.rt c.S c.σ c.m0
  ready : PoolAtStart c.cold c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem
  shared : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc [] c.m0 []
  scr : ∀ q, InRegions (c.sc.regions c.T) q → ¬ scratchRet c.m0 c.S q
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  -- `IN_TASK`
  tlsNw : NoWrap (addrOf inTaskTlsIndexLabel) 16
  tlsWord : WordAt c.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  inTask : WordAt c.m0.dmem c.it 1 0
  -- the arguments
  self : SelfAt c.m0.dmem (reg c.m0 .rdi) c.kind
  rcx : (reg c.m0 .rcx).toNat = c.n
  winLen : c.a.windows.length = c.n
  winsH : ∀ w ∈ c.a.windows, w.2 = 0 ∨ w.2 = c.a.height
  rowsLe : fillRows c.kind c.a.trace ≤ c.a.height
  keccakIn : c.kind = .keccak → 25 * c.a.height ≤ c.a.inputs.size
  ctxAt : FillCtxAt c.m0.dmem c.ctx c.kind c.a
  winAt : WindowsAt c.m0.dmem c.wsl c.a.windows
  ctxNw : NoWrap c.ctx 96
  wslNw : NoWrap c.wsl (16 * c.n)
  det : ∀ d, (∀ p, c.a.reads p → d.get? p = c.m0.dmem.get? p) → FillCtxAt d c.ctx c.kind c.a
  ctxReads : ∀ i < 96, c.a.reads (off c.ctx i)
  wslReads : ∀ i < 16 * c.n, c.a.reads (off c.wsl i)
  selfReads : ∀ x, c.kind = .arith x → c.a.reads (reg c.m0 .rdi)
  rowsReads : ∀ ta : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat → ∀ i < 8, c.a.reads (off ta (traceRowsOff c.kind + 24 + i))
  padReads : ∀ pp : BitVec 64, UsizeAt c.m0.dmem (off c.ctx 8) pp.toNat → ∀ i < 8 * c.kind.padding.size, c.a.reads (off pp i)
  -- the read-only data and `TABLES`
  vts : VtablesAt c.m0.dmem tableFillVtables
  tables : ∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables, ProverAsm.Statement.TableDataAt c.m0.dmem t
  rc : ProverAsm.Statement.TranscriptTier.RcAt c.m0.dmem
  gInitVt : GPowInitVtableAt c.m0.dmem
  rodNw : FillRodataPlaced
  gTables : GPowTablesAt c.σ c.m0.dmem
  built : TablesBuilt c.m0.dmem
  readsGt : ∀ q, c.a.reads q → ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks c.m0.dmem) q
  gbRod : ∀ q, InRegions (gPowBlocks c.m0.dmem) q → ¬ InRegions fillRodata q ∧ ¬ InRange (addrOf gPowTablesLabel) 56 q
  -- the memory
  src : ∀ q, c.Src q → c.Usable q ∧ ¬ InRegions c.ws q
  wsUse : ∀ q, InRegions c.ws q → c.Usable q ∧ ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
      (2 ≤ c.T → ¬ ThreadRo q)
  wsNw : ∀ r ∈ c.ws, 0 < r.2 → NoWrap r.1 r.2
  wsPw : (c.ws.filter (0 < ·.2)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- **`DispatchPostAt` with a pool that is ready or not set up**: its clauses, with `PoolAtStart cold` for `PoolReady`.
For `none` it is `DispatchPostAt` (`dispatchPost_iff`). -/
def DispatchPostC [Kraken.Labels] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec
    64) (T : Nat)
    (sc : Scratches) (W : BitVec 64 → Prop) (d : DataMem) (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) :
    Prop :=
  (RtAt rt σ' m'.dmem ∧ (∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ [] → b ∈ σ'.live) ∧
    PoolAtStart cold σ' T pool wp cell { sc with lines := lines' } m'.dmem ∧
    (∀ q, PoolMem pool wp T m'.dmem q → PoolMem pool wp T m.dmem q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes
    q) ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMem σ T sc.lines m.dmem p ∨ InRegions [] p) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ T sc.lines m.dmem p ∨ InRegions [] p) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions ([] ++ sc.blocks T) p) ∧ SameThreads σ σ') ∧
    SavedOff (RtMem σ T sc.lines m.dmem) m m' ∧ m'.df = false ∧
    SameOutside d m'.dmem (fun p ↦ (DispatchMem S σ pool wp T sc m p ∧ ¬ NewLive σ σ' T sc.lines lines' p) ∨ W p)

/-- **`Table::fill`'s postcondition**: the runtime and the pool after a dispatch, with the entry's live blocks and workers' lines; memory changed only
where code that dispatches may write, in the windows and in `filled`; the hole still unmapped; `IN_TASK` clear; `filled` the column count; each window
of the height holding its column of the model's `TableKind.fill`; `TABLES` built, with the entry's buffers; what a
caller that dispatches again needs of the pool since the call (`CallSince`). -/
def FillPost [Kraken.Labels] (c : Call) (m' : MachineData) : Prop :=
  ∃ σ' lines', DispatchPostC c.cold c.rt c.S c.σ σ' c.pool c.wp c.cell c.T c.sc (fun p ↦ InRegions c.a.regions p ∨
      InRange (off c.ctx 96) 8 p)
      c.m0.dmem lines' c.m0 m' ∧
    (∀ i < c.T, lines' i = c.sc.lines i) ∧ (∀ b, b ∈ σ'.live ↔ b ∈ c.σ.live) ∧ HoleKept c.m0 m' ∧
    WordAt m'.dmem c.it 1 0 ∧ UsizeAt m'.dmem (off c.ctx 96) c.n ∧
    (∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
      KsAt m'.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList) ∧
    GPowTablesAt σ' m'.dmem ∧ TablesBuilt m'.dmem ∧ gPowBlocks m'.dmem = gPowBlocks c.m0.dmem ∧
    (2 ≤ c.T → CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ' lines' m'.dmem)

/-- **One table's contract**: the fill `v` of the table `kind`, with `S` bytes of stack, on a pool whose dispatcher's `WORKER_ID` is at `cell`, its block of
thread-local storage at `tb`, and whose threads' `SCRATCH` is at the `@DTPOFF` `off`. -/
def FillClause [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (v : Kraken.Label) (kind : TableKind) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.off = off →
    SpecOrStop (Kraken.label! v) (fun m ↦ Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩)
      (fun m m' ↦ FillPost ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ m')

/-- **Every table's fill meets its contract**: what the build needs of `Table::fill`. -/
def FillsSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → FillClause rt S cell tb off v.fill kind

/-- **A table's fill's contract with the stops as a parameter**: the run returns with `FillPost`, or ends at a stop of
`Stp`, which holds every stop entry unless the trace rows' instructions are their tables' (`FillStop`). -/
def FillClauseS [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (v : Kraken.Label)
    (kind : TableKind) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a Stp, sc.off = off → FillStop a.trace a.prog Stp → ∀ m,
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        FillPost ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ st.data) ∨ Stp st) ⟨m, Kraken.label! v⟩

/-- Every table's contract, with the stops as a parameter. -/
def FillsSpecS [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → FillClauseS rt S cell tb off v.fill kind

/-- **A table's fill's contract at one stop `Stp`**, for a caller that has it at that stop only (`FillClauseAt`, `Layout/TableFill/Job`, with
`StopsOk Stp` given). -/
def FillClauseOn [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (v : Kraken.Label)
    (kind : TableKind) (Stp : MachineState → Prop) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.off = off → FillStop a.trace a.prog Stp → ∀ m,
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        FillPost ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ st.data) ∨ Stp st) ⟨m, Kraken.label! v⟩

/-- Every table's contract at one stop. -/
def FillsSpecOn [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (Stp : MachineState → Prop) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → FillClauseOn rt S cell tb off v.fill kind Stp

/-- The contract for every stop gives it at each stop. -/
theorem FillsSpecS.on [Host] {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (h : FillsSpecS rt S cell tb off) (Stp : MachineState → Prop) : FillsSpecOn rt S cell tb off Stp :=
  fun v kind hk σ T pool wp sc a ho hst m he ↦ h v kind hk σ T pool wp sc a Stp ho hst m he

/-- With every stop entry a stop, it is `FillsSpec`. -/
theorem FillsSpecS.fills [Host] {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (h : FillsSpecS rt S cell tb off) : FillsSpec rt S cell tb off :=
  fun v kind hk σ T pool wp sc a ho m he ↦ h v kind hk σ T pool wp sc a AtStop ho inferInstance m he

end

public section

/-- A byte's range holds a byte. -/
theorem pos_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h

/-- **For a pool that is ready it is `DispatchPostAt`.** -/
theorem dispatchPost_iff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {pool wp cell : BitVec 64} {T : Nat}
    {sc : Scratches}
    {W : BitVec 64 → Prop} {d : DataMem} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} :
    DispatchPostAt rt S σ σ' pool wp cell T sc W d lines' m m' ↔ DispatchPostC none rt S σ σ' pool wp cell T sc W d
        lines' m m' := Iff.rfl

section
variable [Kraken.Labels] {c : Call}

theorem none_of_usable {q : BitVec 64} (hq : c.Usable q) (h : (c.m0.dmem.get? q).isNone) : False := by
  have hm := hq.mapped
  rw [Option.isNone_iff_eq_none.mp h] at hm
  cases hm

/-- **A byte that the fill reads, off what it writes, is after the call as before it.** -/
theorem FillPost.same {m' : MachineData} (h : FillPost c m') {q : BitVec 64} (hq : c.Usable q) (hw : ¬ InRegions c.ws q) :
    m'.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨σ', lines', ⟨-, -, -, hs⟩, -⟩ := h
  refine hs q ?_
  rintro (⟨hx, -⟩ | hx | hx)
  · rcases hx with hx | hx | hx | hx | hx
    · exact hq.stack (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hq.off.1 hx
    · exact none_of_usable hq hx
    · rcases hx with hx | ⟨hT, hx⟩
      · exact hq.pool (.inl hx)
      · rcases hx with hx | ⟨w, -, hw', hx⟩
        · exact hq.pool (.inr (.inr (.inr ⟨hT, hx⟩)))
        · exact hq.pool (.inr (.inr (.inl ⟨w, hw', .inr hx⟩)))
    · rcases hx with ⟨i, hi, hx⟩ | hx | hx
      · exact hq.off.2.2 i hi hx
      · exact hq.off.1 hx
      · exact none_of_usable hq hx
  · exact hw ⟨hx.choose, List.mem_append_left _ hx.choose_spec.1, hx.choose_spec.2⟩
  · exact hw ⟨_, List.mem_append_right _ (List.mem_cons_self ..), hx⟩

end

#guard_axioms FillPost.same

end

end ProverAsm.Layout.TableFill
