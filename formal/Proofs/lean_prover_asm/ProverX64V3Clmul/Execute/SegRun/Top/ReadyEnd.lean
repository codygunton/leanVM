module

public import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
public import ProverX64V3Clmul.Execute.SegRun.Top.Moves
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverAsm.Contract.Prove.ReadyVocab
public import ProverAsm.Contract.Prove.TablesKept
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# `execute_once`'s ready state at a later point of `segments::run` (x86-64)

`execute_once` holds the pool, `TABLES`, `TABLE` and std's statics as one ready state (`VocabSt`). `ReadyBase`: its parts that hold during a dispatch too, all but the
pool and `IN_TASK`; `ReadyBase.move`: across a step of the runtime. `ReadyStart c M`: those parts where the context `c` starts, off the call's memory; `M` is the
memory that they name. Later in the call the whole state is there again:

- `ReadyStart.pool`: with a pool (`PoolSite`), where no dispatch of `c` writes what the state reads (`still`); the pool's memory of now joins `M` (`HeldNow`);
- `ReadyStart.cold`: with none yet (`ColdSite`), `M` as it was.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (SiteG)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

variable [Kraken.Labels]

/-- **The ready state but for the pool, `TOPOLOGY`, the count of panics and `IN_TASK`**: what a setup of the pool and a dispatch keep. The parts are `VocabSt`'s. -/
structure ReadyBase (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (σ : RtState) (d : DataMem) (M : BitVec 64 → Prop)
    (t : Option GPowHdr) : Prop where
  starts : PoolStatics σ d
  tables : ProverAsm.Statement.Build.X64.GPowTablesAt σ d
  tablesMem : ∀ p, InRegions (gPowBlocks d) p → M p
  env : WordAt d (addrOf envLockLabel) 4 0
  random : RandomStatics d
  thread : ∀ p, OwnThread tb cell off p → M p
  off : ∀ p, M p ∨ StatByte tb p → (d.get? p).isSome ∧ ¬ σ.own p ∧ GotApart p 1
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  thr : ThreadsStep σs σ ms { ms with dmem := d }
  table : ProverX64V3Clmul.Hints.DlogTableAt σ d t
  apart : ∀ p, M p ∨ StatByte tb p → ¬ TableMem t p

/-- **The ready state where the context `c` starts**, off the call's stack, objects and blocks; no dispatch of `c` writes `TABLES`. -/
structure ReadyStart (cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (c : Ctx) (M : BitVec 64 → Prop) : Prop where
  st : ReadyBase (c.σ0.tls 0) cell off σs ms c.σ0 c.m0.dmem M c.tb0
  objs : ∀ q, M q ∨ StatByte (c.σ0.tls 0) q → ¬ WalkMem.WalkW c.m0 c.bl0 q
  stk : ∀ q, M q ∨ StatByte (c.σ0.tls 0) q → ¬ scratchRet c.m0 (c.S + segRunFrame) q
  tables : ∀ q, TablesMem c.m0.dmem q → ¬ c.E.writes c.m0 q

/-- The memory that the pool uses now. -/
abbrev HeldNow (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  ProverAsm.Contract.Prove.EntryImage.PoolHeld σ c.threads P.p P.wp ⟨P.tbs, P.off, l⟩ d q

end

public section

section
variable [Kraken.Labels] {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {c : Ctx} {M : BitVec 64 → Prop} {σ : RtState} {lv : List Region}
  {t : Option GPowHdr} {d : DataMem} {q : BitVec 64}

section
variable {tb : BitVec 64} {σ' : RtState} {m m' : MachineData} {t' : Option GPowHdr} {rt : Runtime} {W N : BitVec 64 → Prop} {Fd : ProverAsm.Model.End.HeapBlock → Prop}

/-- Its parts, from the ready state. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.VocabSt.base (h : VocabSt tb cell off σs ms σ d M t) : ReadyBase tb cell off σs ms σ d M t :=
  ⟨h.ready.starts, h.ready.tables, h.ready.tablesMem, h.ready.env, h.ready.random, h.ready.thread, h.off, h.cellEq, h.thr, h.table, h.apart⟩

namespace ReadyBase

/-- **The ready state, from its parts and those of a point with no job.** -/
theorem vocab (B : ReadyBase tb cell off σs ms σ d M t) (htop : ∃ T < 2 ^ 64, TopologyAt T d) (hpool : PoolCold σ tb cell off M d ∨ PoolWarm σ tb cell off M d)
    (hpan : NoPanic d) (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hTm : ∀ q, TableMem t q → (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1) :
    VocabSt tb cell off σs ms σ d M t :=
  ⟨⟨.inr htop, hpool, B.starts, B.tables, B.tablesMem, hpan, B.env, B.random, hit, B.thread⟩, B.off, B.cellEq, B.thr, B.table, hTm, B.apart⟩

theorem tables_mem (B : ReadyBase tb cell off σs ms σ d M t) (hq : TablesMem d q) : M q ∨ StatByte tb q :=
  hq.symm.imp (B.tablesMem q) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))

/-- A byte of the state is none that a step may take. -/
theorem not_source (B : ReadyBase tb cell off σs ms σ m.dmem M t) (hF : ∀ q, M q ∨ StatByte tb q → ∀ b, Fd b → ¬ InRange b.1 b.2 q) (hq : M q ∨ StatByte tb q) :
    ¬ Source σ m Fd q := by
  rintro (h | h | ⟨b, hb, h⟩)
  · exact (B.off q hq).2.1 h
  · exact not_none (B.off q hq).1 h
  · exact hF q hq b hb h

/-- **`TABLES`' buffers are the same after a step that writes none of its bytes.** -/
theorem gPow (B : ReadyBase tb cell off σs ms σ m.dmem M t) (mv : RtMove W Fd σ m σ' m') (hF : ∀ q, M q ∨ StatByte tb q → ∀ b, Fd b → ¬ InRange b.1 b.2 q)
    (hW : ∀ q, TablesMem m.dmem q → ¬ W q) : gPowBlocks m'.dmem = gPowBlocks m.dmem :=
  gPowBlocks_same fun _ hi ↦ have hx := B.tables_mem (.inl (inRange_add hi))
    (mv.stay (B.off _ hx).1 (B.off _ hx).2.1 (hF _ hx)).2.2.1 (hW _ (.inl (inRange_add hi)))

/-- **The parts after a step of the runtime** that frees none of the state's blocks (`hF`) and writes none of `TABLES`' bytes (`hW`). `N`: bytes that join the
state's memory. `henv`, `hrnd`: the values there; `ht`, `htM`: `TABLE` there, and where its memory comes from. -/
theorem move (B : ReadyBase tb cell off σs ms σ m.dmem M t) (mv : RtMove W Fd σ m σ' m') (hr : RtAt rt σ' m'.dmem)
    (hF : ∀ q, M q ∨ StatByte tb q → ∀ b, Fd b → ¬ InRange b.1 b.2 q) (hW : ∀ q, TablesMem m.dmem q → ¬ W q) (hthr : ThreadsStep σ σ' m m')
    (henv : WordAt m'.dmem (addrOf envLockLabel) 4 0) (hrnd : RandomStatics m'.dmem)
    (hN : ∀ q, N q → ((m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1) ∧ ¬ TableMem t' q) (ht : ProverX64V3Clmul.Hints.DlogTableAt σ' m'.dmem t')
    (htM : ∀ q, TableMem t' q → TableMem t q ∨ Source σ m Fd q) : ReadyBase tb cell off σs ms σ' m'.dmem (fun q ↦ M q ∨ N q) t' := by
  have stay := fun {q} (hq : M q ∨ StatByte tb q) ↦ mv.stay (B.off q hq).1 (B.off q hq).2.1 (hF q hq)
  -- the names of the threads play no part in `TABLES`
  have hq : EntryImage.Quiet σ { σ' with tls := σ.tls, thr := σ.thr } m.dmem m'.dmem (TablesMem m.dmem) :=
    { threads := ⟨rfl, rfl⟩
      live := hr.2.1
      same := fun q hq ↦ (stay (B.tables_mem hq)).2.2.1 (hW q hq)
      own := fun q hq ↦ (stay (B.tables_mem hq)).2.1
      keep := fun b hb ⟨q, hq, hin⟩ ↦ mv.live b hb fun hf ↦ hF q (B.tables_mem hq) b hf hin
      new := fun b hb ↦ by
        by_cases hl : b ∈ σ.live
        · exact .inl hl
        · exact .inr fun ⟨q, hq, hin⟩ ↦ hl ((stay (B.tables_mem hq)).2.2.2 b hb hin) }
  have old : ∀ q, M q ∨ StatByte tb q → ((m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1) ∧ ¬ TableMem t' q := fun q hq ↦
    ⟨⟨(stay hq).1, (stay hq).2.1, (B.off q hq).2.2⟩, fun ht ↦ (htM q ht).elim (B.apart q hq) (B.not_source hF hq)⟩
  have all : ∀ q, (M q ∨ N q) ∨ StatByte tb q → ((m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ GotApart q 1) ∧ ¬ TableMem t' q := fun q hq ↦ by
    rcases hq with (hq | hq) | hq
    · exact old q (.inl hq)
    · exact hN q hq
    · exact old q (.inr hq)
  exact
    { starts := ⟨fun l hl i hi ↦ (stay (.inr (.inr (.inl ⟨l, hl, inRange_add hi⟩)))).1, B.starts.noWrap, fun q hq ↦
        ⟨(stay (.inr (.inr (.inl hq)))).2.1, fun b hb hin ↦ (B.starts.off q hq).2 b ((stay (.inr (.inr (.inl hq)))).2.2.2 b hb hin) hin⟩⟩
      tables := (gPowTables_step B.tables hq (fun _ ↦ .inl) fun _ ↦ .inr : ProverAsm.Statement.Build.X64.GPowTablesAt { σ' with tls := σ.tls, thr := σ.thr } m'.dmem)
      tablesMem := fun q hq ↦ .inl (B.tablesMem q (by rwa [B.gPow mv hF hW] at hq))
      env := henv
      random := hrnd
      thread := fun q hq ↦ .inl (B.thread q hq)
      off := fun q hq ↦ (all q hq).1
      cellEq := B.cellEq
      thr := B.thr.trans hthr
      table := ht
      apart := fun q hq ↦ (all q hq).2 }

end ReadyBase

end

namespace ReadyStart

/-- **A byte of the state stays the program's.** -/
theorem stay (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (hq : M q ∨ StatByte (c.σ0.tls 0) q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ (¬ MoveW c q → d.get? q = c.m0.dmem.get? q) ∧ ∀ b ∈ σ.live, InRange b.1 b.2 q → b ∈ c.σ0.live :=
  (so.move R.st.table).stay (R.st.off q hq).1 (R.st.off q hq).2.1 fun b hb hin ↦ R.objs q hq ⟨b, List.mem_append_right _ hb, hin⟩

/-- The call's blocks have no byte of it. -/
theorem blocks (R : ReadyStart cell off σs ms c M) (q : BitVec 64) (hq : M q ∨ StatByte (c.σ0.tls 0) q) (b : Region) (hb : b ∈ c.bl0) : ¬ InRange b.1 b.2 q := fun hin ↦
  R.objs q hq ⟨b, List.mem_append_right _ hb, hin⟩

/-- It is not free at the start. -/
theorem not_source (R : ReadyStart cell off σs ms c M) (hq : M q ∨ StatByte (c.σ0.tls 0) q) : ¬ Source c.σ0 c.m0 (· ∈ c.bl0) q :=
  R.st.not_source R.blocks hq

/-- What the call writes of it, a dispatch writes. -/
theorem not_move (R : ReadyStart cell off σs ms c M) (hq : M q ∨ StatByte (c.σ0.tls 0) q) (hw : ¬ c.E.writes c.m0 q) : ¬ MoveW c q := fun h ↦ by
  rcases h with h | h | h | h
  · exact R.stk q hq (scratchRet_of_scratch h)
  · exact R.objs q hq h
  · exact hw h
  · exact R.st.apart q hq h

/-- It has its value, but where a dispatch writes. -/
theorem same (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (hq : M q ∨ StatByte (c.σ0.tls 0) q) (hw : ¬ c.E.writes c.m0 q) :
    d.get? q = c.m0.dmem.get? q := (R.stay so hq).2.2.1 (R.not_move hq hw)

theorem tables_move (R : ReadyStart cell off σs ms c M) (q : BitVec 64) (hq : TablesMem c.m0.dmem q) : ¬ MoveW c q := R.not_move (R.st.tables_mem hq) (R.tables q hq)

theorem gPow (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) : gPowBlocks d = gPowBlocks c.m0.dmem :=
  R.st.gPow (so.move R.st.table) R.blocks R.tables_move

theorem still_eq (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) : Still (c.σ0.tls 0) d q ↔ Still (c.σ0.tls 0) c.m0.dmem q := by
  unfold Still
  rw [R.gPow so]

theorem still_mem (R : ReadyStart cell off σs ms c M) (hq : Still (c.σ0.tls 0) c.m0.dmem q) : M q ∨ StatByte (c.σ0.tls 0) q := by
  rcases hq with h | h | h
  · exact .inl (R.st.tablesMem q h)
  · exact .inr (.inl h)
  · exact .inl (R.st.thread q (.inr (.inr (.inr h))))

/-- **The parts later in the call.** -/
theorem later {N : BitVec 64 → Prop} (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (hU : ¬ PoolUninit c.m0.dmem → ¬ PoolUninit d)
    (henv : WordAt d (addrOf envLockLabel) 4 0) (hrnd : RandomStatics d) (hN : ∀ q, N q → ((d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1) ∧ ¬ TableMem t q) :
    ReadyBase (c.σ0.tls 0) cell off σs ms σ d (fun q ↦ M q ∨ N q) t :=
  R.st.move (m' := c.virt d) (rt := c.rt) (so.move R.st.table) ⟨so.inv, so.apart, so.got⟩ R.blocks R.tables_move
    ⟨congrFun so.threads.1 0, fun hu ↦ ⟨so.threads, hU hu⟩⟩ henv hrnd hN (so.table _ R.st.table).1 fun _ ↦ so.tableMem R.st.table

end ReadyStart

end

section
variable [Host] {I : Image} {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {c : Ctx} {P : PoolPlace} {M : BitVec 64 → Prop} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {lv : List Region} {t : Option GPowHdr} {d : DataMem} {q : BitVec 64} {line : BitVec 64 × Nat}

/-- **`PoolPlaces` from the call's site**, and that the workers' thread-locals are off the statics that a set-up writes. -/
theorem PoolSite.places (A : PoolSite c P σ l t lv d) (hw : WordsOff c.threads P.tbs P.off) (hT : 2 ≤ c.threads) : PoolPlaces σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d := by
  obtain ⟨_, E⟩ := A.ctx.ex hT
  have reg : ∀ {i q}, i < c.threads → InScratch (scratchCell (P.tbs i) P.off) (l i) q →
      ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q := fun hi hx ↦
    Pool.FinishCall.inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hx
  refine ⟨(E.shared.2.2.2.2.2 hT).2.1, fun i hi q hq ↦ ⟨fun hm ↦ ?_, fun j h0 hj hx ↦ ?_⟩, fun i h0 hi q hq hp ↦ ?_, hw⟩
  · exact (A.pool_place (.inl (.inl hm))).2.2.2 (reg hi (.inr hq))
  · exact (A.pool_place (late_poolBytes hT (lateMem_iff.2 (.inl (.inl ⟨j, h0, hj, .inl hx⟩))))).2.2.2 (reg hi (.inr hq))
  · rcases hp with (hp | hp | hp) | hp | rfl | hp | hp
    · exact (A.ctx.stat (.inl (.inl hp))).off.2.2 i hi (.inl hq)
    · exact (A.ctx.stat (.inl (.inr (.inl hp)))).off.2.2 i hi (.inl hq)
    · exact (A.ctx.stat (.inr hp)).off.2.2 i hi (.inl hq)
    · exact (A.ctx.stat (.inl (.inr (.inr hp)))).off.2.2 i hi (.inl hq)
    · exact A.ctx.itOff.2.2 i hi (.inl hq)
    · exact (A.ctx.ro hT hp).off.2.2 i hi (.inl hq)
    · exact (A.pool_place (late_poolBytes hT (lateMem_iff.2 (.inr hp)))).2.2.2 (reg hi (.inl hq))

/-- What the pool uses now, a dispatch may change, but for the dispatcher's `WORKER_ID`. -/
theorem heldNow_site (h : HeldNow c P σ l d q) : SiteW (site c P σ l d) q ∨ InRange (P.tbs 0 + addrOf workerIdDtpoffLabel) 8 q := by
  rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h | ⟨h0, h⟩⟩ | ⟨hT, h⟩
  · exact .inl (.inr (.inl ⟨h.1, .inl h⟩))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    refine .inl (.inr (.inr ⟨i, List.mem_range.1 hi, ?_⟩))
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl h
    · rw [List.mem_singleton.1 hr] at h
      exact .inr h
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact .inr h
    · exact .inl (.inr (.inl ⟨show 2 ≤ c.threads by omega, .inr (.inr ⟨i, h0, hi, h⟩)⟩))
  · obtain ⟨l', hl', h⟩ := h
    exact .inl (.inr (.inl ⟨show 2 ≤ c.threads by omega, .inr (lateMem_iff.2 (.inl (.inl ⟨i, h0, hi, .inr ⟨l', hl', h⟩⟩)))⟩))
  · exact .inl (.inr (.inl ⟨hT, .inr (lateMem_iff.2 (.inl h))⟩))

/-- What it uses is none of `TABLE`'s. -/
theorem PoolSite.held_table (A : PoolSite c P σ l t lv d) (h : HeldNow c P σ l d q) : ¬ TableMem t q := fun ht ↦ by
  obtain ⟨h1, -, h3, -⟩ := A.table q ht
  refine (heldNow_site h).elim (quiet_siteW h1) fun h ↦ h3 ?_
  show InRange P.cell 8 q
  rw [show P.cell = _ from A.ready.1.2.2.2.2.1]
  exact h

/-- **What the pool uses now is none of what the ready state reads.** `hsrc`: what a dispatch may change comes from what the ready state does not read. -/
theorem PoolSite.held_still {S : BitVec 64 → Prop} (A : PoolSite c P σ l t lv d) (ec : P.cell = cell) (hw : ∀ q, SiteW (site c P σ l d) q → ¬ S q)
    (hcell : ∀ q, InRange cell 8 q → ¬ S q) (h : HeldNow c P σ l d q) : ¬ S q :=
  (heldNow_site h).elim (hw q) fun h ↦ hcell q (by rw [← ec, show P.cell = _ from A.ready.1.2.2.2.2.1]; exact h)

/-- **The pool between two dispatches**, from the call's site, for a memory `N` that holds what the pool uses. -/
theorem PoolSite.poolWarm {tb : BitVec 64} {N : BitVec 64 → Prop} (A : PoolSite c P σ l t lv d) (hw : WordsOff c.threads P.tbs P.off) (h0 : P.tbs 0 = tb) (hoff : P.off = off) (ec : P.cell = cell)
    (hN : ∀ q, HeldNow c P σ l d q → N q ∧ ¬ Still tb d q) : PoolWarm σ tb cell off N d :=
  ⟨c.threads, P.p, P.wp, ⟨P.tbs, P.off, l⟩, h0, hoff, ec ▸ A.ready, fun hT ↦ ec ▸ A.places hw hT, hN⟩

/-- The pool's bytes are the program's and none of `TABLE`'s. -/
theorem PoolSite.held_off (A : PoolSite c P σ l t lv d) (hr : RtAt c.rt σ d) (q : BitVec 64) (hq : HeldNow c P σ l d q) :
    ((d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1) ∧ ¬ TableMem t q := ⟨poolHeld_off A.ready hr hq, A.held_table hq⟩

theorem PoolSite.table_off (A : PoolSite c P σ l t lv d) (q : BitVec 64) (hq : TableMem t q) : (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 :=
  ⟨(A.table q hq).1.m, (A.table q hq).1.off.1, (A.table q hq).1.off.2.1⟩

/-- `POOL`'s `Once` word is one of the ready state's statics. -/
theorem uninit_of_same {d' : DataMem} (h : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q) (hd : PoolUninit d') : PoolUninit d :=
  hd.of_agree fun i hi ↦ by
    have e : addrOf poolLabel + 8#64 + BitVec.ofNat 64 i = addrOf poolLabel + BitVec.ofNat 64 (8 + i) := ProverAsm.Runtime.add_ofNat_add _ 8 i
    rw [e]
    exact (h _ (inRange_add (show 8 + i < 16 by omega))).symm

namespace ReadyStart

/-- The values of the statics that no dispatch of `c` writes. -/
theorem statics (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (still : ∀ q, Still (c.σ0.tls 0) c.m0.dmem q → ¬ c.E.writes c.m0 q) {s : Label × Nat}
    (hs : s ∈ readyStatics) (q : BitVec 64) (hq : InRange (addrOf s.1) s.2 q) : d.get? q = c.m0.dmem.get? q :=
  R.same so (.inr (stat_ready hs hq)) (still q (.inr (.inl ⟨_, hs, hq⟩)))

/-- **A pool that is set up stays so**, where no dispatch of `c` writes what the state reads. -/
theorem up (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (still : ∀ q, Still (c.σ0.tls 0) c.m0.dmem q → ¬ c.E.writes c.m0 q)
    (hd : PoolUninit d) : PoolUninit c.m0.dmem := uninit_of_same (R.statics so still (s := (poolLabel, 16)) (by decide +kernel)) hd

/-- **The ready state with the pool of now.** `hoff`, `h0`: the dispatcher; `still`: no dispatch in `c` writes what the state reads; `hcell`: nor is
the dispatcher's number of that; `hw`: the workers' thread-locals are off the statics that a set-up writes; `hit`: `IN_TASK` is clear. -/
theorem pool (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) (A : PoolSite c P σ l t lv d) (hh : PoolHeld c P σ l d) (h0 : P.tbs 0 = c.σ0.tls 0)
    (hoff : P.off = off)
    (still : ∀ q, Still (c.σ0.tls 0) c.m0.dmem q → ¬ c.E.writes c.m0 q) (hcell : ∀ q, InRange cell 8 q → ¬ Still (c.σ0.tls 0) c.m0.dmem q)
    (hw : WordsOff c.threads c.σ0.tls off) (hit : WordAt d (itOf c) 1 0) : VocabSt (c.σ0.tls 0) cell off σs ms σ d (fun q ↦ M q ∨ HeldNow c P σ l d q) t := by
  have hr : RtAt c.rt σ d := ⟨so.inv, so.apart, so.got⟩
  have ec : P.cell = cell := (A.ready.1.2.2.2.2.1.trans (congrArg (· + addrOf workerIdDtpoffLabel) h0)).trans R.st.cellEq.symm
  have hP : WordsOff c.threads P.tbs P.off := hoff ▸ hw.congr fun i hi ↦ ((A.ready.1.2.2.2.1 i hi).2.2.2.2.1.symm.trans (congrFun so.threads.1 i))
  have word : ∀ {s : Label × Nat}, s ∈ readyStatics → ∀ {n v : Nat}, n ≤ s.2 → WordAt c.m0.dmem (addrOf s.1) n v → WordAt d (addrOf s.1) n v :=
    fun hs n v hk hw ↦ hw.of_agree fun i hi ↦ R.statics so still hs _ (inRange_add (by omega))
  refine (R.later so (fun hu hd ↦ hu (R.up so still hd)) (word (s := (envLockLabel, 12)) (by decide +kernel) (by decide) R.st.env) ?_ (A.held_off hr)).vocab
    ⟨c.threads, A.ctx.tlt, A.ready.1.1⟩ (.inr (A.poolWarm hP h0 hoff ec fun q hq ↦ ⟨.inr hq, fun hs ↦ ?_⟩)) A.ready.1.2.2.2.2.2.2.2.2 hit A.table_off
  · obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := R.st.random
    exact ⟨⟨a, ha, word (s := (hrkAvail, 1)) (by decide +kernel) (by decide) h1⟩, ⟨b, hb, word (s := (hrkInsecure, 1)) (by decide +kernel) (by decide) h2⟩,
      h3.imp (word (s := (hrkDevice, 8)) (by decide +kernel) (by decide)) (word (s := (hrkDevice, 8)) (by decide +kernel) (by decide))⟩
  · have hs := (R.still_eq so).1 hs
    exact A.held_still ec (fun q hw hs ↦ (hh.wr q hw).elim (still q hs) fun hw ↦ R.not_source (R.still_mem hs) hw) hcell hq hs

/-- **The ready state with no pool yet.** `hc`: there was none at the start; `hw`, `hO`: the dispatcher's line is of what a
dispatch writes, and none of `TABLE`'s; it joins the state's memory. -/
theorem cold (R : ReadyStart cell off σs ms c M) (so : Sofar c σ lv t d) {off' : Nat} (C' : ColdSite I c σ (c.σ0.tls 0) off' line d)
    (hc : PoolCold c.σ0 (c.σ0.tls 0) cell off M c.m0.dmem) (fit : ScratchDtpoff off) (hw : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hO : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ TableMem t q)
    (hTm : ∀ q, TableMem t q → (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1) (hit : WordAt d (itOf c) 1 0) :
    VocabSt (c.σ0.tls 0) cell off σs ms σ d (fun q ↦ M q ∨ InRange (lineBlock line).1 (lineBlock line).2 q) t := by
  have hr : RtAt c.rt σ d := ⟨so.inv, so.apart, so.got⟩
  have C := C'.withOff (off := off) (Eq.trans fit (Eq.symm C'.cold.loader.scratch))
  refine (R.later so (fun hu ↦ absurd hc.once hu) C.cold.std.1 C.cold.random fun q hq ↦
    ⟨live_off hr ((C.cold.scratch 0 Nat.one_pos).2.1 (line_ne hq)) hq, hO q hq⟩).vocab ⟨c.threads, C.lt, C.topo⟩ (.inl ?_) C.cold.panic hit hTm
  exact
    { once := C.cold.once
      std := C.cold.std
      worker := R.st.cellEq ▸ C.cold.worker
      threads := C.cold.threads
      scratch := ⟨line, C.cold.scratch, fun q hq ↦ ⟨.inr hq, fun h ↦ R.tables q (.inr (by rw [R.gPow so] at h; exact h)) (hw q hq)⟩⟩ }

end ReadyStart

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ReadyStart.pool
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ReadyStart.cold
