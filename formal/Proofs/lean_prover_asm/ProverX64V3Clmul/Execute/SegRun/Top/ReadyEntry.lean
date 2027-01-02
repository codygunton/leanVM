module

public import ProverX64V3Clmul.Execute.SegRun.Top.ReadyCtx
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.TablesKept
import ProverAsm.Heavy

/-!
# The entry of `segments::run` in `execute_once`'s ready state (x86-64)

`ready_start`: with the caller's shared memory `H` at the call, and an environment whose dispatches write only what the pool that is there uses (`WarmW`), or with no
pool the setup's statics and what the pool takes (`ColdW`), the call starts with the ready state (`ReadyCtx e e`), and its dispatches write only the shared memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

@[expose] public section

/-- What the dispatches of a call with a pool write. -/
abbrev WarmW [Kraken.Labels] (e : Ctx) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) : BitVec 64 → Prop := SiteW (site e P e.σ0 l e.m0.dmem)

/-- What the dispatches of a call with no pool write. -/
abbrev ColdW [Kraken.Labels] (e : Ctx) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  SetupW (e.σ0.tls 0) e.threads q ∨ PoolTakes (e.σ0.tls 0) line q

end

private theorem start_ready : ∀ s ∈ startStatics, s ∉ readyStatics := by decide +kernel
private theorem hooks_obj : Obj.cell (spawnHooksDtpoffLabel, 16) ∈ setupObjs := by decide +kernel
private theorem tables_ready : (gPowTablesLabel, 56) ∈ readyStatics := by decide +kernel
private theorem tables_obj : Obj.static (gPowTablesLabel, 56) ∉ setupObjs := by decide +kernel

public section

variable [Host] {I : Image} {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {e : Ctx} {H M : BitVec 64 → Prop} {q : BitVec 64}

/-- **An object of the setups' that the ready state does not read** has none of its bytes: the link, and no live block holds a byte of the image. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ImageHere.obj_still {S : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData} (K : ImageHere I S σ tb off m) (hs : HasStatics I)
    (hbuf : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live) {o : Obj} (ho : o ∈ setupObjs) (h1 : ∀ s ∈ readyStatics, o ≠ .static s) (h2 : o ≠ .cell (spawnHooksDtpoffLabel, 16))
    (hin : InRange (o.at tb).1 (o.at tb).2 q) : ¬ Still tb m.dmem q := by
  have hI := setupObj_in K.sub ho
  rintro (⟨b, hb, hq⟩ | ⟨s, hs', hq⟩ | hq)
  · exact (K.byte (Obj.region hI) hin).2.2.2.2 b (hbuf b hb) hq
  · exact obj_disjoint K.link hI (show (Obj.static s).In I from hs.statics s hs') (h1 s hs') hin hq
  · exact obj_disjoint K.link hI (setupObj_in K.sub hooks_obj) h2 hin hq

/-- A byte of `TABLES` is in no object of the setups'. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ImageHere.obj_tables {S : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData} (K : ImageHere I S σ tb off m) (hs : HasStatics I)
    (hbuf : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live) {o : Obj} (ho : o ∈ setupObjs) (hin : InRange (o.at tb).1 (o.at tb).2 q) : ¬ TablesMem m.dmem q := by
  have hI := setupObj_in K.sub ho
  rintro (hq | ⟨b, hb, hq⟩)
  · exact obj_disjoint K.link hI (show (Obj.static (gPowTablesLabel, 56)).In I from hs.statics _ tables_ready) (fun e ↦ tables_obj (e ▸ ho)) hin hq
  · exact (K.byte (Obj.region hI) hin).2.2.2.2 b (hbuf b hb) hq

/-- **The call starts with the ready state**, for an environment that writes none of `TABLES`. `hoff`: the shared memory is off the call's stack and objects. -/
theorem ReadyCtx.entry (hv : VocabSt (e.σ0.tls 0) cell off σs ms e.σ0 e.m0.dmem M e.tb0) (hH : ∀ q, vocabMem (e.σ0.tls 0) M e.tb0 q → H q)
    (hoff : ∀ q, HeldMem e.σ0 H q → ¬ scratchRet e.m0 (e.S + segRunFrame) q ∧ ¬ WalkMem.WalkW e.m0 e.bl0 q) (fit : ScratchDtpoff off)
    (cellT : ∀ q, InRange cell 8 q → ¬ InRange (addrOf gPowTablesLabel) 56 q) (tables : ∀ q, TablesMem e.m0.dmem q → ¬ e.E.writes e.m0 q)
    (topo : TopologyAt e.threads e.m0.dmem)
    (mode : ((∀ q, Still (e.σ0.tls 0) e.m0.dmem q → ¬ e.E.writes e.m0 q) ∧ (∀ q, InRange cell 8 q → ¬ Still (e.σ0.tls 0) e.m0.dmem q) ∧
      (2 ≤ e.threads → e.σ0.tls 1 ≠ 0) ∧ WordsOff e.threads e.σ0.tls off) ∨ PoolCold e.σ0 (e.σ0.tls 0) cell off M e.m0.dmem ∧ 2 ≤ e.threads) : ReadyCtx cell off σs ms e e H M where
  «from» := .refl hv.table
  ready := ⟨hv.base, fun q hq ↦ (hoff q (.inl (hH q (.inl hq)))).2, fun q hq ↦ (hoff q (.inl (hH q (.inl hq)))).1, tables⟩
  mem q hq := .inl (.inl (hH q (.inl hq)))
  fit := fit
  cellT := cellT
  tabs _ h := ⟨h, rfl⟩
  words _ h := ⟨topologyAt_unique h topo, fun _ _ _ h ↦ h⟩
  mode := mode

/-- **What a ready pool uses is the ready state's own memory, and nothing that it reads.** The names of the pool are words of the memory, so the state has the same.
`K`, `hs`: the program's image. -/
theorem held_of_ready {T Sf : Nat} {σ : RtState} {m : MachineData} {tb p wp : BitVec 64} {tbs : Nat → BitVec 64} {l : Nat → BitVec 64 × Nat}
    (hp : PoolReady σ T p wp cell ⟨tbs, off, l⟩ m.dmem) (h0 : tbs 0 = tb) (hr : ReadyState σ tb cell off M m.dmem)
    (K : ImageHere I Sf σ tb off m) (hs : HasStatics I) (hq : ProverAsm.Contract.Prove.EntryImage.PoolHeld σ T p wp ⟨tbs, off, l⟩ m.dmem q) : M q ∧ ¬ Still tb m.dmem q := by
  have hbuf : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live := fun b hb ↦ (gPowBlocks_live hr.tables hb).1
  have hT1 : 1 ≤ T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hp.1.1
    exact h1
  have ec : cell = tb + addrOf workerIdDtpoffLabel := hp.1.2.2.2.2.1.trans (congrArg (· + addrOf workerIdDtpoffLabel) h0)
  have s0 := hp.1.2.2.2.1 0 hT1
  have h0 : (tbs 0) = tb := h0
  rcases hr.pool with hc | ⟨T', p', wp', sc, h1, h2, h3, h5, h4⟩
  · have hT : ¬ 2 ≤ T := fun hT ↦ (hp.2.2.2.1 hT).2.1 1 Nat.one_pos hT (hc.threads 1 Nat.one_pos)
    obtain ⟨line, hs', hl⟩ := hc.scratch
    have hs0 := s0.1
    rw [show (Scratches.mk tbs off l).tbs 0 = tb from h0] at hs0
    have el : l 0 = line := scratchAt_unique hs0 (hs' 0 Nat.one_pos).1
    rcases hq with hq | ⟨r, hr', hin⟩ | ⟨i, hi, hq⟩ | ⟨h, -⟩
    · exact absurd hq.1 hT
    · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
      obtain rfl : i = 0 := by have := List.mem_range.1 hi; omega
      rcases List.mem_cons.1 hr' with rfl | hr'
      · have hin : InRange (scratchCell (tbs 0) off) scratchCellBytes q := hin
        rw [h0] at hin
        exact ⟨hr.thread q (.inl hin), K.obj_still hs hbuf scratch_obj nofun (by decide +kernel) (by rw [← scratchCell_obj K.loader.scratch]; exact hin)⟩
      · rw [List.mem_singleton.1 hr'] at hin
        have hin : InRange (lineBlock (l 0)).1 (lineBlock (l 0)).2 q := hin
        rw [el] at hin
        have hlv := (hs' 0 Nat.one_pos).2.1 (line_ne hin)
        refine ⟨(hl q hin).1, ?_⟩
        rintro (h | ⟨s, hs'', h⟩ | h)
        · exact (hl q hin).2 h
        · exact (K.byte (Obj.region (show (Obj.static s).In I from hs.statics s hs'')) h).2.2.2.2 _ hlv hin
        · exact (K.byte (Obj.region (setupObj_in K.sub hooks_obj)) h).2.2.2.2 _ hlv hin
    · obtain rfl : i = 0 := by omega
      rcases hq with hq | ⟨h, -⟩
      · have hq : InRange (tbs 0 + addrOf workerIdDtpoffLabel) 8 q := hq
        rw [h0] at hq
        exact ⟨hr.thread q (.inr (.inl (ec ▸ hq))), K.obj_still hs hbuf worker_obj nofun (by decide +kernel) hq⟩
      · exact absurd h (Nat.lt_irrefl 0)
    · exact absurd h hT
  · obtain rfl : T' = T := topologyAt_unique h3.1.1 hp.1.1
    refine h4 q ?_
    by_cases hT : 2 ≤ T'
    · obtain ⟨-, rfl, rfl, eo, hs'⟩ := PoolNames.unique hp rfl (⟨h1, h2, h3, h5, h4⟩ : PoolNames σ tb cell off M m.dmem T' p' wp' sc) hT
      rcases hq with hq | ⟨r, hr', hin⟩ | ⟨i, hi, hq⟩ | ⟨-, ⟨i, i0, hi, hq⟩ | ⟨i, i0, hi, hq⟩⟩
      · exact .inl hq
      · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
        refine .inr (.inl ⟨r, List.mem_flatMap.2 ⟨i, hi, ?_⟩, hin⟩)
        rw [(hs' i (List.mem_range.1 hi)).1, (hs' i (List.mem_range.1 hi)).2, eo]
        exact hr'
      · refine .inr (.inr (.inl ⟨i, hi, ?_⟩))
        unfold ThreadWord at hq ⊢
        rw [(hs' i hi).1]
        exact hq
      · refine .inr (.inr (.inr ⟨hT, .inl ⟨i, i0, hi, ?_⟩⟩))
        rw [(hs' i hi).1]
        exact hq
      · refine .inr (.inr (.inr ⟨hT, .inr ⟨i, i0, hi, ?_⟩⟩))
        rw [(hs' i hi).1]
        exact hq
    · have s1 := (h3.1.2.2.2.1 0 hT1).1
      have hs0 := s0.1
      rw [h1, h2] at s1
      rw [show (Scratches.mk tbs off l).tbs 0 = tb from h0] at hs0
      have el : sc.lines 0 = l 0 := scratchAt_unique s1 hs0
      rcases hq with hq | ⟨r, hr', hin⟩ | ⟨i, hi, hq⟩ | ⟨h, -⟩
      · exact absurd hq.1 hT
      · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
        obtain rfl : i = 0 := by have := List.mem_range.1 hi; omega
        refine .inr (.inl ⟨r, List.mem_flatMap.2 ⟨0, hi, ?_⟩, hin⟩)
        rw [h1, h2, el, ← h0]
        exact hr'
      · obtain rfl : i = 0 := by omega
        refine .inr (.inr (.inl ⟨0, hi, ?_⟩))
        unfold ThreadWord at hq ⊢
        rw [h1, ← h0]
        exact hq
      · exact absurd h hT

/-- **A dispatch at the call's entry writes `POOL` only if the pool was not set up at the start `ms`** of the shared memory. `C`, `K`, `hs`: as for `ready_start`. -/
theorem writes_pool_cold (hR : ReadySharedAt (e.σ0.tls 0) cell off σs ms e.σ0 e.m0.dmem H) (K : ImageHere I (e.S + segRunFrame) e.σ0 (e.σ0.tls 0) off e.m0) (hs : HasStatics I)
    (C : (∃ P l, PoolReady e.σ0 e.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ e.m0.dmem ∧ P.tbs 0 = e.σ0.tls 0 ∧ P.off = off ∧ P.cell = cell ∧
        ∀ q, e.E.writes e.m0 q → WarmW e P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), ColdSite J e e.σ0 (e.σ0.tls 0) off line e.m0.dmem ∧ ∀ q, e.E.writes e.m0 q → ColdW e line q)
    (hq : e.E.writes e.m0 (addrOf poolLabel)) : PoolUninit ms.dmem := by
  refine Classical.byContradiction fun hu ↦ ?_
  obtain ⟨⟨M, hr, -⟩, -, -, ht⟩ := hR
  rcases C with ⟨P, l, hp, h0, h1, h2, hw⟩ | ⟨J, line, C, -⟩
  swap
  · exact (ht.2 hu).2 C.cold.once
  rw [h2, h1] at hp
  have hbuf : ∀ b ∈ gPowBlocks e.m0.dmem, b ∈ e.σ0.live := fun b hb ↦ (gPowBlocks_live hr.tables hb).1
  have hS : Still (e.σ0.tls 0) e.m0.dmem (addrOf poolLabel) := .inr (.inl ⟨(poolLabel, 16), by decide +kernel, inRange_self (by decide)⟩)
  have of : ¬ ProverAsm.Contract.Prove.EntryImage.PoolHeld e.σ0 e.threads P.p P.wp ⟨P.tbs, off, l⟩ e.m0.dmem (addrOf poolLabel) := fun h ↦ (held_of_ready hp h0 hr K hs h).2 hS
  rcases hw _ hq with hq | ⟨hT, hq | hq⟩ | ⟨i, hi, hq⟩
  · have hq : InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 (addrOf poolLabel) := hq
    rw [h0] at hq
    exact K.obj_still hs hbuf inTask_obj nofun (by decide +kernel) hq hS
  · exact of (.inl hq)
  · exact (lateMem_iff.1 hq).elim (fun h ↦ of (.inr (.inr (.inr ⟨hT, h⟩)))) fun ⟨s, hs', hq⟩ ↦
      K.obj_still hs hbuf (start_obj s hs') (fun s' h he ↦ start_ready s hs' (Obj.static.inj he ▸ h)) nofun hq hS
  · have hq : InScratch (scratchCell (P.tbs i) P.off) (l i) (addrOf poolLabel) := hq
    rw [h1] at hq
    exact of (.inr (.inl (Pool.FinishCall.inScratch_regions (sc := ⟨P.tbs, off, l⟩) hi hq)))

/-- **The call at its entry has the caller's ready state.** `hsh`: the caller's shared memory; `C`: the pool that is there, and the environment's writes are its own bytes,
or with no pool the setup's and what the pool takes; `K`, `hs`: the program's image. -/
theorem ready_start (hsh : (readyVocab (e.σ0.tls 0) cell off σs ms).Sh.At e.σ0 e.m0.dmem H)
    (hoff : ∀ q, HeldMem e.σ0 H q → ¬ scratchRet e.m0 (e.S + segRunFrame) q ∧ ¬ WalkMem.WalkW e.m0 e.bl0 q)
    (K : ImageHere I (e.S + segRunFrame) e.σ0 (e.σ0.tls 0) off e.m0) (hs : HasStatics I) (hT : DlogTableAt e.σ0 e.m0.dmem e.tb0)
    (C : (∃ P l, PoolReady e.σ0 e.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ e.m0.dmem ∧ P.tbs 0 = e.σ0.tls 0 ∧ P.off = off ∧ P.cell = cell ∧
        ∀ q, e.E.writes e.m0 q → WarmW e P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), ColdSite J e e.σ0 (e.σ0.tls 0) off line e.m0.dmem ∧ ∀ q, e.E.writes e.m0 q → ColdW e line q) :
    (∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) ∧ (∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) ∧ ∃ M, ReadyCtx cell off σs ms e e H M := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 hsh
  obtain rfl := table_unique hT hv.table
  have hr := hv.ready
  have hHM : ∀ q, vocabMem (e.σ0.tls 0) M e.tb0 q → H q := fun q ↦ (hH q).2
  have hMH : ∀ q, M q → HeldMem e.σ0 H q := fun q hq ↦ .inl (hHM q (.inl (.inl hq)))
  have hbuf : ∀ b ∈ gPowBlocks e.m0.dmem, b ∈ e.σ0.live := fun b hb ↦ (gPowBlocks_live hr.tables hb).1
  -- the link: the bytes that a dispatch takes of the program's, and those that the ready state reads
  have it_still : ∀ q, InRange (e.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q → ¬ Still (e.σ0.tls 0) e.m0.dmem q := fun q hq ↦
    K.obj_still hs hbuf inTask_obj nofun (by decide +kernel) hq
  have st_still : ∀ q, StartStatic q → ¬ Still (e.σ0.tls 0) e.m0.dmem q := fun q ⟨s, hs', hq⟩ ↦
    K.obj_still hs hbuf (start_obj s hs') (fun s' h he ↦ start_ready s hs' (Obj.static.inj he ▸ h)) nofun hq
  have wk_still : ∀ q, InRange cell 8 q → ¬ Still (e.σ0.tls 0) e.m0.dmem q := fun q hq ↦
    K.obj_still hs hbuf worker_obj nofun (by decide +kernel) (by rw [hv.cellEq] at hq; exact hq)
  have cellT : ∀ q, InRange cell 8 q → ¬ InRange (addrOf gPowTablesLabel) 56 q := fun q hq h ↦ wk_still q hq (.inr (.inl ⟨_, tables_ready, h⟩))
  have tab_still : ∀ q, TablesMem e.m0.dmem q → Still (e.σ0.tls 0) e.m0.dmem q := fun q hq ↦
    hq.elim (fun h ↦ .inr (.inl ⟨_, tables_ready, h⟩)) .inl
  have it_held : ∀ q, InRange (e.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q → HeldMem e.σ0 H q := fun q hq ↦ hMH q (hr.thread q (.inr (.inr (.inl hq))))
  have st_held : ∀ q, StartStatic q → HeldMem e.σ0 H q := fun q hq ↦ .inl (hHM q (.inl (.inr (.inr (.inl hq)))))
  rcases C with ⟨P, l, hp, h0, h1, h2, hw⟩ | ⟨J, line, C, hw⟩
  · rw [h2, h1] at hp
    have hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q ∧ ¬ Still (e.σ0.tls 0) e.m0.dmem q := fun q hq ↦ by
      have of : ProverAsm.Contract.Prove.EntryImage.PoolHeld e.σ0 e.threads P.p P.wp ⟨P.tbs, off, l⟩ e.m0.dmem q → HeldMem e.σ0 H q ∧ ¬ Still (e.σ0.tls 0) e.m0.dmem q := fun h ↦
        have k := held_of_ready hp h0 hr K hs h
        ⟨hMH q k.1, k.2⟩
      rcases hw q hq with hq | ⟨hT, hq | hq⟩ | ⟨i, hi, hq⟩
      · have hq : InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1 q := hq
        rw [h0] at hq
        exact ⟨it_held q hq, it_still q hq⟩
      · exact of (.inl hq)
      · exact (lateMem_iff.1 hq).elim (fun h ↦ of (.inr (.inr (.inr ⟨hT, h⟩)))) fun h ↦ ⟨st_held q h, st_still q h⟩
      · have hq : InScratch (scratchCell (P.tbs i) P.off) (l i) q := hq
        rw [h1] at hq
        exact of (.inr (.inl (Pool.FinishCall.inScratch_regions (sc := ⟨P.tbs, off, l⟩) hi hq)))
    exact ⟨fun q hq ↦ (hW q hq).1, fun q hq ↦ .inl (hHM q (.inr hq)), M, .entry hv hHM hoff K.loader.scratch cellT (fun q hq hx ↦ (hW q hx).2 (tab_still q hq)) hp.1.1
      (.inl ⟨fun q hq hx ↦ (hW q hx).2 hq, wk_still, fun hT ↦ (hp.2.2.2.1 hT).2.1 1 Nat.one_pos hT, hr.words hp⟩)⟩
  · have hc : PoolCold e.σ0 (e.σ0.tls 0) cell off M e.m0.dmem := hr.pool.resolve_right fun ⟨T, p, wp, sc, h1, h2, h3, h5, h4⟩ ↦ by
      obtain rfl : T = e.threads := topologyAt_unique h3.1.1 C.topo
      exact (h3.2.2.2.1 C.two).2.1 1 Nat.one_pos C.two (C.cold.threads 1 Nat.one_pos)
    obtain ⟨line0, hs', hl⟩ := hc.scratch
    obtain rfl := scratchAt_unique (C.cold.scratch 0 Nat.one_pos).1 (hs' 0 Nat.one_pos).1
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ .inl (hHM q (.inr hq)), M, .entry hv hHM hoff K.loader.scratch cellT (fun q hq hx ↦ ?_) C.topo (.inr ⟨hc, C.two⟩)⟩
    · rcases hw q hq with ((hq | ⟨-, hq⟩) | hq) | hq | hq | hq | hq
      · exact .inl (hHM q (.inl (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq))))
      · exact .inl (hHM q (.inl (.inr (.inr (.inr (.inr hq))))))
      · exact it_held q hq
      · exact it_held q hq
      · exact st_held q hq
      · exact hMH q (hr.thread q (.inl (by rw [scratchCell_obj K.loader.scratch]; exact hq)))
      · exact hMH q (hl q hq).1
    · have ob : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at (e.σ0.tls 0)).1 (o.at (e.σ0.tls 0)).2 q → False := fun ho hin ↦ K.obj_tables hs hbuf ho hin hq
      rcases hw q hx with hw | hw | ⟨s, hs'', hw⟩ | hw | hw
      · obtain ⟨o, ho, hin⟩ := setupW_obj hw
        exact ob ho hin
      · exact ob inTask_obj hw
      · exact ob (start_obj s hs'') hw
      · exact ob scratch_obj hw
      · rcases hq with hq | hq
        · exact (K.byte (Obj.region (show (Obj.static (gPowTablesLabel, 56)).In I from hs.statics _ tables_ready)) hq).2.2.2.2 _ ((hs' 0 Nat.one_pos).2.1 (line_ne hw)) hw
        · exact (hl q hw).2 hq

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ready_start
