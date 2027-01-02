module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdStart
public import ProverX64V3Clmul.Execute.SegRun.Top.ReadyEnd
public import ProverX64V3Clmul.Execute.SegRun.Top.SharedEnd
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# `segments::run`'s contexts with the caller's shared memory (x86-64)

`ReadyCtx e c H M`: the context `c` of the call `e` starts with the ready state (`ReadyStart`), and its memory `M` comes from the caller's shared memory `H` or was
free at the entry. Either a pool is there and no dispatch of `c` writes what the ready state reads, or there is none, with two threads or more.

- `ReadyCtx.setup`: the context after the pool's setup is one too;
- `ReadyCtx.vocab`: the whole ready state at each point of `c` with no job (`PoolAt`);
- `ReadyCtx.ret`: at the return `SegRunPostShared` of the call `e`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPostShared)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **The context `c` of the call `e` starts with the ready state.** `H`: the caller's shared memory at the entry of `e`; `M`: the state's own memory where `c` starts.
- `mem`: where that memory comes from; `fit`: `off` is the offset of `SCRATCH`; `cellT`: the link, `WORKER_ID` and `TABLES`;
- `mode`: a pool is there (or one thread), and no dispatch of `c` writes what the state reads, and the workers' thread-locals are off the statics that a set-up writes; or no pool, two threads or more. -/
structure ReadyCtx [Host] (cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (e c : Ctx) (H M : BitVec 64 → Prop) : Prop where
  «from» : From e c
  ready : ReadyStart cell off σs ms c M
  mem : ∀ q, M q ∨ StatByte (c.σ0.tls 0) q → HeldMem e.σ0 H q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q
  fit : ScratchDtpoff off
  cellT : ∀ q, InRange cell 8 q → ¬ InRange (addrOf gPowTablesLabel) 56 q
  /-- `TABLES` is the entry's. -/
  tabs : ∀ q, TablesMem e.m0.dmem q → TablesMem c.m0.dmem q ∧ c.m0.dmem.get? q = e.m0.dmem.get? q
  /-- The count of the threads and the pool, once set at the entry, are those of this call. -/
  words : ∀ T, TopologyAt T e.m0.dmem → T = c.threads ∧ ∀ p wp, 2 ≤ T → PoolWords p wp e.m0.dmem → PoolWords p wp c.m0.dmem
  mode : ((∀ q, Still (c.σ0.tls 0) c.m0.dmem q → ¬ c.E.writes c.m0 q) ∧ (∀ q, InRange cell 8 q → ¬ Still (c.σ0.tls 0) c.m0.dmem q) ∧
      (2 ≤ c.threads → c.σ0.tls 1 ≠ 0) ∧ WordsOff c.threads c.σ0.tls off) ∨
    PoolCold c.σ0 (c.σ0.tls 0) cell off M c.m0.dmem ∧ 2 ≤ c.threads

end

private theorem static_obj : ∀ s ∈ readyStatics, s = (gPowTablesLabel, 56) ∨ Obj.static s ∈ setupObjs := by decide +kernel
private theorem start_ready : ∀ s ∈ startStatics, s ∉ readyStatics := by decide +kernel
private theorem hooks_obj : Obj.cell (spawnHooksDtpoffLabel, 16) ∈ setupObjs := by decide +kernel

public section

variable [Host] {I : Image} {cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {e c : Ctx} {P : PoolPlace} {H M : BitVec 64 → Prop}
  {σ σ1 : RtState} {l : Nat → BitVec 64 × Nat} {lv bl eb : List Region} {t : Option GPowHdr} {d d1 : DataMem} {q tb : BitVec 64} {line : BitVec 64 × Nat}

/-! ## Bytes of the pool -/

/-- What the pool uses now is off the call's stack. -/
theorem PoolSite.held_stk (A : PoolSite c P σ l t lv d) (h : HeldNow c P σ l d q) : ¬ scratchRet c.m0 (c.S + segRunFrame) q := by
  have pl : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q → ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun h ↦ (A.pool_place h).1
  rcases h with h | h | ⟨i, hi, h | ⟨h0, h⟩⟩ | ⟨hT, h⟩
  · exact pl (.inl (.inl h))
  · exact A.ctx.scr.2 q h
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact pl (static_poolBytes (.inr (by rw [show P.cell = _ from A.ready.1.2.2.2.2.1]; exact h)))
    · exact pl (late_poolBytes (show 2 ≤ c.threads by omega) (.inr ⟨i, h0, hi, h⟩))
  · obtain ⟨l', hl', h⟩ := h
    exact pl (late_poolBytes (show 2 ≤ c.threads by omega) (lateMem_iff.2 (.inl (.inl ⟨i, h0, hi, .inr ⟨l', hl', h⟩⟩))))
  · exact pl (late_poolBytes hT (lateMem_iff.2 (.inl h)))

/-- A quiet byte is none that the pool uses now. -/
theorem PoolSite.held_quiet (A : PoolSite c P σ l t lv d) (hq : Quiet (site c P σ l d) q) : ¬ HeldNow c P σ l d q := fun h ↦
  (heldNow_site h).elim (quiet_siteW hq.1) fun h ↦ hq.2.2.1 (by
    show InRange P.cell 8 q
    rw [show P.cell = _ from A.ready.1.2.2.2.2.1]
    exact h)

/-- **What the pool takes at its setup is none of what the ready state reads**: the link, and no live block holds a byte of the image. `hT`: `TABLES`' words. -/
theorem ColdSite.takes_still (C : ColdSite I c σ tb off line d) (hbuf : ∀ b ∈ gPowBlocks d, b ∈ σ.live)
    (hbl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks d) q)
    (hT : ¬ InRange (addrOf gPowTablesLabel) 56 q) (h : PoolTakes tb line q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q) : ¬ Still tb d q := by
  -- an object of the setups' has no byte in a live block
  have live : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at tb).1 (o.at tb).2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun ho hin ↦
    ((C.cold.image _ (Obj.region (tb := tb) (setupObj_in C.sub ho))).2 q hin).2
  have two : ∀ {o o' : Obj}, o ∈ setupObjs → o' ∈ setupObjs → o ≠ o' → InRange (o.at tb).1 (o.at tb).2 q → ¬ InRange (o'.at tb).1 (o'.at tb).2 q :=
    fun h1 h2 hn i1 i2 ↦ obj_disjoint C.link (setupObj_in C.sub h1) (setupObj_in C.sub h2) hn i1 i2
  have buf : ∀ {o : Obj}, o ∈ setupObjs → InRange (o.at tb).1 (o.at tb).2 q → ¬ InRegions (gPowBlocks d) q := fun ho hin ⟨b, hb, hq⟩ ↦
    live ho hin b (hbuf b hb) hq
  rintro (hs | ⟨s, hs, hin⟩ | hin)
  · rcases h with (h | ⟨s, hs', h⟩ | h | h) | h
    · exact buf inTask_obj h hs
    · exact buf (start_obj s hs') h hs
    · exact buf scratch_obj h hs
    · exact hbl q h hs
    · exact buf worker_obj h hs
  · rcases static_obj s hs with rfl | ho
    · exact hT hin
    rcases h with (h | ⟨s', hs', h⟩ | h | h) | h
    · exact two ho inTask_obj nofun hin h
    · exact two ho (start_obj s' hs') (fun e ↦ start_ready s' hs' (Obj.static.inj e ▸ hs)) hin h
    · exact two ho scratch_obj nofun hin h
    · exact live ho hin _ ((C.cold.scratch 0 Nat.one_pos).2.1 (line_ne h)) h
    · exact two ho worker_obj nofun hin h
  · rcases h with (h | ⟨s', hs', h⟩ | h | h) | h
    · exact two hooks_obj inTask_obj (by decide +kernel) hin h
    · exact two hooks_obj (start_obj s' hs') nofun hin h
    · exact two hooks_obj scratch_obj (by decide +kernel) hin h
    · exact live hooks_obj hin _ ((C.cold.scratch 0 Nat.one_pos).2.1 (line_ne h)) h
    · exact two hooks_obj worker_obj (by decide +kernel) hin h

namespace ReadyCtx

/-- The program's bytes of the state are in none of the call's blocks. -/
theorem off_lv (K : ReadyCtx cell off σs ms e c H M) (so : Sofar c σ lv t d) (hq : M q ∨ StatByte (c.σ0.tls 0) q) {b : Region} (hb : b ∈ lv) : ¬ InRange b.1 b.2 q := fun hin ↦ by
  by_cases h0 : b ∈ c.bl0
  · exact K.ready.blocks q hq b h0 hin
  · exact K.ready.not_source hq ((so.move K.ready.st.table).new b (so.live_of_lv hb) ((so.fresh b hb).1 h0) q hin)

/-- What a dispatch of `c` may change comes from the caller's shared memory, or was free at the entry. -/
theorem env_mem (K : ReadyCtx cell off σs ms e c H M) (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hq : EnvW c q) :
    HeldMem e.σ0 H q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q :=
  hq.elim (fun h ↦ (K.from.writes q h).imp_left (hW q)) fun h ↦ .inr (K.from.source h)

theorem worker_mem (K : ReadyCtx cell off σs ms e c H M) (hq : InRange (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) 8 q) : M q :=
  K.ready.st.thread q (.inr (.inl (by rw [K.ready.st.cellEq]; exact hq)))

/-- **A pool that is set up stays so.** -/
theorem up (K : ReadyCtx cell off σs ms e c H M) (so : Sofar c σ lv t d) : ¬ PoolUninit c.m0.dmem → ¬ PoolUninit d := fun hu hd ↦
  K.mode.elim (fun ⟨h, _⟩ ↦ hu (K.ready.up so h hd)) fun ⟨h, _⟩ ↦ hu h.once

/-- **A dispatch of `c` writes `POOL` only if the pool was not set up at the start `ms`.** -/
theorem pool_cold (K : ReadyCtx cell off σs ms e c H M) (hq : c.E.writes c.m0 (addrOf poolLabel)) : PoolUninit ms.dmem :=
  Classical.byContradiction fun hu ↦ K.mode.elim (fun ⟨h, _⟩ ↦ h _ (.inr (.inl ⟨(poolLabel, 16), by decide +kernel, inRange_self (by decide)⟩)) hq) fun ⟨h, _⟩ ↦ (K.ready.st.thr.2 hu).2 h.once

/-- **The whole ready state at a point of `c` with no job.** `N`: the pool's memory that joins `M`. -/
theorem vocab (K : ReadyCtx cell off σs ms e c H M) (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hpre : EntryPre c) (so : Sofar c σ lv t d)
    (hr : ReadsOff c) (A : PoolAt c σ t lv d) : ∃ N : BitVec 64 → Prop, VocabSt (c.σ0.tls 0) cell off σs ms σ d (fun q ↦ M q ∨ N q) t ∧
      ∀ q, N q → (HeldMem e.σ0 H q ∨ Source e.σ0 e.m0 (· ∈ e.bl0) q) ∧ ∀ b ∈ lv, ¬ InRange b.1 b.2 q := by
  rcases A.pool hr with ⟨P0, l, hP0, h0, hh0⟩ | ⟨I, off', line, C, hoff, hw⟩
  · have hs := hP0.ctx.stack.sd
    have e : BitVec.ofNat 64 off = BitVec.ofNat 64 P0.off := Eq.trans K.fit (Eq.symm hh0.fit)
    have hP := hP0.withPlace hs e
    have hh := hh0.withPlace (Sd := P0.Sd) e
    rcases K.mode with ⟨h1, h2, -, h3⟩ | ⟨hc, hT⟩
    · refine ⟨_, K.ready.pool so hP hh h0 rfl h1 h2 h3 (A.clear hr), fun q hq ↦ ⟨?_, fun b hb hin ↦ hP.held_quiet (hP.blk_quiet so hb hin) hq⟩⟩
      refine (heldNow_site hq).elim (fun h ↦ K.env_mem hW (hh.wr q h)) fun h ↦ K.mem q (.inl (K.worker_mem ?_))
      rw [h0] at h
      exact h
    · have h := (hP.ready.2.2.2.1 hT).2.1 1 Nat.one_pos hT
      rw [so.threads.1] at h
      exact absurd (hc.threads 1 Nat.one_pos) h
  · rcases K.mode with ⟨-, -, h3, -⟩ | ⟨hc, -⟩
    · have h := C.cold.threads 1 Nat.one_pos
      rw [so.threads.1] at h
      exact absurd h (h3 C.two)
    · have hT := (so.table _ hpre.table.1).1
      have tm := fun q hq ↦ table_mem (q := q) so hT hpre.table.2.1 (fun g e b hb ↦ so.stackLive b (table_live hT e hb)) hq
      exact ⟨_, K.ready.cold so C hc K.fit (fun q hq ↦ hw q (.inr (.inr (.inr hq)))) (fun q hq ↦ (hoff q (.inr hq)).2)
        (fun q hq ↦ ⟨(tm q hq).1, (tm q hq).2.1, (tm q hq).2.2.1⟩) (A.clear hr), fun q hq ↦ ⟨K.env_mem hW (.inl (hw q (.inr (.inr (.inr hq))))), fun b hb hin ↦
          (hoff q (.inr hq)).1 ⟨b, List.mem_append_right _ hb, hin⟩⟩⟩

/-- **The return**: the call's postcondition for the caller's shared memory. `hd`, `hdf`, `hsv`: the epilogue; `hT`: `TABLE` is of the shared memory; `hk`: a `TABLES` that was
built in the memory `w` of `execute_with`'s start is there. -/
theorem ret {w : DataMem} (K : ReadyCtx cell off σs ms e c H M) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live)
    (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (hT : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hpre : EntryPre c) (hr : ReadsOff c) {st : MachineState}
    (h : Ret c σ bl eb t st) (A : PoolAt c σ t (bl ++ eb) st.data.dmem) {m : MachineData} (hd : m.dmem = st.data.dmem) (hdf : m.df = false)
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = c.m0.regs.get64 r) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 m := by
  have so := h.base.sofar
  obtain ⟨N, hv, hN⟩ := K.vocab hW hpre so hr A
  have ht := (so.table _ hpre.table.1).1
  have h0 : c.σ0.tls 0 = e.σ0.tls 0 := K.from.threads.1
  have ha : ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).Sh.At σ st.data.dmem (vocabMem (c.σ0.tls 0) (fun q ↦ M q ∨ N q) t) := by
    have hat : (readyVocab (e.σ0.tls 0) cell off σs ms).Sh.At σ st.data.dmem (vocabMem (c.σ0.tls 0) (fun q ↦ M q ∨ N q) t) := h0 ▸ vocab_iff.2 ⟨_, _, hv, fun _ ↦ Iff.rfl⟩
    refine ⟨hat, fun hb ↦ ?_, .of_state hat (hk.2.words.trans fun T hT ↦ ?_)⟩
    swap
    · obtain ⟨rfl, hw⟩ := K.words T hT
      rcases A.pool hr with ⟨P, l, hP, -, hh⟩ | ⟨I, off', line, C, -⟩
      · exact ⟨hP.ready.1.1, fun p wp h2 hp ↦ by
          have hn : PoolWords P.p P.wp c.m0.dmem := (hh.named h2).resolve_right fun hx ↦ by
            rcases K.mode with h | h
            · exact h.1 _ (.inr (.inl ⟨(poolLabel, 16), by decide +kernel, inRange_self (by decide)⟩)) hx
            · exact absurd h.1.once (hw p wp h2 hp).not_uninit
          obtain ⟨e1, e2⟩ := (hw p wp h2 hp).unique hn
          exact e1 ▸ e2 ▸ .of_ready hP.ready h2⟩
      · exact ⟨C.topo, fun p wp h2 hp ↦ absurd C.cold.once (K.up so (hw p wp h2 hp).not_uninit)⟩
    obtain ⟨k1, k2⟩ := hk.1 hb
    have e1 : gPowBlocks e.m0.dmem = gPowBlocks w := gPowBlocks_same fun i hi ↦ (k1 _ (.inl (inRange_add hi))).2
    have all : ∀ q, TablesMem w q → (M q ∨ StatByte (c.σ0.tls 0) q) ∧ st.data.dmem.get? q = w.get? q := fun q hq ↦ by
      obtain ⟨j1, j2⟩ := K.tabs q (hq.imp_right (e1 ▸ ·))
      have hx := K.ready.st.tables_mem j1
      exact ⟨hx, ((K.ready.same so hx (K.ready.tables q j1)).trans j2).trans (k1 q hq).2⟩
    have e2 : gPowBlocks st.data.dmem = gPowBlocks w := gPowBlocks_same fun i hi ↦ (all _ (.inl (inRange_add hi))).2
    exact ⟨fun q hq ↦ ⟨.inl ((all q hq).1.imp_left .inl), (all q hq).2⟩, fun b hb ↦ gPowBlocks_live hv.ready.tables (e2 ▸ hb)⟩
  refine h.shared (V := (readyVocab (e.σ0.tls 0) cell off σs ms).tabled w) K.from hla hbl hd hdf hsv ha hW hT (fun q hq ↦ ?_)
    (fun b hb ⟨q, hq, hin⟩ ↦ ?_) (K.up so)
  · rcases hq with ((hq | hq) | hq) | hq
    · exact K.mem q (.inl hq)
    · exact (hN q hq).1
    · exact K.mem q (.inr hq)
    · exact (K.from.table_of so hq).imp_left (hT q)
  · rcases hq with ((hq | hq) | hq) | hq
    · exact K.off_lv so (.inl hq) hb hin
    · exact (hN q hq).2 b hb hin
    · exact K.off_lv so (.inr hq) hb hin
    · have ha := (so.fresh b hb).2.2.1 b (List.mem_singleton_self b)
      have hn := (so.apart.2.2 b (so.live_of_lv hb)).2.1
      rcases hq with hq | ⟨g, hg, x, hx, hq⟩
      · exact not_inRange_both ha.1 hn ht.2.1 hin hq
      · exact not_inRange_both (ha.2 g hg x hx) hn (so.apart.2.2 x (table_live ht hg hx)).2.1 hin hq

/-- **The context after the pool's setup starts with the ready state too.** -/
theorem setup (K : ReadyCtx cell off σs ms e c H M) (hla : LiveApart e.σ0 e.m0.dmem) (hbl : ∀ b ∈ e.bl0, b ∈ e.σ0.live)
    (hW : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q) (S : ColdStart I c P σ σ1 off line lv t d d1) :
    ReadyCtx cell off σs ms e (coldCtx c P σ1 (coldLines line) lv t d1) H fun q ↦ (M q ∨ False) ∨ HeldNow c P σ1 (coldLines line) d1 q := by
  have so := S.before
  have C := S.cold
  have R := K.ready
  have hc : PoolCold c.σ0 (c.σ0.tls 0) cell off M c.m0.dmem := K.mode.elim (fun ⟨_, _, h3, _⟩ ↦ by
    have h := C.cold.threads 1 Nat.one_pos
    rw [so.threads.1] at h
    exact absurd h (h3 C.two)) (·.1)
  have hr1 : RtAt c.rt σ1 d1 := ⟨S.start.inv, S.start.apart, S.start.got⟩
  have hgp := R.gPow so
  -- the parts where the setup starts, and after it
  have B : ReadyBase (c.σ0.tls 0) cell off σs ms σ (c.virt d).dmem (fun q ↦ M q ∨ False) t :=
    R.later so (fun hu ↦ absurd hc.once hu) C.cold.std.1 C.cold.random fun _ ↦ False.elim
  have tab : ∀ {q}, TablesMem d q → TablesMem c.m0.dmem q := fun hq ↦ hq.imp_right fun h ↦ hgp ▸ h
  have old : ∀ {q}, (M q ∨ False) ∨ StatByte (c.σ0.tls 0) q → M q ∨ StatByte (c.σ0.tls 0) q := fun hq ↦ hq.imp_left (·.resolve_right id)
  have hWt : ∀ q, TablesMem (c.virt d).dmem q → ¬ (scratch c.m0 (c.S + segRunFrame) q ∨ SetupW (c.σ0.tls 0) c.threads q) := fun q hq h ↦
    h.elim (fun h ↦ R.stk q (R.st.tables_mem (tab hq)) (scratchRet_of_scratch h)) fun h ↦ R.tables q (tab hq) (S.writes q (.inl h))
  have hF : ∀ q, (M q ∨ False) ∨ StatByte (c.σ0.tls 0) q → ∀ b, (fun _ : ProverAsm.Model.End.HeapBlock ↦ False) b → ¬ InRange b.1 b.2 q := fun _ _ _ h ↦ h.elim
  have B1 : ReadyBase (c.σ0.tls 0) cell off σs ms σ1 d1 (fun q ↦ (M q ∨ False) ∨ HeldNow c P σ1 (coldLines line) d1 q) t :=
    B.move (m' := c.virt d1) (rt := c.rt) S.step.move hr1 hF hWt ⟨S.main.trans (congrFun so.threads.1 0).symm, fun hu ↦ absurd C.cold.once hu⟩ S.std.1 S.random
      (S.pool.held_off hr1) S.entry.table.1 fun _ ↦ .inl
  have hgp1 : gPowBlocks d1 = gPowBlocks d := B.gPow (m' := c.virt d1) S.step.move hF hWt
  have good : ∀ {q}, M q ∨ StatByte (c.σ0.tls 0) q → ¬ (σ.own q ∨ (d.get? q).isNone) := fun hq h ↦
    h.elim (R.stay so hq).2.1 (not_none (R.stay so hq).1)
  have hbuf : ∀ b ∈ gPowBlocks d, b ∈ σ.live := fun b hb ↦ (gPowBlocks_live B.tables hb).1
  have hbl' : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks d) q := fun q hq h ↦
    R.tables q (.inr (hgp ▸ h)) (S.writes q (.inr (.inr (.inr (.inr hq)))))
  have still : ∀ {q}, PoolTakes (c.σ0.tls 0) line q ∨ InRange (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) 8 q → ¬ Still (c.σ0.tls 0) d1 q := fun {q} hq hs ↦ by
    refine C.takes_still hbuf hbl' (fun ht ↦ ?_) hq (by unfold Still at hs ⊢; rwa [hgp1] at hs)
    exact hq.elim (fun h ↦ R.tables q (.inl ht) (S.writes q (.inr h))) fun h ↦ K.cellT q (by rw [R.st.cellEq]; exact h) ht
  have stillM : ∀ {q}, Still (c.σ0.tls 0) d1 q → M q ∨ StatByte (c.σ0.tls 0) q := fun hs ↦
    R.still_mem ((R.still_eq so).1 (by unfold Still at hs ⊢; rwa [hgp1] at hs))
  have hm : (coldCtx c P σ1 (coldLines line) lv t d1).σ0.tls 0 = c.σ0.tls 0 := S.main
  refine ⟨S.from K.from hla hbl hc.once, ⟨?_, fun q hq hw ↦ ?_, fun q hq ↦ ?_, fun q hq hw ↦ ?_⟩, fun q hq ↦ ?_, K.fit, K.cellT, fun q hq ↦ ?_,
    fun T hT ↦ ⟨(K.words T hT).1, fun p wp h2 hp ↦ absurd hc.once ((K.words T hT).2 p wp h2 hp).not_uninit⟩, .inl ⟨fun q hs hw ↦ ?_, fun q hq hs ↦ ?_, fun hT ↦ ?_, fun i h0 hi q hq hs ↦ ?_⟩⟩
  · rw [hm]; exact B1
  · rw [hm] at hq
    have lo : M q ∨ StatByte (c.σ0.tls 0) q → False := fun hq ↦ by
      obtain ⟨r, hr, hin⟩ := hw
      rcases List.mem_append.1 hr with hr | hr
      · exact R.objs q hq ⟨r, List.mem_append_left _ hr, hin⟩
      · exact K.off_lv so hq hr hin
    rcases hq with (hq | hq) | hq
    · exact lo (old (.inl hq))
    · obtain ⟨r, hr, hin⟩ := hw
      rcases List.mem_append.1 hr with hr | hr
      · exact S.pool.held_quiet (S.pool.objs q ⟨r, hr, hin⟩) hq
      · exact S.pool.held_quiet (S.pool.blk_quiet S.start hr hin) hq
    · exact lo (.inr hq)
  · rw [hm] at hq
    rcases hq with (hq | hq) | hq
    · exact R.stk q (old (.inl hq))
    · exact S.pool.held_stk hq
    · exact R.stk q (.inr hq)
  · have ht : TablesMem d q := hq.imp_right fun h ↦ hgp1 ▸ h
    exact (S.bytes q hw).elim (good (R.st.tables_mem (tab ht))) fun h ↦ R.tables q (tab ht) (S.writes q (.inr h))
  · rw [hm] at hq
    rcases hq with (hq | hq) | hq
    · exact K.mem q (old (.inl hq))
    · rcases heldNow_site hq with h | h
      · exact (S.bytes q h).elim (fun h ↦ .inr (K.from.source (so.free_src h))) fun h ↦ K.env_mem hW (.inl (S.writes q (.inr h)))
      · rw [S.tbs] at h
        exact K.mem q (.inl (K.worker_mem h))
    · exact K.mem q (.inr hq)
  · obtain ⟨h1, h2⟩ := K.tabs q hq
    have hx := R.st.tables_mem h1
    have hy : TablesMem d q := h1.imp_right fun h ↦ hgp.symm ▸ h
    refine ⟨hy.imp_right fun h ↦ hgp1.symm ▸ h, ?_⟩
    have k := (R.stay so hx)
    have k1 := (S.step.move.stay k.1 k.2.1 fun _ h ↦ h.elim).2.2.1 (hWt q hy)
    exact (k1.trans (R.same so hx (R.tables q h1))).trans h2
  · rw [hm] at hs
    exact (S.bytes q hw).elim (good (stillM hs)) fun h ↦ still (.inl h) hs
  · rw [hm] at hs
    exact still (.inr (by rw [← R.st.cellEq]; exact hq)) hs
  · exact (S.pool.ready.2.2.2.1 hT).2.1 1 Nat.one_pos hT
  · obtain ⟨o, ho, hin⟩ := setupStatic_obj hs
    rw [hm] at hin
    obtain ⟨hmap, hoff⟩ := C.cold.image _ (Obj.region (tb := c.σ0.tls 0) (setupObj_in C.sub ho))
    exact (S.words i h0 hi q hq).elim (hoff q hin).1 (not_none (BarFix.mapped hmap hin))

end ReadyCtx

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ReadyCtx.ret
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ReadyCtx.setup
