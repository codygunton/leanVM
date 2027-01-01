module

public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteDef
import ProverAsm.Heavy

/-!
# The pool at a cut across a step of `segments::run` (x86-64)

`PoolSite` and `AtSite` across a step between two dispatches: the scratches' lines stay, `rs` are blocks of the call that the step may give back.

- `PoolSite.needed`: what the pool needs is none of what such a step writes;
- `AtSite.step`: the carry, from what the step does to the memory and the runtime (`SiteStep`) and `Sofar` after it;
- `AtSite.write`, `AtSite.call`, `AtSite.alloc`, `AtSite.frees`, `AtSite.swapT`, `AtSite.sub`: the steps that have a `Sofar` lemma of the same name.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem TableStep tableNew)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (SiteG inRange_first linePos)
open ProverX64V3Clmul.Trace.Append (InLive not_own_of_live)
open ProverAsm.Statement.Commit.X64 (PoolReady)

@[expose] public section

/-- **What the pool needs to stay as it is**: the image's words, `WORKER_ID`, the pool's bytes, the scratches' cells. -/
def Needed [Kraken.Labels] (F : SiteG) (q : BitVec 64) : Prop :=
  ImageWord F q ∨ InRange F.cell 8 q ∨ 2 ≤ F.T ∧ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q ∨
    ∃ i < F.T, InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q

/-- **A step between two dispatches**, memory `d` to `d'`, the runtime from `σ` to `σ'`: it gives back at most the blocks `rs` of the call; it writes the
runtime's memory, unmapped bytes, the call's stack, objects and blocks, and `TABLE`; a new block was free. -/
structure SiteStep [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv rs : List Region) (d : DataMem) (σ' : RtState) (d' : DataMem) :
    Prop where
  sub : ∀ b ∈ rs, b ∈ lv
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions rs q) d d'
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions rs q
  same : SameOutside d d' fun q ↦ σ.own q ∨ (d.get? q).isNone ∨ scratchRet c.m0 (c.S + segRunFrame) q ∨ InRegions (objRegions c ++ lv) q ∨
    TableMem tb q
  live : ∀ b ∈ σ.live, b ∉ rs → b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions rs q
  threads : SameThreads σ σ'

end

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ σ' : RtState} {l : Nat → BitVec 64 × Nat} {lv lv' rs : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

/-- A quiet byte is none that the pool needs. -/
theorem PoolSite.quiet_needed (h : PoolSite c P σ l tb lv d) {q : BitVec 64} (hQ : Quiet (site c P σ l d) q) : ¬ Needed (site c P σ l d) q := by
  rintro ((hq | hq | ⟨hT, hq | hq⟩) | hq | ⟨-, hq⟩ | ⟨i, hi, hq⟩)
  · exact hQ.2.1 hq
  · exact hQ.1.it hq
  · exact hQ.2.2.2 hT hq
  · exact (hQ.1.pool hT).2 (.inl (.inr hq))
  · exact hQ.2.2.1 hq
  · exact h.quiet_pool hQ hq
  · exact hQ.1.off.2.2 i hi (.inl hq)

/-- **What the pool needs is mapped, none of the runtime's memory, off the call's stack**, and none of its objects, its blocks or `TABLE`. -/
theorem PoolSite.needed (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {q : BitVec 64} (hq : Needed (site c P σ l d) q) :
    ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ InRegions (objRegions c ++ lv) q ∧ ¬ TableMem tb q := by
  have hn : ¬ InRegions (objRegions c ++ lv) q ∧ ¬ TableMem tb q := by
    refine ⟨fun ⟨r, hr, hin⟩ ↦ ?_, fun ht ↦ h.quiet_needed (h.table q ht) hq⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact h.quiet_needed (h.objs q ⟨r, hr, hin⟩) hq
    · exact h.quiet_needed (h.blk_quiet so hr hin) hq
  have still : (site c P σ l d).Still q → ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hS ↦
    ⟨hS.off.1, hS.m, fun hs ↦ hS.stk ((stk_iff c d q).2 hs)⟩
  have pool : 2 ≤ c.threads → PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q →
      ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hT hp ↦ by
    obtain ⟨_, E⟩ := h.ctx.ex hT
    obtain ⟨h1, h2, -⟩ := h.pool_place hp
    exact ⟨h2, E.poolBytes_mapped hT hp, h1⟩
  have key : ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := by
    rcases hq with (hq | hq | ⟨hT, hq | hq⟩) | hq | ⟨hT, hq⟩ | ⟨i, hi, hq⟩
    · exact still (h.ctx.stat (.inl hq))
    · obtain rfl := BarFix.one hq
      exact ⟨h.ctx.itOff.1, h.ctx.itM, fun hs ↦ h.ctx.itStk ((stk_iff c d _).2 hs)⟩
    · exact still (h.ctx.ro hT hq)
    · exact pool hT (.inr (.inr ⟨hT, .inr hq⟩))
    · exact still (h.ctx.stat (.inr hq))
    · exact pool hT hq
    · have ht := h.ctx.tls i hi
      obtain ⟨j, hj, rfl⟩ : ∃ j < scratchCellBytes, q = scratchCell (P.tbs i) P.off + BitVec.ofNat 64 j := ⟨_, hq, (addr_of_sub' _ _).symm⟩
      exact ⟨(ht.2.2.2.1 _ hq).1, ht.1.2.2.2.2.2.2.2.2.1 j hj, h.ctx.scr.2 _ (Pool.FinishCall.inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi (.inl hq))⟩
  exact ⟨key.1, key.2.1, key.2.2, hn⟩

namespace SiteStep

/-- What the pool needs is as it was. -/
theorem needed (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {q : BitVec 64}
    (hq : Needed (site c P σ l d) q) : d'.get? q = d.get? q ∧ ¬ (σ.own q ∨ (d.get? q).isNone ∨ InRegions rs q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.needed so hq
  refine ⟨H.same q ?_, ?_⟩
  · rintro (h' | h' | h' | h' | h')
    · exact h1 h'
    · exact not_none h2 h'
    · exact h3 h'
    · exact h4 h'
    · exact h5 h'
  · rintro (h' | h' | ⟨b, hb, h'⟩)
    · exact h1 h'
    · exact not_none h2 h'
    · exact h4 ⟨b, List.mem_append_right _ (H.sub b hb), h'⟩

/-- A mapped byte that the runtime does not own, in no block given back, stays so. -/
theorem stay (H : SiteStep c σ tb lv rs d σ' d') {q : BitVec 64} (h1 : ¬ σ.own q) (h2 : (d.get? q).isSome) (h3 : ¬ InRegions rs q) :
    ¬ σ'.own q ∧ (d'.get? q).isSome :=
  ⟨fun ho ↦ (H.own q ho).elim h1 fun h ↦ h.elim (not_none h2) h3, H.kept q (fun h ↦ h.elim h1 h3) h2⟩

/-- The scratches' lines are none of the blocks given back. -/
theorem line_rs (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {i : Nat} (hi : i < c.threads) {q : BitVec 64}
    (hq : InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) : lineBlock (l i) ∈ σ.live ∧ ¬ InRegions rs q := by
  have hl := (h.ctx.tls i hi).2.1 (linePos hq)
  refine ⟨hl, fun ⟨b, hb, hin⟩ ↦ h.blks b (H.sub b hb) (.inl ⟨i, hi, ?_⟩)⟩
  exact Pool.FinishCall.live_eq so.apart (so.live_of_lv (H.sub b hb)) hl hin hq

/-- **The scratches stay.** -/
theorem tls (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) :
    TlsScratch σ' c.threads P.tbs P.off l d' := fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.ctx.tls i hi
  have cell : ∀ q, InRange (scratchCell (P.tbs i) P.off) scratchCellBytes q → d'.get? q = d.get? q ∧ ¬ (σ.own q ∨ (d.get? q).isNone ∨ InRegions rs q) :=
    fun q hq ↦ H.needed h so (.inr (.inr (.inr ⟨i, hi, hq⟩)))
  have word : ∀ q, ThreadWord P.tbs i q → ¬ InRegions rs q := fun q hq ⟨b, hb, hin⟩ ↦ h7 q (.inr hq) b (so.live_of_lv (H.sub b hb)) hin
  refine ⟨Pool.FinishCall.scratchAt_keep h1 (fun q hq ↦ (cell q hq).1) fun q hq ↦ ?_, fun hp ↦ ?_, h3, fun q hq ↦
    ⟨fun ho ↦ (cell q hq).2 (H.own q ho), (h4 q hq).2⟩, ?_, fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := H.line_rs h so hi hq
    exact (H.stay (not_own_of_live so.apart hl hq) (Pool.FinishCall.live_mapped so.apart hl hq) hr).2
  · have hp' : 0 < (lineBlock (l i)).2 := (so.apart.2.2 _ (h2 hp)).2.2.2.2.1
    refine H.live _ (h2 hp) fun hr ↦ (H.line_rs h so hi (inRange_first hp')).2 ⟨_, hr, inRange_first hp'⟩
  · rw [H.threads.1]
    exact h5
  · obtain ⟨k1, k2, k3⟩ := h6 q hq
    obtain ⟨s1, s2⟩ := H.stay k2 k1 (word q hq)
    exact ⟨s2, s1, k3⟩
  · by_cases hl : b ∈ σ.live
    · exact h7 q hq b hl hin
    · have hn := H.new b hb hl q hin
      rcases hq with hq | hq
      · exact (cell q hq).2 hn
      · exact hn.elim (h6 q hq).2.1 fun hn ↦ hn.elim (not_none (h6 q hq).1) (word q hq)

/-- The words of the pool's array are as they were. -/
theorem since (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (hT : 2 ≤ c.threads) :
    CallSince c.threads P.p P.wp rs σ l d σ' l d' := by
  have mem : ∀ q, PoolMem P.p P.wp c.threads d q → d'.get? q = d.get? q := fun q hq ↦
    (H.needed h so (.inr (.inr (.inl ⟨hT, .inl (.inl hq)⟩)))).1
  have hT59 : c.threads < 2 ^ 59 := h.ctx.T59
  have arr : ∀ i < c.threads, ∀ {o n : Nat}, o + n ≤ workerBytes → ∀ j < n,
      d'.get? (P.wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) = d.get? (P.wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) :=
    fun i hi o n hon j hj ↦ mem _ ⟨hT, .inr (.inl (by
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at h1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofLt (by omega)))⟩
  have hcg : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → wordOf d' a n = wordOf d a n :=
    fun {a n} he ↦ by
      unfold wordOf
      congr 1
      exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.1 hi)]
  have hw8 : wordOf d' (P.p + BitVec.ofNat 64 poolWorkers) 8 = wordOf d (P.p + BitVec.ofNat 64 poolWorkers) 8 := hcg fun i hi ↦ by
    have h1 : poolWorkers + 8 ≤ poolBytes := by decide
    refine mem _ ⟨hT, .inl ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofLt (by omega)
  exact
    { kept := fun q hq hm ↦ H.kept q (fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inl h')) .inr)) hm
      own := fun q hq ↦ (H.own q hq).elim (fun h' ↦ .inl (.inl h')) fun h' ↦ h'.elim (fun h' ↦ .inl (.inr (.inl h'))) .inr
      lines := fun w hw q hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩))
      threads := H.threads
      workers := hw8
      started := fun i hi hw ↦ .inl ⟨hw.of_agree fun j hj ↦ (arr i hi (o := workerOnce) (n := 4) (by decide) j hj).symm,
        congrArg (BitVec.ofNat 64) (hcg fun j hj ↦ arr i hi (o := 0) (n := 8) (by decide) j hj)⟩
      -- a worker's `WORKER_ID` is of the pool's threads' bytes, which the step needs
      ids := fun hw ↦ hw.of_same (fun _ q hq ↦ mem q ⟨hT, .inr (.inl hq)⟩) fun q ⟨i, _, hi, hx⟩ ↦ by
        rw [(h.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
        exact (H.needed h so (.inr (.inr (.inl ⟨hT, .inr (.inl ⟨i, hi, .inr hx⟩)⟩)))).1 }

/-- **The pool is ready after the step.** -/
theorem ready (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) :
    PoolReady σ' c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d' := by
  have E := h.entry so (rs := rs) (vt := addrOf Pool.FinishCall.Fix.fixVt) (fun q ⟨b, hb, hin⟩ ↦ .inl ⟨b, H.sub b hb, hin⟩) ro_fixVt
  refine poolReady_of_since E (H.since h so) H.threads (fun b hb _ hn ↦ H.live b hb hn) (H.tls h so) (fun hT ↦ ?_) fun q hq _ ↦ (H.needed h so ?_).1
  · refine (PoolIdle.of_pre (h.ctx.poolPre hT)).of_agree fun i hi ↦ ?_
    exact (H.needed h so (.inr (.inr (.inl ⟨hT, .inl (.inl ⟨hT, .inl (inRange_ofLt hi)⟩)⟩)))).1
  · rcases hq with hq | hq | hq | hq
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inr (.inl hq)
    · exact .inl (.inl (.inr (.inr hq)))

/-- **A `Still` byte in no block given back stays `Still`.** -/
theorem still (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {q : BitVec 64}
    (hq : (site c P σ l d).Still q) (hr : ¬ InRegions rs q) : (site c P σ' l d').Still q where
  m := (H.stay hq.off.1 hq.m hr).2
  off := ⟨(H.stay hq.off.1 hq.m hr).1, hq.off.2⟩
  stk := hq.stk
  it := hq.it
  pool hT := ⟨fun hm ↦ (poolMem_since (sc := ⟨P.tbs, P.off, l⟩) (m := c.virt d) hT (H.since h so hT) hm).elim (hq.pool hT).1 fun h' ↦
      (hq.pool hT).2 (.inl h'), fun hl ↦ (hq.pool hT).2 (lateMem_same H.threads hl)⟩

/-- **The dispatch's context after the step.** -/
theorem ctx (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ' lv' tb' d') :
    (site c P σ' l d').PassCtx c.rt := by
  have E := h.entry so (rs := rs) (vt := addrOf Pool.FinishCall.Fix.fixVt) (fun q ⟨b, hb, hin⟩ ↦ .inl ⟨b, H.sub b hb, hin⟩) ro_fixVt
  have word : ∀ {q}, Needed (site c P σ l d) q → d'.get? q = d.get? q := fun hq ↦ (H.needed h so hq).1
  have hn : ∀ {q}, Needed (site c P σ l d) q → ¬ InRegions rs q := fun hq hr ↦ (H.needed h so hq).2 (.inr (.inr hr))
  have hit : Needed (site c P σ l d) (site c P σ l d).it := .inl (.inr (.inl (BarFix.self _)))
  have hs := H.stay h.ctx.itOff.1 h.ctx.itM (hn hit)
  exact
    { stack := ⟨h.ctx.stack.frame, h.ctx.stack.align, h.ctx.stack.sd, h.ctx.stack.low⟩
      rtp := so'.rtPre
      scr := ⟨H.tls h so, h.ctx.scr.2⟩
      ex := fun hT ↦ ⟨addrOf Pool.FinishCall.Fix.fixVt, E.later hT (H.since h so hT) (fun b hb _ hn ↦ H.live b hb hn)
        (fun q hq ↦ word (.inl (.inr (.inr ⟨hT, .inl hq⟩)))) so'.rtPre (H.ready h so) (fun _ hq ↦ hq) h.ctx.scr.2
        (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) fun q hq ↦ by
          obtain ⟨k1, k2, k3, k4⟩ := E.vt q hq
          obtain ⟨s1, s2⟩ := H.stay k2 k1 fun ⟨b, hb, hin⟩ ↦ k4 ⟨b, List.mem_append_right _ hb, hin⟩
          refine ⟨s2, s1, k3, fun ⟨r, hr, hin⟩ ↦ k4 ⟨r, ?_, hin⟩⟩
          rw [List.append_nil] at hr
          exact List.mem_append_left _ hr⟩
      topo := TopologyAt.of_agree h.ctx.topo fun _ hi ↦ word (.inl (.inl (.inl (inRange_ofLt hi))))
      cellW := h.ctx.cellW.of_agree fun _ hi ↦ word (.inr (.inl (inRange_ofLt hi)))
      topoNw := h.ctx.topoNw
      poolNw := h.ctx.poolNw
      panicNw := h.ctx.panicNw
      tlt := h.ctx.tlt
      itM := hs.2
      itOff := ⟨hs.1, h.ctx.itOff.2⟩
      itStk := h.ctx.itStk
      stat := fun hq ↦ H.still h so (h.ctx.stat hq) (hn (hq.elim (fun hq ↦ .inl (.inl hq)) fun hq ↦ .inr (.inl hq)))
      ro := fun hT _ hq ↦ H.still h so (h.ctx.ro hT hq) (hn (.inl (.inr (.inr ⟨hT, .inl hq⟩)))) }

/-- The words that no block holds are in no new block. -/
theorem image (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {q : BitVec 64}
    (hq : ImageWord (site c P σ' l d') q) : ¬ InLive σ' q := fun ⟨b, hb, hin⟩ ↦ by
  have hq : ImageWord (site c P σ l d) q := hq
  by_cases hl : b ∈ σ.live
  · exact h.image q hq ⟨b, hl, hin⟩
  · exact (H.needed h so (.inl hq)).2 (H.new b hb hl q hin)

/-- **A block whose bytes were free or the call's is none of the pool's.** -/
theorem needs (H : SiteStep c σ tb lv rs d σ' d') (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ' lv' tb' d') {b : Region}
    (hb : b ∈ σ'.live) (hs : ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) : ¬ SiteNeeds (site c P σ' l d') b := by
  have hp : 0 < b.2 := (so'.apart.2.2 b hb).2.2.2.2.1
  -- a live block of the pool's shares no byte with `b`
  have old : ∀ {b'}, b' ∈ σ.live → SiteNeeds (site c P σ l d) b' → b ≠ b' := fun {b'} hl hn e ↦ by
    subst e
    rcases hs _ (inRange_first hp) with h1 | h1 | ⟨b', hb', hin⟩
    · exact not_own_of_live so.apart hl (inRange_first hp) h1
    · exact not_none (Pool.FinishCall.live_mapped so.apart hl (inRange_first hp)) h1
    · exact h.blks b' hb' (Pool.FinishCall.live_eq so.apart hl (so.live_of_lv hb') (inRange_first hp) hin ▸ hn)
  -- a byte of the pool's memory is not in `b`
  have pool : 2 ≤ c.threads → ∀ q, InRange b.1 b.2 q → ¬ PoolMem P.p P.wp c.threads d' q := fun hT q hin hm ↦ by
    have hN : Needed (site c P σ l d) q := by
      rcases poolMem_since (sc := ⟨P.tbs, P.off, l⟩) (m := c.virt d) hT (H.since h so hT) hm with hm | hm
      · exact .inr (.inr (.inl ⟨hT, .inl (.inl hm)⟩))
      · exact .inr (.inr (.inl ⟨hT, .inr (.inr ⟨hT, hm⟩)⟩))
    obtain ⟨k1, k2, -, k4, -⟩ := h.needed so hN
    rcases hs q hin with h1 | h1 | ⟨b', hb', h1⟩
    · exact k1 h1
    · exact not_none k2 h1
    · exact k4 ⟨b', List.mem_append_right _ hb', h1⟩
  rintro (⟨i, hi, e⟩ | ⟨hT, e | e | ⟨i, hi, ho, e⟩ | ⟨i, h0, hi, e⟩⟩)
  · have hin : InRange (lineBlock (l i)).1 (lineBlock (l i)).2 b.1 := by
      have := inRange_first hp
      rw [e] at this ⊢
      exact this
    exact old ((h.ctx.tls i hi).2.1 (linePos hin)) (.inl ⟨i, hi, rfl⟩) e
  · refine pool hT b.1 (inRange_first hp) ⟨hT, .inl ?_⟩
    have := inRange_first hp
    rw [e] at this ⊢
    exact this
  · refine pool hT b.1 (inRange_first hp) ⟨hT, .inr (.inl ?_)⟩
    have := inRange_first hp
    rw [e] at this ⊢
    exact this
  · refine pool hT (threadOf d' P.wp i + BitVec.ofNat 64 threadParker) ?_ ⟨hT, .inr (.inr ⟨i, hi, ho, inRange_first (b := (threadOf d' P.wp i + BitVec.ofNat 64 threadParker, 4)) (show 0 < 4 by decide)⟩)⟩
    rw [e]
    exact inRange_ofLt (show threadParker < threadBytes by decide)
  · have e : b = (σ.thr i, threadBytes) := by rw [e]; show (σ'.thr i, threadBytes) = _; rw [H.threads.2]
    exact old (((h.ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1) (.inr ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩) e

end SiteStep

/-- **`PoolSite` across a step between two dispatches.** `so'` is `Sofar` after it; `hlv`, `htb`: a block of
the call or of `TABLE` after the step is one of the call's or of `TABLE`'s before it, or its bytes were free or in the call's blocks. -/
theorem PoolSite.step (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv rs d σ' d') (so' : Sofar c σ' lv' tb' d')
    (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (htb : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
      ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) : PoolSite c P σ' l tb' lv' d' := by
  have hc := H.ctx h so so'
  have hr := H.ready h so
  have hi : ∀ q, ImageWord (site c P σ' l d') q → ¬ InLive σ' q := fun q hq ↦ H.image h so hq
  have still : ∀ {q}, Quiet (site c P σ l d) q → ¬ InRegions rs q → Quiet (site c P σ' l d') q := fun hQ hn ↦ ⟨H.still h so hQ.1 hn, hQ.2⟩
  have wr : ∀ {q}, InRegions rs q → InRegions lv q := fun ⟨b, hb, hin⟩ ↦ ⟨b, H.sub b hb, hin⟩
  exact
    { ctx := hc
      ready := hr
      image := hi
      objs := fun q hq ↦ still (h.objs q hq) fun hn ↦ by
        obtain ⟨b, hb, hin⟩ := wr hn
        obtain ⟨r, hr, hq⟩ := hq
        have hm := so.live_of_lv hb
        exact not_inRange_of_apart (so.objsLive r hr b hm) (hO r hr) (so.apart.2.2 b hm).2.1 hin hq
      ro := fun q ⟨r, hr, hq⟩ ↦ ⟨H.still h so (h.ro q ⟨r, hr, hq⟩).1 fun hn ↦ h.ro_given so hr hq (.inl (wr hn)), (h.ro q ⟨r, hr, hq⟩).2⟩
      blks := fun b hb ↦ H.needs h so so' (so'.live_of_lv hb) (hlv b hb)
      table := fun q hq ↦ by
        rcases htb q hq with hq | ⟨b, hb, hin, hs⟩
        · refine still (h.table q hq) fun hn ↦ ?_
          obtain ⟨b, hb, hin⟩ := wr hn
          exact (so.wOk q (.inr ⟨b, List.mem_append_right _ hb, hin⟩)).2.1 hq
        · exact quiet_live hc hr hi so' hb (H.needs h so so' hb hs) hin }

/-! ## The steps -/

/-- What the call writes itself is on its stack, in its objects or in its blocks. -/
theorem wable_or {q : BitVec 64} (hq : Wable c lv q) : scratchRet c.m0 (c.S + segRunFrame) q ∨ InRegions (objRegions c ++ lv) q :=
  hq.imp_left fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- **`AtSite` across a step**: `hw`, the frame's word `64` still has `IN_TASK`'s address. -/
theorem AtSite.step (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv rs d σ' d') (so' : Sofar c σ' lv' tb' d')
    (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat)
    (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (htb : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
      ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) : AtSite c P σ' l tb' lv' d' :=
  ⟨h.toPoolSite.step so H so' hO hlv htb, hw, h.clear.of_agree fun _ hi ↦ (H.needed h.toPoolSite so (.inl (.inr (.inl (inRange_ofLt hi))))).1⟩

/-- **The call's own writes** are such a step. -/
theorem SiteStep.of_write {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') :
    SiteStep c σ tb lv [] d σ d' where
  sub _ hb := absurd hb List.not_mem_nil
  kept q _ hm := hk q hm
  own _ ho := .inl ho
  same q hq := hso q fun hp ↦ hq (.inr (.inr ((wable_or (hW q hp)).imp_right .inl)))
  live _ hb _ := hb
  new _ hb hn := absurd hb hn
  threads := ⟨rfl, rfl⟩

/-- **`PoolSite` across the call's own writes** (`Sofar.write`'s hypotheses). -/
theorem PoolSite.write (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d') (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') : PoolSite c P σ l tb lv d' :=
  h.step so (.of_write hW hso hk) so' hO (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) fun _ hq ↦ .inl hq

/-- **`AtSite` across the call's own writes** (`Sofar.write`'s hypotheses). -/
theorem AtSite.write (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d') (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d')
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) : AtSite c P σ l tb lv d' :=
  h.step so (.of_write hW hso hk) so' hO hw (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) fun _ hq ↦ .inl hq

/-- **A call into the runtime** that hands out the blocks `nb` and takes none (`Sofar.call`'s hypotheses) is such a step. -/
theorem SiteStep.of_call {m m' : MachineData} {nb : List Region} {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c lv p) (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live) : SiteStep c σ tb lv [] m.dmem σ' m'.dmem ∧
      ∀ b ∈ nb ++ lv, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions lv q := by
  obtain ⟨hsv, -, -, hso, -, -, hthr⟩ := hpost
  have hN : ∀ b ∈ nb, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone := fun b hb q hq ↦ by
    have := ((hnb b hb).2.2 _ hq).1
    rw [addr_of_sub'] at this
    exact this.imp_right fun h ↦ h.elim id False.elim
  refine ⟨
    { sub := fun _ hb ↦ absurd hb List.not_mem_nil
      kept := fun q hq hm ↦ hsv.2 q (fun h ↦ h.elim (hq ∘ .inl) id) hm
      own := fun q ho ↦ (hgift q ho).imp_right .inl
      same := fun q hq ↦ hso q fun hp ↦ ?_
      live := fun b hb _ ↦ (hlive b).2 (.inr hb)
      new := fun b hb hn q hq ↦ (hN b (((hlive b).1 hb).resolve_right hn) q hq).imp_right .inl
      threads := hthr }, fun b hb q hq ↦ ?_⟩
  · rcases hp with hp | hp | hp | hp
    · exact hq (.inl hp)
    · exact hq (.inr (.inr (.inl (Nat.lt_of_lt_of_le (hsc q hp) (Nat.le_add_right _ _)))))
    · exact hq (.inr (.inr ((wable_or (hG q hp)).imp_right .inl)))
    · exact hq (.inr (.inl hp))
  · rcases List.mem_append.1 hb with hb | hb
    · exact (hN b hb q hq).imp_right .inl
    · exact .inr (.inr ⟨b, hb, hq⟩)

/-- **`PoolSite` across a call into the runtime** that hands out the blocks `nb` and takes none (`Sofar.call`'s hypotheses). -/
theorem PoolSite.call {m m' : MachineData} (h : PoolSite c P σ l tb lv m.dmem) (so : Sofar c σ lv tb m.dmem) {nb : List Region}
    (so' : Sofar c σ' (nb ++ lv) tb m'.dmem) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c lv p) (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live) : PoolSite c P σ' l tb (nb ++ lv) m'.dmem :=
  have H := SiteStep.of_call (tb := tb) hsc hG hpost hgift hnb hlive
  h.step so H.1 so' hO H.2 fun _ hq ↦ .inl hq

/-- **`AtSite` across a call into the runtime** that hands out the blocks `nb` and takes none (`Sofar.call`'s hypotheses). -/
theorem AtSite.call {m m' : MachineData} (h : AtSite c P σ l tb lv m.dmem) (so : Sofar c σ lv tb m.dmem) {nb : List Region}
    (so' : Sofar c σ' (nb ++ lv) tb m'.dmem) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c lv p) (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live)
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l m.dmem).it.toNat) : AtSite c P σ' l tb (nb ++ lv) m'.dmem :=
  have H := SiteStep.of_call (tb := tb) hsc hG hpost hgift hnb hlive
  h.step so H.1 so' hO hw H.2 fun _ hq ↦ .inl hq

/-- **`AtSite` after an allocation** (`Sofar.alloc`'s hypotheses): a block handed out joins the call's. -/
theorem AtSite.alloc {m m' : MachineData} (h : AtSite c P σ l tb lv m.dmem) (so : Sofar c σ lv tb m.dmem) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    {S' : Nat} (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) {q : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (ha : Allocated c.rt S' σ σ' m m' q n al Host.refuses) (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l m.dmem).it.toNat) :
    (q = 0 → Sofar c σ' lv tb m'.dmem → AtSite c P σ' l tb lv m'.dmem) ∧
      (q ≠ 0 → Sofar c σ' ((q, n) :: lv) tb m'.dmem → AtSite c P σ' l tb ((q, n) :: lv) m'.dmem) := by
  obtain ⟨hpost, hcase, -⟩ := ha
  have hgift : ∀ x, σ'.own x → σ.own x ∨ (m.dmem.get? x).isNone := fun x hx ↦
    (hpost.2.2.2.2.1 x hx).elim .inl fun h' ↦ h'.elim .inr False.elim
  refine ⟨fun h0 so' ↦ ?_, fun h0 so' ↦ ?_⟩
  · have hl := (hcase.resolve_right fun h1 ↦ h1.1 h0).2
    exact h.call so (nb := []) so' hO hsc (fun _ hg ↦ False.elim hg) hpost hgift (fun b hb ↦ absurd hb List.not_mem_nil)
      (fun x ↦ by rw [hl]; simp) hw
  · obtain ⟨-, hH, -, hl⟩ := hcase.resolve_left fun h1 ↦ h0 h1.1
    exact h.call so (nb := [(q, n)]) so' hO hsc (fun _ hg ↦ False.elim hg) hpost hgift
      (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hH) (fun x ↦ by rw [hl]; simp) hw

/-- **Giving back the blocks `bs`** of the call's own (`Sofar.frees`' hypotheses) is such a step. -/
theorem SiteStep.of_frees {bs : List Region} (hb : ∀ b ∈ bs, b ∈ lv)
    (hf : KeccakGkr.Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs []) :
    SiteStep c σ tb lv bs d σ' d' := by
  obtain ⟨hk, -, -, hso, hown, -, hthr⟩ := hf
  exact
    { sub := hb
      kept := hk
      own := hown
      same := fun q hq ↦ hso q fun hp ↦ by
        rcases hp with hp | hp | ⟨b, hb', hp⟩ | hp
        · exact hq (.inl hp)
        · exact hq (.inr (.inr (.inl (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)))))
        · exact hq (.inr (.inr (.inr (.inl ⟨b, List.mem_append_right _ (hb b hb'), hp⟩))))
        · exact hq (.inr (.inl hp))
      live := fun b hb hn ↦ (hlive b).2 (.inl ⟨hb, hn⟩)
      new := fun b hb hn ↦ absurd (((hlive b).1 hb).resolve_right List.not_mem_nil).1 hn
      threads := hthr }

/-- **`AtSite` after giving back the blocks `bs`** of the call's own (`Sofar.frees`' hypotheses). -/
theorem AtSite.frees {bs : List Region} (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ' lv' tb d')
    (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) (hb : ∀ b ∈ bs, b ∈ lv) (hlv : ∀ x ∈ lv', x ∈ lv)
    (hf : KeccakGkr.Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs [])
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) : AtSite c P σ' l tb lv' d' :=
  h.step so (.of_frees hb hf hlive) so' hO hw (fun b hb _ hq ↦ .inr (.inr ⟨b, hlv b hb, hq⟩)) fun _ hq ↦ .inl hq

/-- **A call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapT`'s hypotheses) is such a step; then where the call's blocks
after it and `TABLE`'s memory come from (`PoolSite.step`'s `hlv`, `htb`). -/
theorem SiteStep.of_swapT {bl own nb : List Region} {m m' : MachineData} {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (hstep : TableStep tb tb') (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb')) : SiteStep c σ tb (bl ++ own) bl m.dmem σ' m'.dmem ∧
      (∀ b ∈ own ++ nb, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q) ∧
      ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
        ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q := by
  obtain ⟨hsv, -, -, hso, -, -, hthr⟩ := hpost
  have hN : ∀ b ∈ nb ++ tableNew tb tb', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun b hb q hq ↦ by
    rcases hnew b hb with h1 | h1
    · exact .inr (.inr ⟨b, h1, hq⟩)
    · have := (h1.2.2 _ hq).1
      rwa [addr_of_sub'] at this
  have hL : ∀ {q}, σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q :=
    Or.imp_right (Or.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩)
  -- `TABLE`'s memory after the call is what it was, or in a block that the call built
  have hT : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ tableNew tb tb', InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with hq | ⟨g, e, b, hb, hin⟩
    · exact .inl (.inl hq)
    · cases tb with
      | none => subst e; exact .inr ⟨b, hb, hin⟩
      | some g' => exact .inl (.inr ⟨g, (hstep rfl) ▸ e, b, hb, hin⟩)
  refine ⟨
    { sub := fun b hb ↦ List.mem_append_left _ hb
      kept := hsv.2
      own := hgift
      same := fun q hq ↦ hso q fun hp ↦ ?_
      live := fun b hb hn ↦ (hswap b).2 (.inl ⟨hb, hn⟩)
      new := fun b hb hn ↦ hN b (((hswap b).1 hb).resolve_left fun h1 ↦ hn h1.1)
      threads := hthr }, fun b hb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have bad : σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → False := fun h1 ↦ by
      rcases h1 with h1 | h1 | ⟨b, hb, h1⟩
      · exact hq (.inl h1)
      · exact hq (.inr (.inl h1))
      · exact hq (.inr (.inr (.inr (.inl ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), h1⟩))))
    rcases hp with hp | hp | hp | hp
    · exact bad (.inl hp)
    · exact hq (.inr (.inr (.inl (Nat.lt_of_lt_of_le (hsc q hp) (Nat.le_add_right _ _)))))
    · rcases hG q hp with hp | hp
      · exact hq (.inr (.inr ((wable_or hp).imp_right .inl)))
      · rcases hT q hp with hp | ⟨b, hb, hin⟩
        · exact hq (.inr (.inr (.inr (.inr hp))))
        · exact bad (hN b (List.mem_append_right _ hb) q hin)
    · exact bad (.inr (.inl hp))
  · rcases List.mem_append.1 hb with hb | hb
    · exact .inr (.inr ⟨b, List.mem_append_right _ hb, hq⟩)
    · exact hL (hN b (List.mem_append_left _ hb) q hq)
  · refine (hT q hq).imp_right fun ⟨b, hb, hin⟩ ↦ ?_
    have hb := List.mem_append_right nb hb
    exact ⟨b, (hswap b).2 (.inr hb), hin, fun q hq ↦ hL (hN b hb q hq)⟩

/-- **`AtSite` across a call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapT`'s hypotheses). -/
theorem AtSite.swapT {bl own nb : List Region} {m m' : MachineData} (h : AtSite c P σ l tb (bl ++ own) m.dmem) (so : Sofar c σ (bl ++ own) tb m.dmem)
    (so' : Sofar c σ' (own ++ nb) tb' m'.dmem) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (hstep : TableStep tb tb') (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb'))
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l m.dmem).it.toNat) : AtSite c P σ' l tb' (own ++ nb) m'.dmem :=
  have H := SiteStep.of_swapT (own := own) hsc hG hstep hpost hgift hnew hswap
  h.step so H.1 so' hO hw H.2.1 H.2.2

/-- **`AtSite` for fewer blocks.** -/
theorem AtSite.sub (h : AtSite c P σ l tb lv d) (hs : ∀ b ∈ lv', b ∈ lv) : AtSite c P σ l tb lv' d :=
  { h with blks := fun b hb ↦ h.blks b (hs b hb) }

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtSite.write
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtSite.alloc
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtSite.frees
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtSite.swapT
