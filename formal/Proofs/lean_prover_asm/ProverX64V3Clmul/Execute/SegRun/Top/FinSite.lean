module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWr
public import ProverX64V3Clmul.Execute.SegRun.Top.FinSofar
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove
import ProverAsm.Heavy

/-!
# The pool after `finish` (x86-64)

`FinCut.site_end`: at the end of the outputs' drops (`FinLeft`) the pool is ready for the next dispatch (`AtSite`), with the scratches' lines of
`finish`'s start. `finish` gives back blocks of the call (`rs0`), so it is no single dispatch (`RtReach`): the pool's facts come from `FinLeft` and `CallSince`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr rowSetBlocks)
open ProverX64V3Clmul.Pool.FinishCall (FinG SiteG inRange_first linePos FinKept)
open ProverX64V3Clmul.Trace.Append (Tbl InLive)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Statement.Commit.X64 (PoolReady)

@[expose] public section

/-- **The words that a dispatch reads and none writes**: the statics, `WORKER_ID` and, with two threads or more, the threads' read-only words. -/
def FixWord [Kraken.Labels] (F : SiteG) (q : BitVec 64) : Prop := Statics q ∨ InRange F.cell 8 q ∨ (2 ≤ F.T ∧ ThreadRo q)

end

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ σE : RtState} {l : Nat → BitVec 64 × Nat} {d d' : DataMem} {bl own lv' : List Region}
  {tb : Option GPowHdr} {obl : Nat → List Region} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr}
  {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat} {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat}
  {n : Nat → Nat} {hd : Nat → List Region}

namespace FinCut

variable (K : FinCut c P σ l d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd)
include K

/-! ## Bytes that `finish` does not take -/

/-- The headers that `finish` writes are quiet. -/
theorem hdr_quiet {q : BitVec 64} (hq : InRange c.la 24 q ∨ InRange (c.ra + 48#64) 192 q) : Quiet (Top.site c P σ l d) q :=
  K.site.objs q (hq.elim (fun h ↦ ⟨_, la_obj c, h⟩) fun h ↦ ⟨_, ra_obj c, rows_ra h⟩)

/-- A mapped byte that is not the runtime's, in no live block, not quiet and not `IN_TASK` is none that `finish` may take. -/
theorem not_mine {q : BitVec 64} (h1 : (d.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ InLive σ q) (h4 : ¬ Quiet (Top.site c P σ l d) q)
    (h5 : ¬ InRange (Top.site c P σ l d).it 1 q) : ¬ (finG c P σ l d obl fx z).Mine q := fun h ↦ by
  rcases K.mine h with (h | h) | (h | h | h) | ⟨b, hb, h⟩
  · exact h2 h
  · exact not_none h1 h
  · exact h4 (K.hdr_quiet (.inl h))
  · exact h5 h
  · exact h4 (K.hdr_quiet (.inr h))
  · exact h3 ⟨b, K.so.live_of_lv (K.bs_own hb), h⟩

/-- **`finish` does not write a word that a dispatch only reads.** -/
theorem fix_wrote {q : BitVec 64} (hq : FixWord (Top.site c P σ l d) q) : ¬ (finG c P σ l d obl fx z).Wrote q := by
  have hS : (Top.site c P σ l d).Still q :=
    hq.elim (fun h ↦ K.site.ctx.stat (.inl h)) fun h ↦ h.elim (fun h ↦ K.site.ctx.stat (.inr h)) fun h ↦ K.site.ctx.ro h.1 h.2
  have nl : ¬ InLive σ q :=
    hq.elim (fun h ↦ K.site.image q (.inl h)) fun h ↦ h.elim (fun h ↦ K.cell_live h) fun h ↦ K.site.image q (.inr (.inr ⟨h.1, .inl h.2⟩))
  have nq : ¬ Quiet (Top.site c P σ l d) q := fun Q ↦ hq.elim Q.2.1 fun h ↦ h.elim Q.2.2.1 fun h ↦ Q.2.2.2 h.1 h.2
  rintro (h | h | h | ⟨hT, h | h⟩ | ⟨i, hi, h⟩)
  · exact K.not_mine hS.m hS.off.1 nl nq hS.it h
  · exact hS.stk h
  · exact nl (K.pass_live h)
  · exact (hS.pool hT).1 h
  · exact (hS.pool hT).2 h
  · exact hS.off.2.2 i hi h

/-- A byte of a `SCRATCH` cell. -/
theorem cell_mine {i : Nat} (hi : i < c.threads) {q : BitVec 64} (hq : InRange (scratchCell (P.tbs i) P.off) scratchCellBytes q) :
    ¬ (finG c P σ l d obl fx z).Mine q := by
  have ht := K.site.ctx.tls i hi
  refine K.not_mine ?_ (ht.2.2.2.1 q hq).1 (fun ⟨b, hb, hin⟩ ↦ ht.2.2.2.2.2.2 q (.inl hq) b hb hin) (fun Q ↦ Q.1.off.2.2 i hi (.inl hq)) fun h ↦ ?_
  · have := ht.1.2.2.2.2.2.2.2.2.1 _ hq
    rwa [addr_of_sub'] at this
  · obtain rfl := BarFix.one h
    exact K.site.ctx.itOff.2.2 i hi (.inl hq)

/-- A byte of the pool's in no live block. -/
theorem pool_mine {q : BitVec 64} (hp : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q) (hm : (d.get? q).isSome) (nl : ¬ InLive σ q) :
    ¬ (finG c P σ l d obl fx z).Mine q :=
  K.not_mine hm (K.site.pool_place hp).2.1 nl (fun Q ↦ K.site.quiet_pool Q hp) fun h ↦ by
    obtain rfl := BarFix.one h
    exact K.site.it_pool hp

/-- A thread's own words. -/
theorem word_mine {i : Nat} (hi : i < c.threads) {q : BitVec 64} (hq : ThreadWord P.tbs i q) : ¬ (finG c P σ l d obl fx z).Mine q := by
  have ht := K.site.ctx.tls i hi
  refine K.pool_mine ?_ (ht.2.2.2.2.2.1 q hq).1 fun ⟨b, hb, hin⟩ ↦ ht.2.2.2.2.2.2 q (.inr hq) b hb hin
  rcases hq with h | ⟨h0, s, hs, h⟩
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact .inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr ⟨s, hs, h⟩⟩⟩)

/-- A read-only byte of the call. -/
theorem ro_mine {r : Region} (hr : r ∈ segRunRoRegions) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ (finG c P σ l d obl fx z).Mine q := fun h ↦ by
  have Q := K.site.ro q ⟨r, hr, hq⟩
  rcases K.mine h with (h | h) | (h | h | h) | ⟨b, hb, h⟩
  · exact Q.1.off.1 h
  · exact not_none Q.1.m h
  · exact K.ro_obj hr hq (la_obj c) h
  · exact Q.1.it h
  · exact K.ro_obj hr hq (ra_obj c) (rows_ra h)
  · exact K.ro_live hr hq ⟨b, K.so.live_of_lv (K.bs_own hb), h⟩

/-! ## The pool at the end -/

variable (L : (finG c P σ l d obl fx z).FinLeft σE d')
include L

/-- **The scratches stay.** -/
theorem tls_end : TlsScratch σE c.threads P.tbs P.off l d' := fun i hi ↦ by
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := K.site.ctx.tls i hi
  refine ⟨L.cells i hi, fun hp ↦ L.live0 _ (h2 hp) fun hr ↦ ?_, h3, fun q hq ↦ ⟨(L.off q (K.cell_mine hi hq)).2.1, (h4 q hq).2⟩, ?_, fun q hq ↦ ?_,
    fun q hq b hb hin ↦ h7 q hq b ((L.off q (hq.elim (K.cell_mine hi) (K.word_mine hi))).2.2 b hb hin) hin⟩
  · have hq := inRange_first (K.lay.la.2.2 _ (h2 hp)).2.2.2.2.1
    have key : ∀ {r : Region}, lineBlock (l i) = r → InRange r.1 r.2 (lineBlock (l i)).1 := fun e ↦ e ▸ hq
    rcases K.rs0_kinds hr with (h | h | h) | h
    · have h := key h
      exact K.obj_live (la_obj c) h ⟨_, h2 hp, hq⟩
    · have h := key h
      exact K.site.image _ (.inr (.inl h)) ⟨_, h2 hp, hq⟩
    · have h := key h
      exact K.obj_live (ra_obj c) (rows_ra h) ⟨_, h2 hp, hq⟩
    · exact K.site.blks _ (K.bs_own h) (.inl ⟨i, hi, rfl⟩)
  · rw [L.threads.1]
    exact h5
  · have h1 := L.off q (K.word_mine hi hq)
    exact ⟨h1.1, h1.2.1, (h6 q hq).2.2⟩

omit K in
/-- **A `Still` byte that stays mapped and none of the runtime's stays `Still`.** -/
theorem still_end {q : BitVec 64} (hS : (Top.site c P σ l d).Still q) (hm : (d'.get? q).isSome) (ho : ¬ σE.own q) : (Top.site c P σE l d').Still q where
  m := hm
  off := ⟨ho, hS.off.2⟩
  stk := hS.stk
  it := hS.it
  pool hT := ⟨fun h1 ↦ (poolMem_since (sc := ⟨P.tbs, P.off, l⟩) (m := c.virt d) hT (L.pool hT).1 h1).elim (hS.pool hT).1 fun h1 ↦
      (hS.pool hT).2 (.inl h1), fun h1 ↦ (hS.pool hT).2 (lateMem_same L.threads h1)⟩

omit L in
/-- The precondition of a dispatch at `finish`'s start, that may give back the regions `rs0`. -/
theorem entry_rs0 : EntryOk c.rt (c.S + segRunFrame) σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ (finG c P σ l d obl fx z).rs0
    (addrOf Pool.FinishCall.Fix.fixVt) (c.virt d) :=
  K.site.entry K.so (fun q ⟨r, hr, hin⟩ ↦ by
    rcases K.rs0_kinds hr with (rfl | rfl | rfl) | h
    · exact .inr (.inl ⟨_, la_obj c, hin⟩)
    · exact .inr (.inr hin)
    · exact .inr (.inl ⟨_, ra_obj c, rows_ra hin⟩)
    · exact .inl ⟨r, K.bs_own h, hin⟩) ro_fixVt

/-- **The pool is ready.** -/
theorem ready_end : PoolReady σE c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d' :=
  poolReady_of_since (K.entry_rs0) (fun hT ↦ (L.pool hT).1) L.threads (fun b hb _ hn ↦ L.live0 b hb hn) (K.tls_end L) (fun hT ↦ (L.pool hT).2)
    fun q hq _ ↦ L.same q (K.fix_wrote (by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inr (.inl hq)
      · exact .inl (.inr (.inr hq))))

/-- **The dispatch's context.** -/
theorem ctx_end (so' : Sofar c σE lv' tb d') : (Top.site c P σE l d').PassCtx c.rt := by
  have E := K.entry_rs0
  have h := K.site.ctx
  have word : ∀ {q}, FixWord (Top.site c P σ l d) q → d'.get? q = d.get? q := fun hq ↦ L.same _ (K.fix_wrote hq)
  have off : ∀ {q}, FixWord (Top.site c P σ l d) q → (d'.get? q).isSome ∧ ¬ σE.own q := fun hq ↦
    have h1 := L.off _ fun hm ↦ K.fix_wrote hq (.inl hm)
    ⟨h1.1, h1.2.1⟩
  have hit := L.hdrs (Top.site c P σ l d).it (.inr (.inl (BarFix.self _)))
  exact
    { stack := ⟨h.stack.frame, h.stack.align, h.stack.sd, h.stack.low⟩
      rtp := so'.rtPre
      scr := ⟨K.tls_end L, h.scr.2⟩
      ex := fun hT ↦ ⟨addrOf Pool.FinishCall.Fix.fixVt, E.later hT (L.pool hT).1 (fun b hb _ hn ↦ L.live0 b hb hn)
        (fun q hq ↦ word (.inr (.inr ⟨hT, hq⟩))) so'.rtPre (K.ready_end L) (fun _ hq ↦ hq) h.scr.2
        (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) (fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil) fun q hq ↦ by
          obtain ⟨k1, k2, k3, k4⟩ := E.vt q hq
          have h1 := L.off q fun hm ↦ hm.elim k2 fun hm ↦ hm.elim (not_none k1) fun ⟨r, hr, hin⟩ ↦ k4 ⟨r, List.mem_append_right _ hr, hin⟩
          refine ⟨h1.1, h1.2.1, k3, fun ⟨r, hr, hin⟩ ↦ k4 ⟨r, ?_, hin⟩⟩
          rw [List.append_nil] at hr
          exact List.mem_append_left _ hr⟩
      topo := TopologyAt.of_agree h.topo fun _ hi ↦ word (.inl (.inl (inRange_ofLt hi)))
      cellW := h.cellW.of_agree fun _ hi ↦ word (.inr (.inl (inRange_ofLt hi)))
      topoNw := h.topoNw
      poolNw := h.poolNw
      panicNw := h.panicNw
      tlt := h.tlt
      itM := hit.1
      itOff := ⟨hit.2.1, h.itOff.2⟩
      itStk := h.itStk
      stat := fun hq ↦ have h1 := off (hq.elim .inl fun hq ↦ .inr (.inl hq)); still_end L (h.stat hq) h1.1 h1.2
      ro := fun hT _ hq ↦ have h1 := off (.inr (.inr ⟨hT, hq⟩)); still_end L (h.ro hT hq) h1.1 h1.2 }

/-- **No word of the image is in a block.** -/
theorem image_end {q : BitVec 64} (hq : ImageWord (Top.site c P σE l d') q) : ¬ InLive σE q := by
  have hq' : ImageWord (Top.site c P σ l d) q := hq
  have key : ¬ (finG c P σ l d obl fx z).Mine q → ¬ InLive σE q := fun hm ⟨b, hb, hin⟩ ↦ K.site.image q hq' ⟨b, (L.off q hm).2.2 b hb hin, hin⟩
  rcases hq with hq | hq | ⟨hT, hq | ⟨s, hs, hq⟩⟩
  · exact key fun hm ↦ K.fix_wrote (.inl hq) (.inl hm)
  · exact (L.hdrs q (.inr (.inl hq))).2.2
  · exact key fun hm ↦ K.fix_wrote (.inr (.inr ⟨hT, hq⟩)) (.inl hm)
  · have hp : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q := .inr (.inr ⟨hT, .inr ⟨s, hs, hq⟩⟩)
    exact key (K.pool_mine hp ((K.entry_rs0).poolBytes_mapped hT hp) (K.site.image q hq'))

/-- **A block that the pool did not need, or a new one, is none that it needs.** -/
theorem needs_end {b : Region} (old : b ∈ σ.live → ¬ SiteNeeds (Top.site c P σ l d) b) (hb : 0 < b.2) : ¬ SiteNeeds (Top.site c P σE l d') b := by
  rintro (⟨i, hi, e⟩ | ⟨hT, hn⟩)
  · have e : b = lineBlock (l i) := e
    have hp : 0 < (l i).2 := linePos (e ▸ inRange_first hb)
    exact old (e ▸ (K.site.ctx.tls i hi).2.1 hp) (.inl ⟨i, hi, e⟩)
  have hpl := K.site.ready.1.2.2.2.2.2.2.1 hT
  have thr : ∀ i, 0 < i → i < c.threads → b ≠ (σ.thr i, threadBytes) := fun i h0 hi e ↦
    old (e ▸ (hpl.2.2.2 i h0 hi).1) (.inr ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, e⟩))⟩)
  rcases hn with e | e | ⟨i, hi, ho, e⟩ | ⟨i, h0, hi, e⟩
  · exact old (e ▸ hpl.1) (.inr ⟨hT, .inl e⟩)
  · exact old (e ▸ hpl.2.1) (.inr ⟨hT, .inr (.inl e)⟩)
  · rcases (L.pool hT).1.started i hi ho with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have e : b = (threadOf d P.wp i, threadBytes) := h2 ▸ e
      exact old (e ▸ (hpl.2.2.1 i hi h1).1) (.inr ⟨hT, .inr (.inr (.inl ⟨i, hi, h1, e⟩))⟩)
    · exact thr i h0 hi (h2 ▸ e)
  · refine thr i h0 hi (e.trans ?_)
    exact congrArg (fun f ↦ (f i, threadBytes)) L.threads.2

/-- **The pool after `finish`**, for the call's blocks `lv'` there, each of them an old one of the call's or new. -/
theorem site_end (hE : EnvOk c (SiteW (Top.site c P σ l d)) tb d) (so' : Sofar c σE lv' tb d') (hb : ∀ b ∈ lv', b ∈ σ.live → b ∈ bl ++ own) :
    AtSite c P σE l tb lv' d' where
  ctx := K.ctx_end L so'
  ready := K.ready_end L
  inTask := K.site.inTask.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact L.frame (64 + i) (by unfold FinKept; omega) (by omega)
  clear := L.clear
  image := fun _ hq ↦ K.image_end L hq
  objs := fun q ⟨r, hr, hq⟩ ↦ by
    have Q := K.site.objs q ⟨r, hr, hq⟩
    have h1 : (d'.get? q).isSome ∧ ¬ σE.own q := by
      by_cases hM : (finG c P σ l d obl fx z).Mine q
      · rcases K.mine hM with (h | h) | h | ⟨b, hb, h⟩
        · exact absurd h Q.1.off.1
        · exact absurd h (not_none Q.1.m)
        · exact ⟨(L.hdrs q h).1, (L.hdrs q h).2.1⟩
        · exact absurd ⟨b, K.so.live_of_lv (K.bs_own hb), h⟩ (K.obj_live hr hq)
      · exact ⟨(L.off q hM).1, (L.off q hM).2.1⟩
    exact ⟨still_end L Q.1 h1.1 h1.2, Q.2⟩
  ro := fun q ⟨r, hr, hq⟩ ↦
    have Q := K.site.ro q ⟨r, hr, hq⟩
    have h1 := L.off q (K.ro_mine hr hq)
    ⟨still_end L Q.1 h1.1 h1.2.1, Q.2⟩
  blks := fun b h ↦ K.needs_end L (fun hl ↦ K.site.blks b (hb b h hl)) (so'.apart.2.2 b (so'.live_of_lv h)).2.2.2.2.1
  table := fun q hq ↦
    have Q := K.site.table q hq
    have h1 := L.off q fun hm ↦ K.table_same hE hq (.inl hm)
    ⟨still_end L Q.1 h1.1 h1.2.1, Q.2⟩

omit K in
/-- **What the pool's next dispatch may change the call may write**, if it may write what this one could change. -/
theorem siteW_end (h : ∀ q, SiteW (Top.site c P σ l d) q → EnvW c q) : ∀ q, SiteW (Top.site c P σE l d') q → EnvW c q :=
  siteW_move L.threads (fun hT ↦ (L.pool hT).1.started) (fun i hi q hq ↦ h q (.inr (.inr ⟨i, hi, .inr hq⟩))) h

end FinCut

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.site_end
