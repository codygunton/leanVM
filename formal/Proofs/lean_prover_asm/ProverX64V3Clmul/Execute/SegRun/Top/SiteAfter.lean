module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove
public import ProverX64V3Clmul.Pool.SegRun.Dispatch
import ProverAsm.Heavy

/-!
# The pool after the segments' dispatch (x86-64)

- `PoolSite.reach`: `AtSite` at the memory that a dispatch leaves (`RtReach`), for the call's blocks and `TABLE` there. It has no lower bound on the
  number of threads, so it holds after the inline path too;
- `PoolSite.needs_reach`: a block of the call's there is none that the pool needs, if it is no scratch's line;
- `PoolSite.seg_next`: `AtSite` at `2131`, from `SegOut`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.SegRun (SegOut segJob)
open ProverX64V3Clmul.Trace.Append (InLive)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

public section

/-! ## One byte of `IN_TASK` -/

section
variable [Kraken.Labels] {F : SiteG} {rt : Runtime} {e : DataMem}

/-- A memory that differs in `IN_TASK` only is a memory of the site. -/
theorem near_it (hk : Kept F.d e) (hs : SameOutside F.d e (InRange F.it 1)) : F.Near e := ⟨hk, fun q hq ↦ hs q fun h ↦ hq (.inr (.inl h))⟩

/-- **A write of `IN_TASK`** gives the runtime and the pool nothing. -/
theorem reach_it (h : F.PassCtx rt) (hk : Kept F.d e) (hs : SameOutside F.d e (InRange F.it 1)) :
    RtReach F.T F.p F.wp F.σ F.lines F.d F.σ F.lines e where
  kept q _ hm := hk q hm
  own _ ho := .inl ho
  newLines i hi _ hq := .inr (.inr ⟨i, hi, hq⟩)
  newLive _ hb hn := absurd hb hn
  keep _ hb _ := hb
  threads := ⟨rfl, rfl⟩
  pool hT := by
    have off : ∀ {q}, PoolMem F.p F.wp F.T F.d q → e.get? q = F.d.get? q := fun hq ↦ hs _ (h.pool_clean hT hq).2.2
    refine ⟨.write hk (PoolAt.array (h.poolPre hT).pool).2 (fun q hq ↦ off ⟨hT, hq.elim (fun hq ↦ .inl ?_) fun hq ↦ .inr (.inl hq)⟩)
        fun q ⟨i, h0, hi, hx⟩ ↦ hs q (h.id_clean ⟨i, h0, hi, by rwa [(h.tls i hi).2.2.2.2.1] at hx⟩).2.2,
      (PoolIdle.of_pre (h.poolPre hT)).of_agree fun i hi ↦ off ⟨hT, .inl (inRange_ofLt hi)⟩⟩
    exact BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide)

end

/-! ## `AtSite` after a dispatch -/

variable [Host] {c : Ctx} {P : PoolPlace} {σ σ' : RtState} {l l' : Nat → BitVec 64 × Nat} {lv lv' : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {q : BitVec 64}

namespace PoolSite

/-- **A word of the image is none that a dispatch gives to a block.** -/
theorem image_notRt (h : PoolSite c P σ l tb lv d) (hq : ImageWord (site c P σ l d) q) : ¬ RtMem σ c.threads l d q := by
  have still : (site c P σ l d).Still q → ¬ RtMem σ c.threads l d q := fun hS ↦ hS.notRt
  rcases hq with hq | hq | ⟨hT, hq | ⟨s, hs, hq⟩⟩
  · exact still (h.ctx.stat (.inl hq))
  · obtain rfl := BarFix.one hq
    exact offRt_not_rtMem h.ctx.itOff h.ctx.itM
  · exact still (h.ctx.ro hT hq)
  · have hp : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q := .inr (.inr ⟨hT, .inr ⟨s, hs, hq⟩⟩)
    obtain ⟨_, E⟩ := h.ctx.ex hT
    obtain ⟨-, h2, h3, h4⟩ := h.pool_place hp
    exact offRt_not_rtMem ⟨h2, h3, fun i hi hx ↦ h4 (inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hx)⟩ (E.poolBytes_mapped hT hp)

/-- **`AtSite` at the memory `d'` that a dispatch leaves**, with the runtime at `σ'` and the scratches' lines `l'`. `hs`: the statics, `WORKER_ID` and
the words that the threads read are as before; `hw`, `hit`: the frame still has `IN_TASK`'s address, and `IN_TASK` is clear; `hb`, `htb`: the call's
blocks and `TABLE` there. -/
theorem reach (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (hr : RtReach c.threads P.p P.wp σ l d σ' l' d') (hrt : RtAt c.rt σ' d')
    (htls : TlsScratch σ' c.threads P.tbs P.off l' d')
    (hs : ∀ q, Statics q ∨ InRange P.cell 8 q ∨ (2 ≤ c.threads ∧ ThreadRo q) → d'.get? q = d.get? q)
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) (hit : WordAt d' (site c P σ l d).it 1 0)
    (hb : ∀ b ∈ lv', ¬ SiteNeeds (site c P σ' l' d') b) (htb : ∀ q, TableMem tb' q → Quiet (site c P σ' l' d') q) : AtSite c P σ' l' tb' lv' d' where
  ctx := h.ctx.move hr hrt htls hs
  ready := by
    have E := h.entry so (rs := []) (vt := addrOf Fix.fixVt) (fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil) ro_fixVt
    exact poolReady_of_since E (fun hT ↦ (hr.pool hT).1) hr.threads (fun b hb hn _ ↦ hr.keep b hb hn) htls (fun hT ↦ (hr.pool hT).2) fun q hq _ ↦ hs q (by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inr (.inl hq)
      · exact .inl (.inr (.inr hq)))
  inTask := hw
  clear := hit
  image := fun q hq' ⟨b, hb, hin⟩ ↦ by
    have hq' : ImageWord (site c P σ l d) q := hq'
    by_cases hl : b ∈ σ.live
    · exact h.image q hq' ⟨b, hl, hin⟩
    · exact h.image_notRt hq' (hr.newLive b hb hl q hin)
  objs := fun q hq' ↦ ⟨(h.objs q hq').1.move hr, (h.objs q hq').2⟩
  ro := fun q hq' ↦ ⟨(h.ro q hq').1.move hr, (h.ro q hq').2⟩
  blks := hb
  table := htb

/-- **A block after a dispatch is none that the pool needs**, if it is no scratch's line and it was none before, or was not live. -/
theorem needs_reach (h : PoolSite c P σ l tb lv d) (hr : RtReach c.threads P.p P.wp σ l d σ' l' d') {b : Region}
    (hl : ∀ i < c.threads, b ≠ lineBlock (l' i)) (old : b ∈ σ.live → ¬ SiteNeeds (site c P σ l d) b) : ¬ SiteNeeds (site c P σ' l' d') b := by
  rintro (⟨i, hi, e⟩ | ⟨hT, hn⟩)
  · exact hl i hi e
  have hpl := h.ready.1.2.2.2.2.2.2.1 hT
  have thr : ∀ i, 0 < i → i < c.threads → b ≠ (σ.thr i, threadBytes) := fun i h0 hi e ↦
    old (e ▸ (hpl.2.2.2 i h0 hi).1) (.inr ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, e⟩))⟩)
  rcases hn with e | e | ⟨i, hi, ho, e⟩ | ⟨i, h0, hi, e⟩
  · exact old (e ▸ hpl.1) (.inr ⟨hT, .inl e⟩)
  · exact old (e ▸ hpl.2.1) (.inr ⟨hT, .inr (.inl e)⟩)
  · rcases (hr.pool hT).1.started i hi ho with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · have e : b = (threadOf d P.wp i, threadBytes) := h2 ▸ e
      exact old (e ▸ (hpl.2.2.1 i hi h1).1) (.inr ⟨hT, .inr (.inr (.inl ⟨i, hi, h1, e⟩))⟩)
    · exact thr i h0 hi (h2 ▸ e)
  · refine thr i h0 hi (e.trans ?_)
    show (σ'.thr i, threadBytes) = _
    rw [hr.threads.2]

/-- **The blocks that the segments' claims kept, and the value's, are none that the pool needs** (`CellOut`): each is live there and in no scratch, and was not
live before, or was a scratch's line; the lines are as before. -/
theorem needs_new (h : PoolSite c P σ l tb lv d) (hr : RtReach c.threads P.p P.wp σ l d σ' l' d') (hrt : RtAt c.rt σ' d') {b : Region} (hl : b ∈ σ'.live)
    (hn : ∀ w < c.threads, b ∉ lineTok (l' w)) (old : b ∉ σ.live ∨ ∃ w < c.threads, b ∈ lineTok (l w)) (same : ∀ w < c.threads, l' w = l w) :
    ¬ SiteNeeds (site c P σ' l' d') b := by
  refine h.needs_reach hr (fun i hi e ↦ hn i hi (mem_lineTok.2 ⟨e, ?_⟩)) fun hb ↦ absurd hb ?_
  · have hpos : 0 < b.2 := (hrt.2.1.2.2 b hl).2.2.2.2.1
    rw [e] at hpos
    exact linePos (inRange_first hpos)
  · exact old.resolve_right fun ⟨w, hw, hx⟩ ↦ hn w hw (by rw [same w hw]; exact hx)

end PoolSite

/-- **`AtSite` at `2131`**, after the segments' dispatch or its inline path, from the pool where it started (`hwit`: the frame's word `64` has `IN_TASK`'s address): for the runtime's state and the scratches' lines that the dispatch leaves, and each list of the
call's blocks and each `TABLE` that are none of the pool's there. The rest of `SegOut.next` is with them. -/
theorem PoolSite.seg_next (h : PoolSite c P σ l tb lv d) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) (so : Sofar c σ lv tb d) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hj : (site c P σ l d).JobPreWide (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {b : BitVec 64} {st : MachineData}
    (ho : SegOut (site c P σ l d) c.rt (segJob n J Rd Wr W) End b st) :
    ∃ σ' l' d2, RtReach c.threads P.p P.wp σ l d σ' l' st.dmem ∧ SameOutside d2 st.dmem (InRange (site c P σ l d).it 1) ∧
      (∃ m e, (site c P σ l d).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End m e σ' l' ∧ Kept e d2 ∧ SameOutside e d2 (InRange P.p poolBytes)) ∧
      ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site c P σ' l' st.dmem) b) → (∀ q, TableMem tb' q → Quiet (site c P σ' l' st.dmem) q) →
        AtSite c P σ' l' tb' lv' st.dmem := by
  obtain ⟨σ', l', d2, hr, hC, N, hit, m, e, hN, hrsp, hE, hk, hs⟩ := ho.next
  have hr2 : RtReach c.threads P.p P.wp σ' l' d2 σ' l' st.dmem := reach_it hC N.kept hit
  have hr' : RtReach c.threads P.p P.wp σ l d σ' l' st.dmem := hr.trans hr2 h.ctx.live h.ctx.tls
  refine ⟨σ', l', d2, hr', hit, ⟨m, e, hN, hrsp, hE, hk, hs⟩, fun hb htb ↦ h.reach so hr' (SiteG.Near.rtAt hC N) (SiteG.Near.tls hC N) (fun q hq ↦ ?_) ?_ ho.it hb htb⟩
  · rcases hq with hq | hq | ⟨hT, hq⟩
    · exact ho.still q (h.ctx.stat (.inl hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inl hq)
    · exact ho.still q (h.ctx.stat (.inr hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inr hq)
    · exact ho.still q (h.ctx.ro hT hq) fun hw ↦ (hj.wrJ q hw).2.2.2 hT hq
  · refine hwit.of_agree fun i hi ↦ ?_
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact ho.fr _ (by omega) (.inr (by omega))

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolSite.reach
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolSite.needs_reach
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolSite.seg_next
