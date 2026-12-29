module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.MemHeld
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Going

/-!
# `segments::run`'s part a2 (x86-64): the precondition after a run on the `Mem`

`MemRan`: such a run's facts; `segRunPre_mem`: a run that changes only the `Mem` (its postcondition `MemCallPost`,
    with `n` bytes of the body's stack)
takes `segments::run`'s precondition at `x` to the one at `(x', x.2)`; the pool's state, the function's own blocks and
the frame stay.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr BlocksLive LiveSwap)
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

@[expose] public section

/-- **What a run on the `Mem` leaves**: the new objects' blocks `nb`, the precondition at `y`, the pool's state, and no byte
of the frame or of the function's own blocks `own` changed. -/
structure MemLeft [Host] (c : Ctx) (σ' : RtState) (own nb : List Region) (tb' : Option GPowHdr) (y : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (d d' : DataMem) : Prop where
  sofar : Sofar c σ' (nb ++ own) tb' d'
  pre : SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads y es nb tb' (c.virt d')
  pool : PoolAt c σ' tb' (nb ++ own) d'
  own_off : ∀ b ∈ own, b ∉ nb
  frame : ∀ p, InRange c.R 2448 p → d'.get? p = d.get? p
  own_same : ∀ p, InRegions own p → d'.get? p = d.get? p

end

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own rs : List Region} {tb tb' : Option GPowHdr} {m m' : MachineData}
  {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {hm hm' : MemHdrs} {x' : Mem GPow} {n : Nat}

/-- **A run on the `Mem`, returned** (`MemCallPost`'s facts, no error's block), from `segments::run`'s precondition,
    its stack
part of the body's: the `Mem`'s blocks `hm.blocks x.1` of the objects' `bl`, `rs` the others. -/
structure MemRan (c : Ctx) (σ σ' : RtState) (bl own rs : List Region) (tb tb' : Option GPowHdr) (hm hm' : MemHdrs)
    (x : WalkState GPow) (x' : Mem GPow) (es : List ProverAsm.Model.Trace.Emit) (n : Nat) (m m' : MachineData) : Prop where
  sofar : Sofar c σ (bl ++ own) tb m.dmem
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem)
  own_off : ∀ b ∈ own, b ∉ bl
  eq : bl = hm.blocks x.1 ++ rs
  rs_off : ∀ b ∈ rs, b ∉ hm.blocks x.1
  mem : MemHeld σ m.dmem c.ma hm x.1 tb
  stk : ∀ p, scratchRet m n p → scratchRet c.m0 (c.S + segRunFrame) p
  stk' : ∀ p, scratch m n p → scratch c.m0 (c.S + segRunFrame) p
  rt : RtPostRel c.rt n σ σ' (fun p ↦ MemW c.ma hm x.1 p ∨ False ∨ TableMem tb' p) (InRegions (hm.blocks x.1)) m m'
  gift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.blocks x.1) p
  held : MemHeld σ' m'.dmem c.ma hm' x' tb'
  tab : TableStep tb tb'
  live : LiveSwap σ σ' (hm.blocks x.1) (hm'.blocks x' ++ tableNew tb tb')
  new : ∀ b ∈ hm'.blocks x' ++ tableNew tb tb', b ∈ hm.blocks x.1 ∨
    Handed n σ σ' (InRegions (hm.blocks x.1)) m m' b.1 b.2
  hole : HoleKept m m'

namespace MemRan

variable (H : MemRan c σ σ' bl own rs tb tb' hm hm' x x' es n m m')
include H

theorem rs_live {b : Region} (hb : b ∈ rs) : b ∈ σ.live := (H.pre.live b (H.eq ▸ List.mem_append_right _ hb)).1

theorem sub {p : BitVec 64} : InRegions (hm.blocks x.1) p → InRegions bl p := fun ⟨r, hr, hin⟩ ↦
  ⟨r, H.eq ▸ List.mem_append_left _ hr, hin⟩

/-- The objects' blocks, the old for the new. -/
theorem swap : LiveSwap σ σ' bl ((hm'.blocks x' ++ rs) ++ tableNew tb tb') := fun b ↦ by
  have h1 := H.live b
  rw [H.eq]
  simp only [List.mem_append] at h1 ⊢
  by_cases hr : b ∈ rs
  · have := H.rs_live hr
    have := H.rs_off b hr
    tauto
  · tauto

/-- Each new one is an old one or handed out. -/
theorem newB : ∀ b ∈ (hm'.blocks x' ++ rs) ++ tableNew tb tb', b ∈ bl ∨
    Handed n σ σ' (InRegions bl) m m' b.1 b.2 := fun b hb ↦ by
  by_cases hr : b ∈ rs
  · exact .inl (H.eq ▸ List.mem_append_right _ hr)
  · refine (H.new b (by simp only [List.mem_append] at hb ⊢; tauto)).imp
      (fun h ↦ H.eq ▸ List.mem_append_left _ h) fun h ↦ ⟨h.1, h.2.1, fun i hi ↦ ⟨?_, (h.2.2 i hi).2⟩⟩
    exact (h.2.2 i hi).1.imp_right (Or.imp_right H.sub)

/-- A block handed out is none live before that the run did not get. -/
theorem not_handed {b : Region} (hl : b ∈ σ.live) (hn : b ∉ hm.blocks x.1) :
    ¬ Handed n σ σ' (InRegions (hm.blocks x.1)) m m' b.1 b.2 := fun h1 ↦ by
  have hla := H.sofar.apart
  have hb := hla.2.2 b hl
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_off0 hb.2.2.2.2.1
  rcases (h1.2.2 0 hb.2.2.2.2.1).1 with h2 | h2 | ⟨r, hr, h2⟩
  · exact hla.1 b hl 0 hb.2.2.2.2.1 h2
  · exact isSome_isNone (hb.1 0 hb.2.2.2.2.1) h2
  · have hrl := (H.mem.live r hr).1
    exact not_inRange_both (apart_of_ne hla.2.1 hrl hl fun e ↦ hn (e ▸ hr)) (hla.2.2 r hrl).2.1 hb.2.1 h2 hin

/-- A block of the other objects' is none of the new ones. -/
theorem rs_new {b : Region} (hb : b ∈ rs) : b ∉ hm'.blocks x' ++ tableNew tb tb' := fun hb' ↦
  (H.new b hb').elim (H.rs_off b hb) (H.not_handed (H.rs_live hb) (H.rs_off b hb))

theorem disj : ProverAsm.Statement.TranscriptTier.Disjoint ((hm'.blocks x' ++ rs) ++ tableNew tb tb') := by
  have hd2 := Merge.tableNew_disj (tb := tb) H.held.table
  have h1 := (List.pairwise_cons.mp H.held.disj.2).2
  have hold := H.pre.disj.2
  rw [H.eq] at hold
  have hrr := (List.pairwise_append.mp (List.pairwise_append.mp hold).2.1).2.1
  have hla := H.rt.2.2.1
  have hl' : ∀ b ∈ rs, b ∈ σ'.live := fun b hb ↦ (H.live b).2 (.inl ⟨H.rs_live hb, H.rs_off b hb⟩)
  refine ⟨fun r hr ↦ (hla.2.2 r ((H.swap r).2 (.inr hr))).2.1, List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨h1, hrr, fun a ha b hb ↦ ?_⟩, hd2.2, fun a ha b hb ↦ ?_⟩⟩
  · exact apart_of_ne hla.2.1 ((H.live a).2 (.inr (List.mem_append_left _ ha))) (hl' b hb) fun e ↦
      H.rs_new hb (e ▸ List.mem_append_left _ ha)
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨g, hg, hbg⟩ := of_mem_tableNew hb
      exact (H.held.offTable a (List.mem_cons_of_mem _ ha)).2 g hg b hbg
    · exact apart_of_ne hla.2.1 (hl' a ha) ((H.live b).2 (.inr (List.mem_append_right _ hb))) fun e ↦
        H.rs_new ha (e ▸ List.mem_append_right _ hb)

theorem rtB : RtPostRel c.rt n σ σ' (fun p ↦ MemW c.ma hm x.1 p ∨ False ∨ TableMem tb' p) (InRegions bl) m m' :=
  ⟨⟨H.rt.1.1, fun p hp hm ↦ H.rt.1.2 p (fun h ↦ hp (h.imp_right H.sub)) hm⟩, H.rt.2⟩

theorem giftB : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p := fun p hp ↦
  (H.gift p hp).imp_right (Or.imp_right H.sub)

theorem writes : ∀ p, MemW c.ma hm x.1 p ∨ False ∨ TableMem tb' p → Wable c (bl ++ own) p ∨ TableMem tb' p := fun p hp ↦ by
  rcases hp with ⟨r, hr, hin⟩ | hf | ht
  · refine .inl (.inr ⟨r, ?_, hin⟩)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (by simp [objRegions])
    · exact List.mem_append_right _ (List.mem_append_left _ (H.eq ▸ List.mem_append_left _ hr))
  · exact hf.elim
  · exact .inr ht

theorem after (hL : Layout c) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) :
    Sofar c σ' (own ++ (hm'.blocks x' ++ rs)) tb' m'.dmem :=
  H.sofar.swapT hL rfl (S' := n) H.stk H.stk' H.writes htb0 H.own_off H.tab H.held.table H.sofar.tabReads H.rtB
      H.giftB H.hole
    H.disj H.newB H.swap

/-- **What the run leaves of the objects** (`Back`). -/
theorem back (hL : Layout c) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) :
    Back c σ σ' bl own own (hm'.blocks x' ++ rs) tb tb' m.dmem m'.dmem where
  before := H.sofar
  after := H.after hL htb0
  kept := H.rtB.1.2
  thr := H.rt.2.2.2.2.2.2
  same p hg hsc hw ht := H.rt.2.2.2.1 p fun hR ↦ by
    rcases hR with hR | hR | (⟨r, hr, hin⟩ | hR | hR) | hR
    · exact hg.1 hR
    · exact hsc (H.stk p (scratchRet_of_scratch hR))
    · refine hw ?_
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩
      · exact ⟨r, List.mem_append_right _ (H.eq ▸ List.mem_append_left _ hr), hin⟩
    · exact hR
    · exact ht hR
    · exact isSome_isNone hg.2 hR
  gift := H.giftB
  step := H.tab
  table := H.held.table
  src b hb := (H.newB b hb).imp_right fun hh p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    exact (hh.2.2 i hi).1
  live b hb := ((H.swap b).1 hb).imp_right .inl
  disj := H.disj

/-- **A quiet byte keeps its value**, given that it does on the run's stack. -/
theorem quiet {p : BitVec 64} (hq : Merge.MemQuiet c σ tb hm x.1 m.dmem p)
    (hqs : scratch m n p → m'.dmem.get? p = m.dmem.get? p) : m'.dmem.get? p = m.dmem.get? p := by
  refine Classical.byCases hqs fun hsc ↦ H.rt.2.2.2.1 p fun hR ↦ ?_
  obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := hq
  rcases hR with hR | hR | (hR | hR | hR) | hR
  · exact h1 hR
  · exact hsc hR
  · exact h4 hR
  · exact hR
  · rcases hR with hR | ⟨g, e, y, hy, hin⟩
    · exact h5 (.inl hR)
    by_cases hs : tb.isSome
    · exact h5 (.inr ⟨g, (H.tab hs).symm.trans e, y, hy, hin⟩)
    · have hyn : y ∈ tableNew tb tb' := by
        rw [Option.not_isSome_iff_eq_none.mp hs, e]
        exact hy
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      rcases H.new y (List.mem_append_right _ hyn) with h7 | h7
      · exact h4 ⟨y, List.mem_cons_of_mem _ h7, hin⟩
      rcases (h7.2.2 i hi).1 with h6 | h6 | ⟨r, hr, h6⟩
      · exact h1 h6
      · exact isSome_isNone h2 h6
      · exact h4 ⟨r, List.mem_cons_of_mem _ hr, h6⟩
  · exact isSome_isNone h2 hR

end MemRan

/-- What the run keeps, by the regions: the `Run`, the steps' `Vec`, the frame, the blocks but the `Mem`'s. -/
theorem MemRan.keeps (H : MemRan c σ σ' bl own rs tb tb' hm hm' x x' es n m m') (hL : Layout c) (hK : Merge.KitImage c)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0)
    (hqs : ∀ p, Merge.MemQuiet c σ tb hm x.1 m.dmem p → scratch m n p → m'.dmem.get? p = m.dmem.get? p) :
    (∀ r ∈ [(c.ra, SegRun.runBytes), (c.la, 24)], ∀ p, InRange r.1 r.2 p → m'.dmem.get? p = m.dmem.get? p) ∧
    (∀ p, InRange c.R 2448 p → m'.dmem.get? p = m.dmem.get? p) ∧
    ∀ p, InRegions (rs ++ own) p → m'.dmem.get? p = m.dmem.get? p := by
  have hsoM : Sofar c σ (hm.blocks x.1 ++ (rs ++ own)) tb m.dmem := by
    rw [← List.append_assoc, ← H.eq]
    exact H.sofar
  have hq : ∀ p, Merge.MemQuiet c σ tb hm x.1 m.dmem p → m'.dmem.get? p = m.dmem.get? p := fun p hq ↦ H.quiet hq (hqs p hq)
  refine ⟨fun r hr p hp ↦ ?_, fun p hp ↦ hq p (Merge.quiet_frame hL hsoM (H.pre.env hK hal H.sofar).1 hp), fun p ⟨b,
      hb, hp⟩ ↦
    hq p (Merge.quiet_live hL hsoM hb ((List.mem_append.mp hb).elim (H.rs_off b) fun h2 h3 ↦
      H.own_off b h2 (H.eq ▸ List.mem_append_left _ h3)) hp)⟩
  have hd := H.pre.disj.2
  rw [List.cons_append, List.pairwise_cons, List.cons_append, List.pairwise_cons] at hd
  refine hq p (Merge.quiet_obj hL hsoM (r := r) ?_ (hd.2.1 r (List.mem_append_left _ hr)) hp)
  rcases List.mem_cons.mp hr with rfl | hr
  · simp [objRegions]
  · rw [List.mem_singleton.mp hr]
    simp [objRegions]

/-- **`segments::run`'s precondition after a run on the `Mem`.** `hs`, `hs'`: the run's stack is part of the body's;
`hqs`: it keeps what it finds quiet there; `hmv`: the objects' `Mem` replaced (`memSplit`). -/
theorem segRunPre_mem {d d' : DataMem} (hpre : EntryPre c) (hL : Layout c) (hK : Merge.KitImage c)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hmd : m.dmem = d) (hmd' : m'.dmem = d')
    (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hpool : PoolAt c σ tb (bl ++ own) d) (hown : ∀ b ∈ own, b ∉ bl)
    (hbl : bl = hm.blocks x.1 ++ rs) (hrs : ∀ b ∈ rs, b ∉ hm.blocks x.1) (hM : MemHeld σ d c.ma hm x.1 tb)
    (hmv : ∀ (e : DataMem) (hm' : MemHdrs) (x' : Mem GPow), MemFullAt e c.ma hm' x' →
      (∀ p, InRange c.ra SegRun.runBytes p → e.get? p = d.get? p) →
      (∀ p, InRange c.la 24 p → e.get? p = d.get? p) → (∀ p, InRegions rs p → e.get? p = d.get? p) →
      (∀ p, c.K.reads p → e.get? p = d.get? p) →
      WalkMem.ObjsAt c.K e c.ma c.ra c.la (x', x.2) es (hm'.blocks x' ++ rs))
    (hs : ∀ p, scratchRet m n p → scratchRet c.m0 (c.S + segRunFrame) p)
    (hs' : ∀ p, scratch m n p → scratch c.m0 (c.S + segRunFrame) p)
    (hqs : ∀ p, Merge.MemQuiet c σ tb hm x.1 d p → scratch m n p → d'.get? p = d.get? p)
    (hP : MemCallPost c.rt n σ c.ma hm x.1 tb x' (fun _ ↦ False) [] (fun _ _ ↦ True) m m') (hh : HoleKept m m')
    (hcnt : x'.cnt = x.1.cnt) (hcnts : CountsOk x' x.2.1) :
    ∃ σ' nb tb', MemLeft c σ' own nb tb' (x', x.2) es d d' := by
  subst hmd hmd'
  obtain ⟨-, σ', hm', tb', hrt, hkept, hgift, hheld, hts, hE, hls, hnew, htn, -⟩ := hP
  simp only [List.append_nil] at hls hnew
  have H : MemRan c σ σ' bl own rs tb tb' hm hm' x x' es n m m' := ⟨hso, h, hown, hbl, hrs, hM, hs, hs', hrt, hgift,
      hheld, hts,
    hls, fun b hb ↦ (List.mem_append.mp hb).elim (hnew b) fun h ↦ .inr (htn b h).1, hh⟩
  obtain ⟨hobj, hfr, hrsS⟩ := H.keeps hL hK hal hqs
  have hB := H.back hL htb0
  have objs := hmv m'.dmem hm' x' hheld.full (hobj _ List.mem_cons_self) (hobj _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun p ⟨b, hb, hin⟩ ↦ hrsS p ⟨b, List.mem_append_left _ hb, hin⟩) fun p hp ↦ (hB.static (reads_static h hp)).1
  have hlinks : LinksKept c.ma m.dmem m'.dmem := fun ctrl h1 h2 ↦ by
    obtain ⟨w1, w2⟩ := links_words hheld.full
    have e2 : hm'.t.mask = 0 := w2.2.symm.trans h2.2
    have e1 : ctrl = hm'.ctrl := BitVec.eq_of_toNat_eq (h1.2.symm.trans w1.2)
    obtain ⟨e3, e4⟩ := hE e2
    obtain ⟨v1, v2⟩ := links_words hM.full
    rw [e1, e4]
    exact ⟨v1, e3 ▸ v2⟩
  have hprog : ProgKept c.ma m.dmem m'.dmem := fun v hv ↦ hv.of_agree fun i hi ↦ by
    have := hkept (728 + i) (.inl ⟨by omega, by omega⟩)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hlen : WordAt m'.dmem (c.ra + 40#64) 8 c.plan.prog.size := (going_of_pre h).len.of_agree fun i hi ↦
    hobj (c.ra, SegRun.runBytes) List.mem_cons_self _ (inRange_off (show 40 + i < SegRun.runBytes by
      show _ < 288
      omega))
  have hcomm : ∀ b, b ∈ (hm'.blocks x' ++ rs) ++ own ↔ b ∈ own ++ (hm'.blocks x' ++ rs) := fun b ↦ by
    simp only [List.mem_append]
    exact or_comm
  have hpool' : PoolAt c σ' tb' (own ++ (hm'.blocks x' ++ rs)) m'.dmem :=
    hpool.swapT hL hso hB.after hs' H.writes hts H.rtB H.giftB H.newB H.swap
      (hpool.inTask.of_agree fun i hi ↦ hfr _ (inRange_off (show 64 + i < 2448 by omega))) hlinks
  refine ⟨σ', hm'.blocks x' ++ rs, tb', Merge.Sofar.congr hB.after hcomm,
    h.back hpre hL hB objs hcnts ⟨hcnt.trans h.cnts.1, h.cnts.2⟩ hlinks hprog hlen rfl h.fpLt, hpool'.sub fun b hb ↦
        (hcomm b).1 hb,
    fun b hb hb' ↦ ?_, hfr, fun p ⟨b, hb, hin⟩ ↦ hrsS p ⟨b, List.mem_append_right _ hb, hin⟩⟩
  -- a block of the function's own is none of the objects'
  have hbn := hown b hb
  have hbl' := hso.live_of_lv (List.mem_append_right bl hb)
  have hbx : b ∉ hm.blocks x.1 := fun h1 ↦ hbn (hbl ▸ List.mem_append_left _ h1)
  rcases List.mem_append.mp hb' with h1 | h1
  · exact (H.new b (List.mem_append_left _ h1)).elim hbx (H.not_handed hbl' hbx)
  · exact hbn (hbl ▸ List.mem_append_right _ h1)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
