module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Since

/-!
# `segments::run`'s precondition after a step of its serial part (x86-64)

`Since.pre`: the function's own work that leaves the objects alone (`Since`: its stack, blocks that it took since, calls that write no more) keeps the
precondition; `SegRunPre.leaf`, `SegRunPre.malloc`: a walk's leaf, an allocation; `Since.pool`: it keeps the pool's state.

`SegRunPre.back`: from the precondition before the call and what the call leaves (`Back`), the objects at the model's next state. The parts that do
not change come from the entry (`Leave.pre_of`); the links' static empty group is a static byte of the call (`Back.static`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Hints (DlogTableAt)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre Going StatOff pre_of rhAligned_of)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own own' nb : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **The links' static empty group after the call**, apart from every live block, the call's stack, the objects and `TABLE`. -/
theorem Back.group (hB : Back c σ σ' bl own own' nb tb tb' d d')
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) (links : LinksKept c.ma d d') :
    EmptyGroupOk σ' d' c.ma (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ'.live) ++ objRegions c) ∧
      ∀ ctrl : BitVec 64, WordAt d' (c.ma + 696#64) 8 ctrl.toNat → WordAt d' (c.ma + 704#64) 8 0 → Hints.OffTable tb' [(ctrl, 16)] := by
  have st : ∀ {ctrl : BitVec 64}, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 → ∀ {q}, InRange ctrl 16 q →
      St c σ bl tb d q := fun h1 h2 _ hq ↦ group_static hB.before h h1 h2 hq
  refine ⟨fun ctrl h1 h2 ↦ ?_, fun ctrl h1 h2 r hr ↦ ?_⟩
  · obtain ⟨w1, w2⟩ := links ctrl h1 h2
    obtain ⟨a1, a2, -, a4, a5⟩ := h.empty.1 ctrl w1 w2
    have b5 := (h.emptyLive ctrl w1 w2).2.2.2.2
    refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ (hB.static (st w1 w2 (inRange_off0 (by simpa using hi)))).1,
      fun q ⟨r, hr, hin⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact (hB.static (st w1 w2 hin)).2.1.1.1
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        · by_cases hl : r ∈ σ.live
          · exact b5 r hl
          · exact apart_of_inRange (by decide) (hB.after.apart.2.2 r hr).2.2.2.2.1
              fun q q1 q2 ↦ hl ((hB.static (st w1 w2 q1)).2.2 r hr q2).1
      · refine a5 r (List.mem_append_left _ ?_)
        simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · obtain ⟨w1, w2⟩ := links ctrl h1 h2
    have ho := h.empty.2 ctrl w1 w2 r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨ho.1, fun g e b hb ↦ apart_of_inRange (Nat.succ_pos _)
      (hB.after.apart.2.2 b (table_live hB.table e hb)).2.2.2.2.1 fun q q1 q2 ↦
        (hB.static (st w1 w2 q1)).2.1.2.2.2 (.inr ⟨g, e, b, hb, q2⟩)⟩

/-- **`segments::run`'s precondition after a call that changes the objects** (`Back`): the objects at `y` with the steps `es'` (`objs`), the counts in
range and the steps' (`counts`, `cnts`), an empty links' table at the same static group (`links`), the program pointer kept (`prog`), the bytecode
counts as many as the program's ops (`len`), the streams' entries as before (`ents`), `fp` below `MAX_CELLS` (`fpLt`). -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.back (hpre : EntryPre c) (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hB : Back c σ σ' bl own own' nb tb tb' d d') {y : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}
    (objs : WalkMem.ObjsAt c.K d' c.ma c.ra c.la y es' nb) (counts : CountsOk y.1 y.2.1)
    (cnts : y.1.cnt = ProverAsm.Model.Trace.esCnt es' ∧ y.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es')
    (links : WalkMem.LinksKept c.ma d d') (prog : ProgKept c.ma d d') (len : WordAt d' (c.ra + 40#64) 8 c.plan.prog.size)
    (ents : y.2.1.entries = x.2.1.entries) (fpLt : y.2.1.fp < ProverAsm.Model.Execute.maxCells) :
    SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads y es' nb tb' (c.virt d') := by
  have so : Sofar c σ' (nb ++ own') tb' d' := Merge.Sofar.congr hB.after fun b ↦ by
    simp only [List.mem_append]
    exact or_comm
  obtain ⟨g1, g2⟩ := hB.group h links
  have hsz := congrArg Array.size ents
  simp only [ProverAsm.Model.Execute.Run.entries, Array.size_map] at hsz
  obtain ⟨hm, -, -, -, -, rh, -, hM, -, -, -, hrh, -, -, -, hf, -⟩ := objs.objs
  exact pre_of hpre hL so ⟨fun q hq ↦ (so.image q hq).2, so.dispOff.1, so.dispOff.2⟩
    { objs := objs
      go := ⟨counts, cnts, fun pc l st hl hm ↦ by
          rw [ProverAsm.Model.Segments.streamLen_congr ents]
          exact h.marks pc l st hl hm, hM.inv, Nat.le_trans h.streamsLen (Nat.le_of_eq hsz.symm), h.ins⟩
      prog := by
        obtain ⟨ph, h1, h2⟩ := h.shared
        exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 fun q hq ↦ (hB.static (reads_static h hq)).1, prog _ h2⟩
      len := len
      fp := fpLt
      group := g1
      groupTable := g2
      aligned := fun rh' h' ↦ rhAligned_of hrh (fun r hr ↦ ⟨(hf r hr).1, fun v hv ↦ ((hf r hr).2 v hv).2⟩) h' }
    (List.pairwise_append.mp hB.disj.2).1

/-! ## The function's own work -/

variable {σ0 : RtState} {d0 : DataMem} {lv xb : List Region}

/-- **A walk's leaf** of the function's own. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Since.leaf {lim : List (Nat × Nat × Nat)} (S : Since c tb lv σ0 d0 xb σ d)
    (hl : Prep.Leaf c σ (xb ++ lv) tb lim d d') : Since c tb lv σ0 d0 xb σ d' where
  step := ⟨fun q ho hm ↦ hl.kept q (S.step.kept q ho hm), fun q hq ↦ (hl.out q hq.2).trans (S.eq hq), S.step.own, S.step.live, S.step.fresh,
    S.step.threads⟩
  sofar := hl.sofar
  new := S.new
  nodup := S.nodup

/-- **The pool's state stays.** `hw`: the frame's word `64` still has `IN_TASK`'s address. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Since.pool (S : Since c tb lv σ0 d0 xb σ d) (hL : Layout c) (h0 : Sofar c σ0 lv tb d0)
    (h : PoolAt c σ0 tb lv d0) (hw : WordAt d (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) : PoolAt c σ tb (xb ++ lv) d := by
  refine h.step hL h0 (rs := [])
    { sub := fun _ hb ↦ absurd hb List.not_mem_nil
      kept := fun q hq hm ↦ S.step.kept q (hq ∘ .inl) hm
      own := fun q ho ↦ (S.step.own q ho).imp_right .inl
      same := fun q hq ↦ S.step.safe q ⟨⟨hq ∘ .inl, by
        rcases h' : d0.get? q with _ | _
        · exact absurd (by rw [h']; rfl) (hq ∘ .inr ∘ .inl)
        · rfl⟩, hq ∘ .inr ∘ .inr ∘ .inl⟩
      live := fun b hb _ ↦ S.step.live b hb
      new := fun b hb hn q hq ↦ ((S.step.fresh b hb hn).2 q hq).imp_right .inl
      threads := S.step.threads } S.sofar (fun b hb q hq ↦ ?_) (fun _ hq ↦ .inl hq) hw (.of_same fun q hq ↦ S.step.safe q (h0.mem_byte hL hq).1)
  rcases List.mem_append.mp hb with hb | hb
  · exact (S.src ⟨b, hb, hq⟩).imp_right .inl
  · exact .inr (.inr ⟨b, hb, hq⟩)

/-- **The precondition after the function's own work** that leaves the objects alone. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Since.pre (S : Since c tb lv σ0 d0 xb σ d) (hpre : EntryPre c) (hL : Layout c)
    (hlv : ∀ b, b ∈ lv ↔ b ∈ bl ++ own) (h0 : Sofar c σ0 lv tb d0)
    (h : SegRunPre c.K c.E c.rt c.S σ0 c.plan c.prog c.threads x es bl tb (c.virt d0)) :
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d) := by
  have h0' : Sofar c σ0 (bl ++ own) tb d0 := Merge.Sofar.congr h0 fun b ↦ (hlv b).symm
  have so : Sofar c σ (bl ++ (xb ++ own)) tb d := Merge.Sofar.congr S.sofar fun b ↦ by
    simp only [List.mem_append, hlv b]
    exact or_left_comm
  have hdisj := h.disj
  have obj : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → d.get? q = d0.get? q := fun r hr q hq ↦ S.eq (h0.obj_safe hL hr hq)
  have hma := obj (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hra := obj (c.ra, runBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hla := obj (c.la, 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hbl : ∀ q, InRegions bl q → d.get? q = d0.get? q := fun q ⟨b, hb, hq⟩ ↦ S.eq (h0.live_safe (h.live b hb).1 hq)
  have hrd : ∀ q, c.K.reads q → d.get? q = d0.get? q := fun q hq ↦
    have hs := reads_static h hq
    S.eq ⟨hs.1, hs.2.1⟩
  -- the links' static group
  have wma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d (c.ma + BitVec.ofNat 64 o) 8 v → WordAt d0 (c.ma + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ (hma _ (ProverX64V3Clmul.Hints.inRange_off (by show _ + i < 768; omega))).symm
  have grp : ∀ ctrl : BitVec 64, WordAt d0 (c.ma + 696#64) 8 ctrl.toNat → WordAt d0 (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
      Safe c σ0 d0 q := fun ctrl h1 h2 q hq ↦
    have hs := group_static h0' h h1 h2 hq
    ⟨hs.1, hs.2.1⟩
  have objs : WalkMem.ObjsAt c.K d c.ma c.ra c.la x es bl := by
    refine objsAt_agree h.objs ⟨fun r hr ↦ hdisj.1 r ?_, hdisj.2.sublist ?_⟩ (fun ctrl h1 h2 ↦ ?_) hma hra hla hbl hrd
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
    · obtain ⟨a1, a2, -, -, a5⟩ := h.empty.1 ctrl h1 h2
      refine ⟨a1, a2, fun r hr ↦ a5 r ?_, fun q hq ↦ S.eq (grp ctrl h1 h2 q hq)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
  obtain ⟨-, -, -, -, -, rh, -, -, -, -, -, hrh, -, -, -, hf, -⟩ := objs.objs
  refine pre_of hpre hL so ⟨fun q hq ↦ (so.image q hq).2, so.dispOff.1, so.dispOff.2⟩
    { objs := objs
      go := h.goOk
      prog := by
        obtain ⟨ph, h1, h2⟩ := h.shared
        exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 hrd, h2.of_agree fun i hi ↦
          hma _ (ProverX64V3Clmul.Hints.inRange_off (o := 728) (by show 728 + i < 768; omega))⟩
      len := h.countsLen.of_agree fun i hi ↦ hra _ (ProverX64V3Clmul.Hints.inRange_off (o := 40) (by show 40 + i < 288; omega))
      fp := h.fpLt
      group := fun ctrl h1 h2 ↦ ?_
      groupTable := fun ctrl h1 h2 ↦ h.empty.2 ctrl (wma (o := 696) (by decide) h1) (wma (o := 704) (by decide) h2)
      aligned := fun rh' h' ↦ rhAligned_of hrh (fun r hr ↦ ⟨(hf r hr).1, fun v hv ↦ ((hf r hr).2 v hv).2⟩) h' }
    (List.pairwise_append.mp hdisj.2).2.1
  have w1 := wma (o := 696) (by decide) h1
  have w2 := wma (o := 704) (by decide) h2
  obtain ⟨a1, a2, -, a4, a5⟩ := h.empty.1 ctrl w1 w2
  have b5 := (h.emptyLive ctrl w1 w2).2.2.2.2
  refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ S.eq (grp ctrl w1 w2 _ (inRange_off0 (by simpa using hi))),
    fun q ⟨r, hr, hin⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact (S.safe (grp ctrl w1 w2 q hin)).1.1
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · by_cases hl : r ∈ σ0.live
        · exact b5 r hl
        · refine apart_of_inRange (by decide) (S.step.fresh r hr hl).1 fun q q1 q2 ↦ ?_
          have hs := grp ctrl w1 w2 q q1
          exact ((S.step.fresh r hr hl).2 q q2).elim hs.1.1 (isSome_isNone hs.1.2)
    · refine a5 r (List.mem_append_left _ ?_)
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **The precondition after a walk's leaf.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.leaf {lim : List (Nat × Nat × Nat)} (hpre : EntryPre c) (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) (hlv : ∀ b, b ∈ lv ↔ b ∈ bl ++ own)
    (hso : Sofar c σ lv tb d) (hl : Prep.Leaf c σ lv tb lim d d') :
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d') :=
  ((Since.refl hso).leaf hl).pre hpre hL hlv hso h

/-- **The precondition after `malloc`** at a call leaf (RSP `R - 8`, machine `m`), and the pool's state: a block handed out joins the function's own;
a failure leaves them. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.malloc (hpre : EntryPre c) (hL : Layout c) {m m' : MachineData}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m.dmem)) (hso : Sofar c σ (bl ++ own) tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) {q : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (ha : Allocated c.rt (c.S + walkFrame) σ σ' m m' q n al Host.refuses) (hP : PoolAt c σ tb (bl ++ own) m.dmem) :
    ∃ own', ((q = 0#64 ∧ own' = own) ∨ (q ≠ 0#64 ∧ own' = (q, n) :: own)) ∧ Sofar c σ' (bl ++ own') tb m'.dmem ∧
      SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt m'.dmem) ∧
      (WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat → PoolAt c σ' tb (bl ++ own') m'.dmem) := by
  have hstep := Step.alloc hrsp ha
  rcases hso.alloc hrsp h.table.1 ha with ⟨hq, h1⟩ | ⟨hq, h1⟩
  · have S : Since c tb (bl ++ own) σ m.dmem [] σ' m'.dmem := ⟨hstep, h1, fun _ hb ↦ absurd hb List.not_mem_nil, List.nodup_nil⟩
    exact ⟨own, .inl ⟨hq, rfl⟩, h1, S.pre hpre hL (fun _ ↦ Iff.rfl) hso h, fun hw ↦ S.pool hL hso hP hw⟩
  · have hH : Handed (c.S + walkFrame) σ σ' (fun _ ↦ False) m m' q n := (ha.2.1.resolve_left fun h' ↦ hq h'.1).2.1
    have hpos : 0 < n := (h1.apart.2.2 (q, n) (h1.live_of_lv List.mem_cons_self)).2.2.2.2.1
    have S : Since c tb (bl ++ own) σ m.dmem [(q, n)] σ' m'.dmem := ⟨hstep, h1, fun b hb ↦ by
      rw [List.mem_singleton] at hb
      subst hb
      exact handed_not_live hso.apart hpos hH, List.nodup_singleton _⟩
    have hmem : ∀ b, b ∈ bl ++ (q, n) :: own ↔ b ∈ (q, n) :: (bl ++ own) := fun b ↦ by
      simp only [List.mem_append, List.mem_cons]
      exact or_left_comm
    exact ⟨(q, n) :: own, .inr ⟨hq, rfl⟩, Merge.Sofar.congr h1 hmem, S.pre hpre hL (fun _ ↦ Iff.rfl) hso h, fun hw ↦ (S.pool hL hso hP hw).sub fun b hb ↦ (hmem b).mp hb⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
