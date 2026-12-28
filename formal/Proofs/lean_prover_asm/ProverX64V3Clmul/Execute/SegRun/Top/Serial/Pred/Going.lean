module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `segments::run`'s serial part (x86-64): the loop's facts across a step on the function's own blocks

`Leave.Going` (what `Leave.pre_of` makes `segments::run`'s precondition of) where a step writes, frees or
moves blocks `ws` of the function's own and leaves every other safe byte alone:

- `going_of_pre`: from the precondition;
- `Going.step`: across the step.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr OffTable inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (memBytes MemHdrs MemFullAt EmptyGroupOk RowSetAt links_words
  rowSetBlocks lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (Going EntryPre rhAligned_of)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own ws : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **The loop's facts, from `segments::run`'s precondition.** -/
theorem going_of_pre
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    Going c x es bl σ tb d where
  objs := h.objs
  go := h.goOk
  prog := h.shared
  len := h.countsLen
  fp := h.fpLt
  group := fun ctrl h1 h2 ↦ by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.empty.1 ctrl h1 h2
    obtain ⟨-, -, -, -, b5⟩ := h.emptyLive ctrl h1 h2
    refine ⟨a1, a2, a3, a4, fun r hr ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact b5 r hr
    · refine a5 r (List.mem_append_left _ ?_)
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
  groupTable := h.empty.2
  aligned := h.rowsAligned

/-- **The loop's facts across a step** from the runtime at `σ`, memory `d` to `σ'`, `d'`, that leaves alone every
safe byte in none of the blocks `ws` of the function's own (`hsame`), takes memory only from what the runtime could
have, and those blocks (`hown`, `hnew`). -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Leave.Going.step (hL : Layout c)
    (g : Going c x es bl σ tb d) (hso : Sofar c σ (bl ++ own) tb d) (hD : Disjoint (bl ++ own))
    (hws : ∀ b ∈ ws, b ∈ own)
    (hsame : ∀ p, Safe c σ d p → ¬ InRegions ws p → d'.get? p = d.get? p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone ∨ InRegions ws p)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone ∨ InRegions ws p)
    (hpos : ∀ b ∈ σ'.live, 0 < b.2) : Going c x es bl σ' tb d' := by
  obtain ⟨hDb, -, hDx⟩ := LoopEntry.disjoint_append_iff.mp hD
  have hwl : ∀ b ∈ ws, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (List.mem_append_right _ (hws b hb))
  have hnwl : ∀ b ∈ σ.live, NoWrap b.1 b.2 := fun b hb ↦ (hso.apart.2.2 b hb).2.1
  -- what stays
  have hblE : ∀ q, InRegions bl q → d'.get? q = d.get? q := fun q ⟨b, hb, hq⟩ ↦ by
    have hl := hso.live_of_lv (List.mem_append_left _ hb)
    exact hsame q (hso.live_safe hl hq) fun ⟨w, hw, hin⟩ ↦
      not_inRange_of_apart' (hDx b hb w (hws w hw)) (hnwl b hl) (hnwl w (hwl w hw)) hq hin
  have hobjE : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦
    hsame q (hso.obj_safe hL hr hq) fun ⟨w, hw, hin⟩ ↦
      not_inRange_of_apart' (hso.objsLive r hr w (hwl w hw)) (hL.objs_noWrap r hr) (hnwl w (hwl w hw)) hq hin
  have hmaE := hobjE (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hraE : ∀ q, InRange c.ra 288 q → d'.get? q = d.get? q :=
    hobjE (c.ra, runBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hlaE := hobjE (c.la, 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hrdE : ∀ q, c.K.reads q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hso.ro_quiet (.inr (.inl hq))
    exact hsame q ⟨⟨h1, h2⟩, h3⟩ fun ⟨w, hw, hin⟩ ↦
      h4 (.inr ⟨w, List.mem_append_right _ (List.mem_append_right _ (hws w hw)), hin⟩)
  have hgrp : ∀ {ctrl : BitVec 64}, WordAt d (c.ma + 696#64) 8 ctrl.toNat →
      WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
        d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ (¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ InRegions ws q) :=
      fun h1 h2 q hq ↦ by
    obtain ⟨a1, a2, a3, -, a5⟩ := g.group _ h1 h2
    have hno : ¬ σ.own q := a3 q ⟨_, List.mem_singleton_self _, hq⟩
    have hm : (d.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      rw [a2 i (by simpa using hi)]
      rfl
    have hst : ¬ scratchRet c.m0 (c.S + segRunFrame) q :=
      not_inRange_of_apart' (a5 _ (List.mem_append_left _ List.mem_cons_self)) a1 hso.stack_noWrap hq
    have hwq : ¬ InRegions ws q := fun ⟨w, hw, hin⟩ ↦ not_inRange_of_apart'
      (a5 w (List.mem_append_left _ (List.mem_cons_of_mem _ (hwl w hw)))) a1 (hnwl w (hwl w hw)) hq hin
    refine ⟨hsame q ⟨⟨hno, hm⟩, hst⟩ hwq, fun ho ↦ ?_, hno, hm, hwq⟩
    rcases hown q ho with h | h | h
    · exact hno h
    · exact isSome_isNone hm h
    · exact hwq h
  have hword : ∀ o v, o + 8 ≤ 768 → (WordAt d' (c.ma + BitVec.ofNat 64 o) 8 v ↔
      WordAt d (c.ma + BitVec.ofNat 64 o) 8 v) := fun o v h ↦ by
    have hag : ∀ i < 8, d'.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
      hmaE _ (ProverX64V3Clmul.Hints.inRange_off (show o + i < 768 by omega))
    exact ⟨fun h ↦ h.of_agree fun i hi ↦ (hag i hi).symm, fun h ↦ h.of_agree hag⟩
  have hra : ∀ o i, o + i < 288 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hraE _ (ProverX64V3Clmul.Hints.inRange_off h)
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, rfl, hform⟩ := g.objs
  have hin : ∀ L : List Region, (∀ r ∈ L, r ∈ hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++
      rowSetBlocks rh ++ hk.block lanesBytes) → ∀ q, InRegions L q → d'.get? q = d.get? q :=
    fun L hL q ⟨r, hr, hq⟩ ↦ hblE q ⟨r, hL r hr, hq⟩
  obtain ⟨w1, w2⟩ := links_words hM
  have hRS' : RowSetAt d' (c.ra + 48#64) rh := by
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip WalkMem.rowBytes).length := by simp [hRS.1, WalkMem.rowBytes]; omega
    refine hin ((rh[j]'hj).outer.block 24) (fun x hx ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : x ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hx⟩
    simp [hrs]
  have hDm : Disjoint ((c.ma, memBytes) :: hm.blocks x.1) := by
    have hsub : ∀ r ∈ hm.blocks x.1, r ∈ hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++
        rowSetBlocks rh ++ hk.block lanesBytes := fun r hr ↦ by simp [hr]
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hL.objs_noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hDb.1 r (hsub r hr)
    · exact hso.objsLive (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self) r
        (hso.live_of_lv (List.mem_append_left _ (hsub r hr)))
    · refine hDb.2.sublist ?_
      simp only [List.append_assoc]
      exact List.sublist_append_left _ _
  refine
    { objs := ⟨hm, hs, ent, hc, pcs, rh, hk, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, hRS', ?_, ?_, rfl, hform⟩
      go := g.go
      prog := ?_
      len := g.len.of_agree fun i hi ↦ hra 40 i (by omega)
      fp := g.fp
      group := fun ctrl h1 h2 ↦ ?_
      groupTable := fun ctrl h1 h2 ↦ g.groupTable ctrl ((hword 696 _ (by decide)).mp h1)
        ((hword 704 _ (by decide)).mp h2)
      aligned := fun _ h' ↦ rhAligned_of hRS' (g.aligned rh hRS) h' }
  · have hG : hm.t.mask = 0 → WordAt d (c.ma + 704#64) 8 0 := fun h0 ↦ h0 ▸ w2
    refine hM.agree hDm (fun h0 ↦ ?_) (fun h0 q hq ↦ ?_) fun q hq ↦ ?_
    · obtain ⟨a1, a2, -⟩ := g.group _ w1 (hG h0)
      exact ⟨a1, a2⟩
    · obtain ⟨-, -, -, -, a5⟩ := g.group _ w1 (hG h0)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact a5 _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · have h : q ∈ hm.blocks x.1 := (hm.blocks_perm x.1).mem_iff.mpr (List.mem_append_left _ hq)
        exact a5 q (List.mem_append_left _ (List.mem_cons_of_mem _
          (hso.live_of_lv (List.mem_append_left _ (by simp [h])))))
    · rcases hq with ⟨r, hr, hq⟩ | ⟨h0, hq⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hmaE q hq
        · exact hin (hm.blocks x.1) (fun r hr ↦ by simp [hr]) q ⟨r, hr, hq⟩
      · exact (hgrp w1 (hG h0) q hq).1
  · exact hR.agree (AgreeAt.of_inRange hraE)
      (fun i hi j hj ↦ hin (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj))
      fun i hi j hj ↦ hin (hc.block 4) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · exact c.K.entries_frame d d' _ _ (hE i hi).1 hrdE
  · exact (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hin (hs.block 40)
      (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))
  · exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange hlaE)
  · refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact hlaE q hq
    · exact hin _ (fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) q hq
  · obtain ⟨ph, h1, h2⟩ := g.prog
    exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 hrdE, (hword 728 _ (by decide)).mpr h2⟩
  · have h1' := (hword 696 _ (by decide)).mp h1
    have h2' := (hword 704 _ (by decide)).mp h2
    obtain ⟨a1, a2, -, a4, a5⟩ := g.group ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, fun p ⟨r, hr, hp⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
    · rw [(hgrp h1' h2' _ (inRange_off0 (show i < 16 by simpa using hi))).1]
      exact a2 i hi
    · rw [List.mem_singleton] at hr
      subst hr
      exact (hgrp h1' h2' p hp).2.1
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · rcases hnew r hr with h | h
          · exact a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ h))
          · exact apart_of_inRange (by decide) (hpos r hr) fun q q1 q2 ↦ by
              obtain ⟨-, -, b1, b2, b3⟩ := hgrp h1' h2' q q1
              rcases h q q2 with h | h | h
              · exact b1 h
              · exact isSome_isNone b2 h
              · exact b3 h
      · exact a5 r (List.mem_append_right _ hr)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
