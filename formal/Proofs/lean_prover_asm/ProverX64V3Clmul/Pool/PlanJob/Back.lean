module

public import ProverX64V3Clmul.Pool.PlanJob.Site
public import ProverX64V3Clmul.Pool.PlanJob.Drain
public import ProverX64V3Clmul.Execute.ExecOnce.PostCut
public import ProverX64V3Clmul.Execute.ExecOnce.HeldStep
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from `Plan::new`'s dispatch to the steps after it (381)

`eo_disp_site` ends at the kit's `AtDoneK`; the steps from 381 on start at the cut `post` with `PAft`. `eo_post` is
the two joined:

- `pub_off`: a byte the publication or the join writes is data memory, none of the runtime's, no GOT slot's;
- `rtNow_disp`: the runtime at the dispatch's end, the function's blocks those of the head and the parts';
- `disp_keeps`: heap bytes and the hints' names' are not the dispatch's own writes;
- `EoAft`: the memory the later steps read (every slot its part, the events, the index table), a fact of bytes the
  steps keep (`eoAft_held`).

The facts are over the ghosts `g` at `tlsC`; the cut's are `postG g`, equal but at 52 and 156 (`postG_of`).
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)

@[expose] public section

/-- The function's blocks after the dispatch: the slots', the events', the table's (`bl`), the parts' (`ph`). -/
def eoBlk (hs : List (Nat × List RHint)) (g : Nat → BitVec 64) (bl : List Region) (ph : Nat → PartHdr) :
    List Region :=
  chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl ++ planBlocks ph (eoTasks hs)

/-- **The memory the steps after the dispatch read**: task `t`'s slot its part, in `ph t`, its names' bytes the
hints' names'; the events; the index table. -/
structure EoAft [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat)
    (hp : Nat → BitVec 64) (g : Nat → BitVec 64) (ph : Nat → PartHdr) (d : DataMem) : Prop where
  parts : ∀ t < eoTasks hs,
    PartAt d (g 48 + BitVec.ofNat 64 (56 * t)) (ph t) (numberTask (taskHints (eoLists nc hs) t)) ∧
      PartNamesIn (HintNames c.m0.dmem (eoLists nc hs) hp) d (ph t)
        (numberTask (taskHints (eoLists nc hs) t)).1
  ev : EventsOk c nc hs ctrl N d (g 34) hs.length
  tab : AtOk d (g 32) nc (hmFold nc hs hs.length).1

end

public section

section
variable [Kraken.Labels] {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}
  {hp : Nat → BitVec 64} {g : Nat → BitVec 64} {bl : List Region} {ph : Nat → PartHdr}

omit [Kraken.Labels] in
/-- A byte of a part's block is one of the parts' blocks'. -/
theorem part_block {t : Nat} (ht : t < eoTasks hs) {q : BitVec 64} (hq : InRegions (ph t).blocks q) :
    InRegions (planBlocks ph (eoTasks hs)) q := by
  obtain ⟨r, hr, hq⟩ := hq
  exact ⟨r, List.mem_flatMap.mpr ⟨t, List.mem_range'_1.mpr ⟨Nat.zero_le t, by omega⟩, hr⟩, hq⟩

/-- The parts stay in memory that agrees on the slots, the parts' blocks and the hints' names. -/
theorem parts_agree {d d' : DataMem} (h : EoAft c nc hs ctrl N hp g ph d)
    (hsl : ∀ q, (eoPlan c g hs.length).Slots 0 (eoTasks hs) q → d'.get? q = d.get? q)
    (hbl : ∀ q, InRegions (planBlocks ph (eoTasks hs)) q → d'.get? q = d.get? q)
    (hnm : ∀ q, HintNames c.m0.dmem (eoLists nc hs) hp q → d'.get? q = d.get? q)
    (hev : EventsOk c nc hs ctrl N d' (g 34) hs.length) (htab : AtOk d' (g 32) nc (hmFold nc hs hs.length).1) :
    EoAft c nc hs ctrl N hp g ph d' where
  parts := fun t ht ↦ part_of_agree (h.parts t ht).1 (h.parts t ht).2
    (fun q hq ↦ hsl q (slot_in (e := eoPlan c g hs.length) (Nat.zero_le t) ht hq))
    (fun q hq ↦ hbl q (part_block ht hq)) hnm
  ev := hev
  tab := htab

/-- **`EoAft` reads only bytes the steps keep.** -/
theorem eoAft_held (hT : TabBlk nc g bl) (hH : EoHints c nc hs ctrl N hp) :
    HeldM c (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph) := fun d d' hag h ↦ by
  have inB : ∀ b ∈ eoBlk hs g bl ph, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q :=
    fun b hb q hq ↦ hag q (.inl ⟨b, hb, hq⟩)
  refine parts_agree h (fun q hq ↦ ?_) (fun q ⟨b, hb, hq⟩ ↦ inB b (List.mem_append_right _ hb) q hq)
    (fun q hq ↦ hag q (.inr (hintReads_area hH (.inr hq)))) ?_ ?_
  · obtain ⟨hb, hin⟩ := eo_slot_block (L := evBlk hs.length g) (L' := bl) hq
    exact inB _ (List.mem_append_left _ hb) q hin
  · by_cases h0 : hs.length = 0
    · exact fun i hi ↦ absurd hi (by omega)
    · exact h.ev.of_agree fun j hj ↦ inB _ (List.mem_append_left _ (mem_evBlk h0)) _ (DispKit.inRange_of_lt _ hj)
  · rcases hT with ⟨h0, -⟩ | ⟨-, hbl⟩
    · exact fun pc hpc ↦ absurd hpc (by omega)
    · exact h.tab.of_agree fun j hj ↦ inB (g 32, 4 * nc) (List.mem_append_left _ (List.mem_append_right _
        (by rw [hbl]; exact List.mem_singleton_self _))) _ (DispKit.inRange_of_lt _ hj)

/-- **The first part's names' capacity** is below `2^63` (`Steps7`'s `hcap`). -/
theorem EoAft.cap {d : DataMem} (h : EoAft c nc hs ctrl N hp g ph d) (h0 : eoTasks hs ≠ 0) :
    ∃ cap : Nat, WordAt d (g 48) 8 cap ∧ cap < 2 ^ 63 := by
  have hp0 := (h.parts 0 (Nat.pos_of_ne_zero h0)).1
  have hw := hp0.1.1
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
  exact ⟨_, hw, by have := hp0.2.1; omega⟩

end

/-! ## The kit's writes -/

section
variable [Host] {c : Call} {X : DispPool} {σc σ' : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
  {q : BitVec 64}

/-- A byte the dispatch itself writes is one the publication may. -/
theorem dispW_pub (h : DispW eoK (eoCtx c X) d0 q) : PubSet eoK (eoCtx c X) d0 q := by
  have hall : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 2912 := by decide
  rcases h with h | h | ⟨s, hs, h⟩ | h | h
  · exact .inl h
  · refine .inr (.inl ?_)
    show InRange (eoCtx c X).base 2912 q
    unfold InRange at h ⊢
    omega
  · obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange h
    have := hall s hs
    rw [DispKit.add_add_ofNat]
    exact .inr (.inl (DispKit.inRange_of_lt _ (show s.1 + i < 2912 by omega)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A byte the publication or the join writes**: on the kit's stack or shared; data memory; none of the runtime's
after the call; no GOT slot's. -/
theorem pub_off (hI : HeadInv eoK (eoCtx c X) σc lines d0) (hq : PubSet eoK (eoCtx c X) d0 q) :
    (eoK.Stk (eoCtx c X) q ∨ X.Shared lines d0.dmem q) ∧ (d0.dmem.get? q).isSome ∧ GotApart q 1 ∧
      ∀ m : MachineData, Kept d0.dmem m.dmem →
        (∀ p, σ'.own p → σc.own p ∨ (m.dmem.get? p).isNone ∨
          ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) → ¬ σ'.own q := by
  have hsh : (q = X.it ∨ (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d0.dmem q)) →
      X.Shared lines d0.dmem q ∧ ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
      ∀ i < X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h0 ↦
    have hfx : X.Fixed d0.dmem q :=
      h0.elim (fun h ↦ .inr (.inl (by rw [h]; exact DispKit.inRange_self _))) .inl
    have hs := DispPool.shared_of_fixed (lines := lines) hfx
    ⟨hs, (hI.own q hs).1, hI.got h0, hI.mapped q hs, fun i hi hl ↦ hI.linesApart i hi q hl hfx⟩
  have hst : eoK.Stk (eoCtx c X) q → ¬ σc.own q ∧ GotApart q 1 ∧ (d0.dmem.get? q).isSome ∧
      ∀ i < X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦
    ⟨hI.stkOwn q h, fun l hl i hi hin ↦ by
      obtain ⟨j, hj, he⟩ := DispKit.eq_add_of_inRange hin
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at he
      exact hI.stkGot l hl i hi (he ▸ h),
      hI.stkMapped q h, fun i hi hl ↦ hI.stackX q h (.inl (.inr (.inr ⟨i, hi, hl⟩)))⟩
  have key : (eoK.Stk (eoCtx c X) q ∨ X.Shared lines d0.dmem q) ∧ ¬ σc.own q ∧ GotApart q 1 ∧
      (d0.dmem.get? q).isSome ∧ ∀ i < X.T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
    rcases hq with rfl | h | h | h
    · have h := hsh (.inl rfl)
      exact ⟨.inr h.1, h.2⟩
    · have h := hI.fr.frame_stk h
      exact ⟨.inl h, hst h⟩
    · have h := hsh (.inr h)
      exact ⟨.inr h.1, h.2⟩
    · have h := (hI.fr.out_stack h).1
      exact ⟨.inl h, hst h⟩
  obtain ⟨h0, ho, hg, hm, hl⟩ := key
  refine ⟨h0, hm, hg, fun m hk hown h' ↦ ?_⟩
  rcases hown q h' with h1 | h1 | ⟨i, hi, h1⟩
  · exact ho h1
  · exact DispKit.not_isNone_of_isSome hm (DispKit.isNone_of_kept hk h1)
  · exact hl i hi h1

/-- **Heap bytes and the hints' names'** are not the dispatch's own writes. -/
theorem disp_keeps (he : Entry c) {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}
    {hp : Nat → BitVec 64} (hH : EoHints c nc hs ctrl N hp) (hI : HeadInv eoK (eoCtx c X) σc lines d0)
    (hoff : EoPlanOff c X lines (eoLists nc hs) hp d0.dmem)
    (hq : c.fr.Heapish q ∨ HintNames c.m0.dmem (eoLists nc hs) hp q) : ¬ DispW eoK (eoCtx c X) d0 q := fun hw ↦ by
  have hS : 8 ≤ c.S := hI.fr.S8
  rcases hq with hh | hn
  · rcases (pub_off (σ' := σc) hI (dispW_pub hw)).1 with h | h
    · exact he.ok.not_scratchRet_of_heapish hh (eo_stk he hS h)
    · exact hoff.heap q h hh
  · rcases (pub_off (σ' := σc) hI (dispW_pub hw)).1 with h | h
    · obtain ⟨a, n, ha, hin⟩ := hintReads_area hH (.inr hn)
      exact area_stk he ha hin (eo_stk he hS h)
    · exact (hoff.ro q (.inl (.inr hn))).1 h

end

/-! ## The runtime and the memory at the dispatch's end -/

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat} {tb : BitVec 64} {X : DispPool} {g : Nat → BitVec 64} {st st' : MachineState}
  {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bl : List Region} {hp : Nat → BitVec 64}

/-- **The dispatch's end**: the runtime with the function's blocks and the parts', and the memory the later steps
read. -/
theorem rtNow_disp (he : Entry c) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hrt : c.fr.RtNow σc (chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl) st.data) (hT : TabBlk nc g bl)
    (hI : HeadInv eoK (eoCtx c X) σc lines st.data) (hH : EoHints c nc hs ctrl N hp) (hro : EoPlanRo c)
    (he2 : Entry2 c nc hs ctrl N) (hoff : EoPlanOff c X lines (eoLists nc hs) hp st.data.dmem)
    (h : AtDoneK eoK k (eoCtx c X) σc lines ((eoPlan c g hs.length).Slots 0 (eoTasks hs))
      (PlanVal (HintNames c.m0.dmem (eoLists nc hs) hp) (eoPlan c g hs.length) (eoLists nc hs) (eoTasks hs))
      st.data σ' lines' st') :
    ∃ ph, c.fr.RtNow σ' (eoBlk hs g bl ph) st'.data ∧ EoAft c nc hs ctrl N hp g ph st'.data.dmem := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hh := planHead_tls he he2 hA hI hrt hH hro hoff
  have hS : 8 ≤ c.S := hI.fr.S8
  obtain ⟨m, m', hV, hback, hE⟩ := h.eff
  obtain ⟨hlines, hhole, -, ph, hpart, hlive, hhand, -⟩ := hV
  obtain ⟨hrt', htls', -, -, hown, -⟩ := hE.step
  rw [hlines] at htls'
  have hPub : ∀ q, PubSet eoK (eoCtx c X) st.data q → (st.data.dmem.get? q).isSome ∧ GotApart q 1 ∧ ¬ σ'.own q :=
    fun q hq ↦ by
      obtain ⟨-, h1, h2, h3⟩ := pub_off (σ' := σ') hI hq
      exact ⟨h1, h2, h3 m hE.k1 hown⟩
  have hrtd : RtAt c.rt σ' st'.data.dmem :=
    ProverX64V3Clmul.Runtime.RtAt.of_same hrt' hE.k3 hE.s3 (fun q hq ↦ (hPub q hq).2.2)
      fun l hl i hi hq ↦ (hPub _ hq).2.1 l hl i hi (DispKit.inRange_self _)
  -- what the call could take is heap at the entry
  have hunm : ∀ p, (m.dmem.get? p).isNone → c.fr.Heapish p := fun p hp ↦
    .inr (DispKit.isNone_of_kept hA.kept (DispKit.isNone_of_kept hE.k1 hp))
  have hheapP : ∀ b ∈ planBlocks ph (eoTasks hs), ∀ i < b.2, c.fr.Heapish (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ by
      rcases ((hhand b hb).2.2 i hi).1 with h1 | h1 | h1
      · exact hrt.own _ h1
      · exact hunm _ h1
      · exact h1.elim
  have hrtNow : c.fr.RtNow σ' (eoBlk hs g bl ph) st'.data :=
    { at' := hrtd
      own := fun p hp ↦ by
        rcases hown p hp with h1 | h1 | ⟨i, hi, h1⟩
        · exact hrt.own p h1
        · exact hunm p h1
        · -- an old line is still a live block: none of the runtime's
          exfalso
          obtain ⟨j, hj, rfl⟩ := DispKit.eq_add_of_inRange h1
          have hpos : 0 < (lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            unfold lineBlock at hj
            rw [h0] at hj
            simp at hj
          exact hrt'.2.1.1 _ ((htls' i hi).2.1 hpos) j hj hp
      live := fun b ↦ (hlive b).trans ((or_congr_left (hrt.live b)).trans
        (or_right_comm.trans (or_congr_left List.mem_append.symm)))
      handed := fun b hb ↦ by
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨h1, h2, h3⟩ := hrt.handed b hb
          exact ⟨fun i hi ↦ h.same.1 _ (h1 i hi), h2, fun i hi ↦ ⟨(h3 i hi).1,
            hrt'.2.1.1 b ((hlive b).2 (.inl ((hrt.live b).2 (.inl hb)))) i hi, (h3 i hi).2.2⟩⟩
        · obtain ⟨h1, h2, h3⟩ := hhand b hb
          exact ⟨fun i hi ↦ hE.k3 _ (h1 i hi), h2, fun i hi ↦ ⟨(hheapP b hb i hi).elim .inl fun h' ↦ .inr (.inl h'),
            (h3 i hi).2.1,
            he.ok.not_scratchRet_of_heapish (hheapP b hb i hi)⟩⟩
      hole := hrt.hole.trans ((HoleKept.of_sameOutside hE.s1 fun p hp ↦ (hPub p hp).1).trans
        (hhole.trans (HoleKept.of_sameOutside hE.s3 fun p hp ↦ hE.k2 _ (hE.k1 _ (hPub p hp).1)))) }
  -- the bytes of the head's blocks but the slots: kept
  have hkeep : ∀ b ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl, ∀ q, InRange b.1 b.2 q →
      ¬ (eoPlan c g hs.length).Slots 0 (eoTasks hs) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun b hb q hq hns ↦ by
      obtain ⟨h1, -, h3, -, -⟩ := block_off he hS hrt hoff hb hq
      obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange hq
      refine h.same.2 _ fun hc ↦ ?_
      rcases hc with hc | hc | hc | hc | ⟨j, hj, hc⟩
      · exact disp_keeps he hH hI hoff (.inl (hrt.heapish hb i hi)) hc
      · exact hns hc
      · exact h1 hc
      · exact DispKit.not_isNone_of_isSome ((hrt.handed b hb).1 i hi) hc
      · exact h3 (.inl (.inr (.inr ⟨j, hj, hc⟩)))
  have hev : EventsOk c nc hs ctrl N st'.data.dmem (g 34) hs.length := by
    by_cases h0 : hs.length = 0
    · exact fun i hi ↦ absurd hi (by omega)
    · refine hP.ev.of_agree fun j hj ↦ hkeep _ (mem_evBlk h0) _ (DispKit.inRange_of_lt _ hj) fun hs' ↦ ?_
      exact (hh.slotsApart _ hs').1 (.inl (DispKit.inRange_of_lt _ hj))
  have htab : AtOk st'.data.dmem (g 32) nc (hmFold nc hs hs.length).1 := by
    rcases hT with ⟨h0, -⟩ | ⟨h0, hbl⟩
    · exact fun pc hpc ↦ absurd hpc (by omega)
    · have hb : (g 32, 4 * nc) ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl :=
        List.mem_append_right _ (by rw [hbl]; exact List.mem_singleton_self _)
      refine hP.at'.of_agree fun j hj ↦ hkeep _ hb _ (DispKit.inRange_of_lt _ hj) fun hs' ↦ ?_
      obtain ⟨hcb, hin⟩ := eo_slot_block (L := evBlk hs.length g) (L' := bl) hs'
      have hT0 : eoTasks hs ≠ 0 := fun h1 ↦ by
        rw [h1] at hin
        exact absurd hin (Nat.not_lt_zero _)
      exact not_both_of_apart (hP.chTab hT0 h0) (hrt.handed _ hcb).2.1 (hrt.handed _ hb).2.1 hin
        (DispKit.inRange_of_lt _ hj)
  refine ⟨ph, hrtNow, parts_agree (d := m'.dmem) (d' := st'.data.dmem) ⟨hpart, ?_, ?_⟩ (fun q hq ↦ ?_)
    (fun q ⟨b, hb, hq⟩ ↦ ?_) (fun q hq ↦ hback q (disp_keeps he hH hI hoff (.inr hq))) hev htab⟩
  · -- the events at the call's return, from the end's
    by_cases h0 : hs.length = 0
    · exact fun i hi ↦ absurd hi (by omega)
    · exact hev.of_agree fun j hj ↦
        (hback _ (disp_keeps he hH hI hoff (.inl (hrt.heapish (mem_evBlk h0) j hj)))).symm
  · rcases hT with ⟨h0, -⟩ | ⟨h0, hbl⟩
    · exact fun pc hpc ↦ absurd hpc (by omega)
    · have hb : (g 32, 4 * nc) ∈ chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl :=
        List.mem_append_right _ (by rw [hbl]; exact List.mem_singleton_self _)
      exact htab.of_agree fun j hj ↦ (hback _ (disp_keeps he hH hI hoff (.inl (hrt.heapish hb j hj)))).symm
  · exact hback q (disp_keeps he hH hI hoff (.inl (eo_slots_heap hrt q hq)))
  · obtain ⟨i, hi, rfl⟩ := DispKit.eq_add_of_inRange hq
    exact hback _ (disp_keeps he hH hI hoff (.inl (hheapP b hb i hi)))

/-- **`Plan::new`'s dispatch from `tlsC`, to the cut `post`** (381): a stop, or the cut with the parts in the slots
(`EoAft`), the function's blocks the head's and the parts' (`eoBlk`). -/
theorem eo_post (hpl : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hl : EoLabRo c)
    (hit : TlsIt X tb) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) {tb0 cell0 : BitVec 64} {off0 : Nat} (hC : Contracts c.rt Sw tb0 cell0 off0)
    (hcl : PlanClaimSpec c.rt Si) (hdr : PlanDrainSpec c.rt Sd X.T X.tbs X.off X.cell)
    (hH : EoHints c nc hs ctrl N hp) (hro : EoPlanRo c) (hsite : EoPoolSiteRt k c X nc hs ctrl N tb hp)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∃ lines bl, TabBlk nc g bl ∧
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ ph,
        HeldM c (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph) ∧
          AtD k c (eoDispMem X lines st.data.dmem) post
            (PAft c (postG g) (eoBlk hs g bl ph) (EoAft c nc hs ctrl N hp g ph)) (postG g) st') st := by
  obtain ⟨σc, bl, hrt, hT⟩ := (show PTls c nc hs ctrl N tb g st.data from hA.p).rt
  obtain ⟨lines, hI, hoff⟩ := hsite g st σc bl hA hrt
  have hS : 8 ≤ c.S := hI.fr.S8
  have hrun := eo_disp_plan hpl he he2 hit hSd hSi hSw hC hcl hdr hA hrt hI hH hro hoff
  refine ⟨lines, bl, hT, hrun.mono fun st' hst ↦ hst.imp_right fun ⟨σ', lines', h⟩ ↦ ?_⟩
  obtain ⟨ph, hrt', hM⟩ := rtNow_disp he hA hrt hT hI hH hro he2 hoff h
  have hsh : ∀ q, eoDispMem X lines st.data.dmem q → X.Shared lines st.data.dmem q := fun q hq ↦
    .inl (hq.imp_right .inr)
  refine ⟨ph, eoAft_held hT hH, post_at he hl hA hI (fun q hq ↦ ?_) h (eo_rtOwn hrt) (eo_slots_heap hrt)
    hrt'.at'.2.2 (fun r hr i hi hD ↦ ?_) ⟨h.df, fun _ _ ↦ rfl, ⟨σ', hrt'⟩, hM⟩⟩
  · obtain ⟨hb, hin⟩ := eo_slot_block (L := evBlk hs.length g) (L' := bl) hq
    have := block_off he hS hrt hoff hb hin
    exact ⟨this.2.1, this.2.2.1⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (hoff.ro _ (.inr ⟨_, List.mem_cons_self, DispKit.inRange_of_lt _ hi⟩)).1 (hsh _ hD)
    · rw [List.mem_singleton.mp hr] at hi hD
      exact hoff.lcpi i hi (hsh _ hD)

#guard_axioms eo_post

end

end ProverX64V3Clmul.Pool.PlanJob
