module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseRep
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `Mem::spread`: the `Mem` after a cell's links are taken out

`MemFullAt.eraseLinks`: where memory agrees with the `Mem`'s but for the links' control bytes and
the header's `growth_left` and `items` (`712`, `720`), which hold those of the table erased at a
full bucket `I` (`eraseT`), it holds the `Mem` without cell `key I`'s links, the links' table
erased and its `Vec`s' blocks those of the full buckets left (`eraseHdrs`). `linkBlocks_erase`: the
blocks left are the old ones but bucket `I`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (MemAt LinksAt TableHdrAt linkBucket pageCells cellAddr CellAt)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange AgreeAt.get wAgree0 wAgreeLit
  wAgreeOff vec_agree vecHdr_unique ctrlOff_of_dvd inRange_of_off not_both_off sub_eq_base_add
  eq_base_add)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A `Mem`'s blocks but its links' table's. -/
def noTable (h : MemHdrs) (x : Mem GPow) : List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ h.lv ++ h.rd.block 4 ++ h.gh.blocks x.g

/-- The links' table's block, allocated: its buckets, then its control bytes. -/
def tableBlk (h : MemHdrs) : Region :=
  (h.ctrl - BitVec.ofNat 64 (32 * (h.t.mask + 1)), 32 * (h.t.mask + 1) + h.t.mask + 1 + 16)

/-- **The `Mem`'s headers with the links' table erased at `I`**, the links' `Vec`s' blocks those of
the full buckets left. -/
def eraseHdrs (h : MemHdrs) (I : Nat) (lvh : Nat → VecHdr) : MemHdrs :=
  { h with t := eraseT h.t I, lv := linkBlocks (eraseT h.t I) lvh }

end

public section

variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- **The links' `Vec`s' blocks after the erase**: the old ones but bucket `I`'s. -/
theorem linkBlocks_erase {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} {t : LinkT} {I : Nat} (E : EraseFacts t I g mp)
    (lvh : Nat → VecHdr) {b : Region} :
    b ∈ linkBlocks t lvh ↔ b ∈ linkBlocks (eraseT t I) lvh ∨ b ∈ (lvh I).block 4 := by
  simp only [linkBlocks, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    eraseT_mask]
  constructor
  · rintro ⟨i, ⟨hi, hfi⟩, hb⟩
    by_cases hiI : i = I
    · subst hiI; exact .inr hb
    · exact .inl ⟨i, ⟨hi, by rw [E.ctrl_other (by omega) hiI]; exact hfi⟩, hb⟩
  · rintro (⟨i, ⟨hi, hfi⟩, hb⟩ | hb)
    · exact ⟨i, ⟨hi, (E.full' (by omega) hfi).2⟩, hb⟩
    · refine ⟨I, ⟨by have := E.hI; rw [E.mask] at this; omega, ?_⟩, hb⟩
      have := E.full
      unfold HashTable.RawTable.Full at this
      rwa [E.ctrl] at this

/-- **The `Mem` with a cell's links taken out**: memory as the `Mem`'s but for the links' control
bytes and the header's `growth_left` and `items`, which hold the table erased at the full bucket
`I`. -/
theorem MemFullAt.eraseLinks (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    {I : Nat} (hI : I ≤ h.t.mask) (hf : (h.t.ctrl I).toNat < 0x80)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (ma + 712#64) 16 p →
      ¬ InRange h.ctrl (h.t.mask + 17) p → d'.get? p = d.get? p)
    (hctrlB : ∀ j < h.t.mask + 16,
      d'.get? (h.ctrl + BitVec.ofNat 64 j) = some ((eraseT h.t I).ctrl j))
    (hgrowth : ∀ w, w + 1 < 2 ^ 64 → WordAt d (ma + 712#64) 8 w →
      WordAt d' (ma + 712#64) 8 (if eraseDel h.t I then w else w + 1))
    (hitems : WordAt d' (ma + 720#64) 8 (h.t.items - 1)) :
    ∃ lvh : Nat → VecHdr, h.lv = linkBlocks h.t lvh ∧
      (∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
        VecHdrAt d (linkBucket h.ctrl i + 8#64) (lvh i) (h.t.val i).length ∧
          4 * (lvh i).cap.toNat < 2 ^ 63) ∧
      MemFullAt d' ma (eraseHdrs h I lvh) (x.setLinks (h.t.key I) []) := by
  obtain ⟨lvh, hlv, hlvh⟩ := H.linkVecs
  have hM := H.mem
  obtain ⟨g, mp, hat, E⟩ := eraseFacts H.linksGen hI hf
  have hm0 : h.t.mask ≠ 0 := fun h0 ↦ by
    have he := (E.rep.empty (by rw [E.mask]; exact h0)).2.2 I (by omega)
    have hfI := E.full
    unfold HashTable.RawTable.Full at hfI
    rw [he] at hfI
    exact HashTable.RawTable.empty_not_full hfI
  -- The table's block, and the `Mem`'s other regions.
  have hblk : HashTable.block 32 h.ctrl h.t.mask = [tableBlk h] := by
    simp [HashTable.block, hm0, ctrlOff_of_dvd (show (32 : Nat) % 16 = 0 by decide), tableBlk]
  have hperm : List.Perm (h.blocks x) (tableBlk h :: noTable h x) := by
    unfold MemHdrs.blocks noTable
    rw [hblk]
    exact List.perm_iff_count.mpr fun a ↦ by
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
  have hP : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((ma, memBytes) :: tableBlk h :: noTable h x) :=
    (List.Perm.cons _ hperm).pairwise hD.2 fun hab ↦ apart_symm hab
  have qB : ∀ {q}, q ∈ noTable h x → q ∈ h.blocks x := fun hq ↦
    hperm.mem_iff.mpr (List.mem_cons_of_mem _ hq)
  have hTb : tableBlk h ∈ h.blocks x := hperm.mem_iff.mpr List.mem_cons_self
  have hnwM : NoWrap ma memBytes := hD.1 _ List.mem_cons_self
  have hnwT : NoWrap (tableBlk h).1 (tableBlk h).2 := hD.1 _ (List.mem_cons_of_mem _ hTb)
  have hnwQ : ∀ q ∈ noTable h x, NoWrap q.1 q.2 := fun q hq ↦
    hD.1 _ (List.mem_cons_of_mem _ (qB hq))
  have hMT : Apart ma memBytes (tableBlk h).1 (tableBlk h).2 :=
    (List.pairwise_cons.mp hP).1 _ List.mem_cons_self
  have hMQ : ∀ q ∈ noTable h x, Apart ma memBytes q.1 q.2 := fun q hq ↦
    (List.pairwise_cons.mp hP).1 _ (List.mem_cons_of_mem _ hq)
  have hTQ : ∀ q ∈ noTable h x, Apart (tableBlk h).1 (tableBlk h).2 q.1 q.2 := fun q hq ↦
    (List.pairwise_cons.mp (List.pairwise_cons.mp hP).2).1 q hq
  -- The control bytes lie in the table's block, `712..728` in the `Mem`'s bytes.
  have hctrlT : ∀ p, InRange h.ctrl (h.t.mask + 17) p → InRange (tableBlk h).1 (tableBlk h).2 p :=
    fun p hp ↦ inRange_of_off (o := 32 * (h.t.mask + 1)) (k := h.t.mask + 17) hnwT
      (by simp only [tableBlk]; omega) (by
        show InRange (h.ctrl - BitVec.ofNat 64 (32 * (h.t.mask + 1)) +
          BitVec.ofNat 64 (32 * (h.t.mask + 1))) _ p
        rw [← eq_base_add]; exact hp)
  have h712 : ∀ p, InRange (ma + 712#64) 16 p → InRange ma memBytes p := fun p hp ↦
    inRange_of_off (o := 712) (k := 16) hnwM (by decide) hp
  -- Where memory agrees.
  have agQ : ∀ q ∈ noTable h x, AgreeAt d d' q.1 q.2 := fun q hq ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨q, List.mem_cons_of_mem _ (qB hq), hp⟩)
      (fun h7 ↦ not_inRange_of_apart' hnwM (hnwQ q hq) (hMQ q hq) (h712 _ h7) hp)
      (fun hc ↦ not_inRange_of_apart' hnwT (hnwQ q hq) (hTQ q hq) (hctrlT _ hc) hp)
  have agMo : ∀ o k, (o + k ≤ 712 ∨ (728 ≤ o ∧ o + k ≤ 768)) →
      AgreeAt d d' (ma + BitVec.ofNat 64 o) k := by
    intro o k hok
    refine AgreeAt.of_inRange fun p hp ↦ ?_
    have hpM : InRange ma memBytes p :=
      inRange_of_off (o := o) (k := k) hnwM (by unfold memBytes; omega) hp
    refine hag p (.inl ⟨_, List.mem_cons_self, hpM⟩) (fun h7 ↦ ?_) (fun hc ↦ ?_)
    · exact not_both_off (o := o) (k := k) (o' := 712) (k' := 16) hnwM
        (by unfold memBytes; omega) (by decide) (by omega) hp h7
    · exact not_inRange_of_apart' hnwT hnwM (apart_symm hMT) (hctrlT _ hc) hpM
  have agBk : ∀ i ≤ h.t.mask, AgreeAt d d' (linkBucket h.ctrl i) 32 := by
    intro i hi
    have e : linkBucket h.ctrl i =
        (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.t.mask + 1) - 32 * (i + 1)) :=
      sub_eq_base_add h.ctrl (c := 32 * (h.t.mask + 1)) (x := 32 * (i + 1)) (by omega)
    rw [e]
    refine AgreeAt.of_inRange fun p hp ↦ ?_
    have hpT : InRange (tableBlk h).1 (tableBlk h).2 p :=
      inRange_of_off hnwT (by simp only [tableBlk]; omega) hp
    refine hag p (.inl ⟨_, List.mem_cons_of_mem _ hTb, hpT⟩)
      (fun h7 ↦ not_inRange_of_apart' hnwM hnwT hMT (h712 _ h7) hpT) (fun hc ↦ ?_)
    refine not_both_off (o := 32 * (h.t.mask + 1) - 32 * (i + 1)) (k := 32)
      (o' := 32 * (h.t.mask + 1)) (k' := h.t.mask + 17) hnwT (by simp only [tableBlk]; omega)
      (by simp only [tableBlk]; omega) (.inl (by omega)) hp ?_
    show InRange (h.ctrl - BitVec.ofNat 64 (32 * (h.t.mask + 1)) +
      BitVec.ofNat 64 (32 * (h.t.mask + 1))) _ p
    rw [← eq_base_add]
    exact hc
  -- A link `Vec`'s block, of a full bucket, is one of the others.
  have hvb : ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 → ∀ b ∈ (lvh i).block 4, b ∈ noTable h x :=
    fun i hi hfi b hb ↦ by
      simp only [noTable, List.mem_append, hlv, linkBlocks, List.mem_flatMap, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      exact .inl (.inl (.inr ⟨i, ⟨by omega, hfi⟩, hb⟩))
  have e712 : ma + 696#64 + 16#64 = ma + 712#64 := by rw [BitVec.add_assoc]; rfl
  have e720 : ma + 696#64 + 24#64 = ma + 720#64 := by rw [BitVec.add_assoc]; rfl
  have agM0 : AgreeAt d d' ma 712 := by
    have := agMo 0 712 (.inl le_rfl)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have ag696 : AgreeAt d d' (ma + 696#64) 16 := agM0.sub (o := 696) (by decide)
  have hpt : AgreeAt d d' h.pt.ptr (8 * x.pages) :=
    vec_agree (fun b hb ↦ agQ b (by simp [noTable, hb])) hM.pages.le
  obtain ⟨mpL, hr, hget⟩ := hM.links.rep
  set x' := x.setLinks (h.t.key I) [] with hx'
  have hpages : SegRun.PagesAt d' ma h.pt h.pg x'.pages x'.cells := {
    hdr := ⟨wAgree0 hM.pages.hdr.1 agM0 (by decide), wAgreeLit 8 hM.pages.hdr.2 agM0 (by decide)⟩
    len := wAgreeLit 16 hM.pages.len agM0 (by decide)
    le := hM.pages.le
    ptr := fun i hi ↦ wAgreeOff (hM.pages.ptr i hi) hpt (by have hi' : i < x.pages := hi; omega)
    cell := fun k hk ↦ by
      have hq : (h.pg (k / pageCells), pageBytes) ∈ noTable h x := by
        simp only [noTable, List.mem_append]
        exact .inl (.inl (.inl (.inr (page_mem hk))))
      exact SegWalk.CellAt.agree (hM.pages.cell k hk) (AgreeAt.of_inRange fun p hp ↦
        (agQ _ hq).get (cell_in_page (hnwQ _ hq) hp)) }
  have hfull : ∀ i ≤ (eraseT h.t I).mask, ((eraseT h.t I).ctrl i).toNat < 0x80 →
      WordAt d' (linkBucket h.ctrl i) 4 ((eraseT h.t I).key i) ∧ ∃ hv : VecHdr,
        VecHdrAt d' (linkBucket h.ctrl i + 8#64) hv ((eraseT h.t I).val i).length ∧
        ∀ j (hj : j < ((eraseT h.t I).val i).length),
          WordAt d' (hv.ptr + BitVec.ofNat 64 (4 * j)) 4 ((eraseT h.t I).val i)[j] := by
    intro i hi hfi
    obtain ⟨-, hfi0⟩ := E.full' hi hfi
    obtain ⟨hk, v, hvh, hel⟩ := hM.links.full i hi hfi0
    have hvv : v = lvh i := vecHdr_unique hvh (hlvh i hi hfi0).1
    refine ⟨wAgree0 hk (agBk i hi) (by decide), v,
      SegWalk.VecHdrAt.agree hvh ((agBk i hi).sub (o := 8) (by decide)), fun j hj ↦ ?_⟩
    have hj' : j < (h.t.val i).length := hj
    exact wAgreeOff (o := 4 * j) (hel j hj)
      (vec_agree (fun b hb ↦ agQ b (hvb i hi hfi0 b (hvv ▸ hb))) hvh.2.2.2) (by omega)
  have hrep : ∃ mp : Nat → Option (List Nat), (eraseT h.t I).Rep mp ∧
      ∀ k, (mp k).getD [] = x'.links k := by
    refine ⟨_, rep_eraseT E hr, fun k ↦ ?_⟩
    have e : x'.links k = if k = h.t.key I then [] else x.links k := rfl
    rw [e]
    by_cases hk : k = h.t.key I
    · simp only [hk, ↓reduceIte, Option.getD_none]
    · simp only [hk, ↓reduceIte]
      exact hget k
  have hlinks : SegRun.LinksAt d' (ma + 696#64) h.ctrl (eraseT h.t I) x'.links :=
    ⟨⟨wAgree0 hM.links.hdr.ptr ag696 (by decide), wAgreeLit 8 hM.links.hdr.mask ag696 (by decide),
      by rw [e720]; exact hitems, hctrlB⟩, hfull, hrep,
      fun i hi hfi ↦ hM.links.nonempty i hi (E.full' hi hfi).2⟩
  have hmem : MemAt d' ma h.pt h.pg h.ctrl (eraseT h.t I) x' :=
    ⟨hpages, hlinks, wAgree0 hM.used (agMo 736 8 (.inr ⟨by decide, by decide⟩)) le_rfl,
      hM.usedLe, wAgree0 hM.counts (agMo 760 4 (.inr ⟨by decide, by decide⟩)) le_rfl⟩
  have hgpow : GPowAt d' (ma + 48#64) h.gh x'.g := GPowAt.of_agree H.gpow fun p hp ↦ by
    rcases hp with hp | ⟨r, hr, hp⟩
    · exact (agM0.sub (o := 48) (by decide)).get hp
    · exact (agQ r (by simp only [noTable, List.mem_append]; exact .inr hr)).get hp
  have hreads : MemReadsAt d' (ma + 24#64) h.rd x'.unwrittenReads :=
    ⟨SegWalk.VecHdrAt.agree H.reads.1 (agM0.sub (o := 24) (by decide)), fun i hi ↦
      wAgreeOff (o := 4 * i) (H.reads.2 i hi)
        (vec_agree (size := 4) (fun b hb ↦ agQ b (by simp [noTable, hb])) H.reads.1.2.2.2)
        (by have hi' : i < x.unwrittenReads.size := hi; omega)⟩
  -- `growth_left` and the full bucket fit the capacity, below the buckets.
  have hgb : g.growth + 1 < 2 ^ 64 := by
    have h1 := E.rep.growth
    have h2 := E.rep.items
    have h3 := count_pos_of_full E.hI E.full
    have h4 := HashTable.RawTable.capOf_lt g.mask
    have h5 : g.mask < 256 ^ 8 := ProverX64V3Clmul.Pool.Fixups.wordAt_lt hat.mask
    have h6 : g.mask + 1 ≤ 2 ^ 64 := h5
    have h7 : g.growth + 1 ≤ HashTable.capOf g.mask := by omega
    exact lt_of_le_of_lt h7 (lt_of_lt_of_le h4 h6)
  have hgen : SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d'
      (ma + 696#64) h.ctrl (eraseT h.t I) :=
    gen_eraseT hat E ag696
      (by rw [e712]; exact hgrowth _ hgb (by rw [← e712]; exact hat.growth))
      (by rw [e720]; exact hitems)
      hctrlB fun i hi hfi ↦ agBk i hi
  have hvecs : ∀ i ≤ (eraseT h.t I).mask, ((eraseT h.t I).ctrl i).toNat < 0x80 →
      VecHdrAt d' (linkBucket h.ctrl i + 8#64) (lvh i) ((eraseT h.t I).val i).length ∧
        4 * (lvh i).cap.toNat < 2 ^ 63 := fun i hi hfi ↦ by
    obtain ⟨-, hfi0⟩ := E.full' hi hfi
    exact ⟨SegWalk.VecHdrAt.agree (hlvh i hi hfi0).1 ((agBk i hi).sub (o := 8) (by decide)),
      (hlvh i hi hfi0).2⟩
  have hlt : ∀ c, ∀ p ∈ (x.setLinks (h.t.key I) []).links c, p < x.used := fun c p hp ↦ by
    rw [ProverAsm.Model.Execute.Mem.links_setLinks] at hp
    split at hp
    · exact absurd hp List.not_mem_nil
    · exact H.linksLt c p hp
  exact ⟨lvh, hlv, hlvh, ⟨hmem, hgpow, H.inv, hreads, H.fresh, hlt, hgen, H.ptCap,
    ⟨lvh, rfl, hvecs⟩, H.ptForm⟩⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
