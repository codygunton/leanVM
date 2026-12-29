module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaMem
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksHeap
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksOwn

/-!
# The merge's links in `segments::run` (x86-64): the outputs once output `j`'s links are taken

`MergeOuts.take`: the take (`2767`) writes the 32 bytes of output `j`'s links' header, now hashbrown's empty
table's. The taken table's block and its `Vec`s' leave output `j`'s list and the function's `own`
(`OutsHeld.shrink`); output `j` holds its segment without links (`heapAt_taken`), the other outputs and the
frame are as before.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints (gpowBytes)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree0 not_both_off)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

/-- Blocks pairwise apart, none empty, are distinct. -/
theorem nodup_of_disjoint {l : List Region} (h : Disjoint l) (hp : ∀ b ∈ l, 0 < b.2) : l.Nodup :=
  h.2.imp_of_mem fun ha _ hab e ↦ by
    subst e
    have := hp _ ha
    unfold Apart at hab
    omega

/-- A byte of an output off its links' header. -/
theorem off_linksHdr {a : BitVec 64} {i : Nat} (hi : i < 584) (h : i < 440 ∨ 472 ≤ i) :
    ¬ InRange (a + 440#64) 32 (a + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

/-- An output's segment does not wrap. -/
theorem slot_seg_noWrap {ob : BitVec 64} {i L : Nat} (hi : i < L) (h : NoWrap ob (outBytes * L)) :
    NoWrap (slot ob i + 288#64) segBytes := by
  have h2 : outBytes * (i + 1) ≤ outBytes * L := Nat.mul_le_mul_left _ hi
  have e1 : slot ob i + 288#64 = ob + BitVec.ofNat 64 (outBytes * i + 288) := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs : segBytes = 272 := rfl
  rw [e1, hs]
  rw [show outBytes = 584 from rfl] at h h2 ⊢
  have h3 : 584 * i + 288 + 272 ≤ 584 * L := by
    clear h e1 hs
    omega
  unfold NoWrap at *
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left h3 _) h

variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n j : Nat} {own : List Region}

/-- **The outputs once output `j`'s links are taken**: memory as before but the links' header, now the empty
table's (`e` its static group). The table taken, `t` at `ctrl` with the `Vec`s `lvh`, is in the old memory; its
blocks leave `obl j` and `own`. `hlow`: no block of the function's ends at `2 ^ 64`. -/
theorem MergeOuts.take [ObPin] {d d' : DataMem} {s' w : WalkState GPow} {gs : List SegOut} {g gj : SegOut}
    {ob : BitVec 64} {obl : Nat → List Region}
    (h : MergeOuts c yp p n j own s' gs w g ob obl gj d)
    (hdj : Disjoint own) (hpos : ∀ b ∈ own, 0 < b.2) (hlow : ∀ b ∈ own, b.1.toNat + b.2 < 2 ^ 64)
    (hfix : SegFixOk gj.2.1)
    (hf : ∀ r ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8), (1744, gpowBytes)] ++ heldW,
      AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ q, InRegions own q → ¬ InRange (slot ob j + 440#64) 32 q → d'.get? q = d.get? q)
    (hk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q) (hlk : WalkMem.LinksKept c.ma d d')
    {e : BitVec 64} (w0 : WordAt d' (slot ob j + 440#64) 8 e.toNat)
    (w8 : WordAt d' (slot ob j + 448#64) 8 0) (w16 : WordAt d' (slot ob j + 456#64) 8 0)
    (w24 : WordAt d' (slot ob j + 464#64) 8 0) (hal : e.toNat % 16 = 0)
    (hby : BytesAt d' e (List.replicate 16 HashTable.ctrlEmpty))
    (hro : ∀ q, InRange e 16 q → InRegions c.KS.ro q) :
    ∃ (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr)
      (own' : List Region) (obl' : Nat → List Region),
      own.Perm (own' ++ (HashTable.block 32 ctrl t.mask ++ linkBlocks t lvh)) ∧
      (∀ b ∈ HashTable.block 32 ctrl t.mask ++ linkBlocks t lvh, b ∈ obl j) ∧
      (∀ i, i ≠ j → obl' i = obl i) ∧ (obl' j).Sublist (obl j) ∧
      MergeOuts c yp p n j own' s' gs w g ob obl' (gj.1, taken gj.2.1, gj.2.2) d' ∧
      LinksAt d (slot ob j + 440#64) ctrl t gj.2.1.links ∧
      SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d (slot ob j + 440#64)
        ctrl t ∧
      (∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
        VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (t.val i).length) ∧
      (t.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions c.KS.ro q) := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp h.gj').1
  obtain ⟨hob, hR⟩ := h.blocks
  have hnwOb : NoWrap ob (outBytes * gs.length) := hdj.1 _ hob
  -- an output's bytes, off output `j`'s links' header
  have hsl : ∀ {i k : Nat}, i < gs.length → k < 584 → (i = j → k < 440 ∨ 472 ≤ k) →
      d'.get? (slot ob i + BitVec.ofNat 64 k) = d.get? (slot ob i + BitVec.ofNat 64 k) := by
    intro i k hi hk' hik
    refine ho _ ⟨_, hob, slot_in hi hk'⟩ ?_
    by_cases hij : i = j
    · subst hij
      exact off_linksHdr hk' (hik rfl)
    · have h1 : outBytes * (i + 1) ≤ outBytes * gs.length := Nat.mul_le_mul_left _ hi
      have h2 : outBytes * (j + 1) ≤ outBytes * gs.length := Nat.mul_le_mul_left _ hj
      have e1 : slot ob j + 440#64 = ob + BitVec.ofNat 64 (outBytes * j + 440) := by
        unfold slot
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e1]
      unfold outBytes at *
      refine not_both_off (o := 584 * i) (k := 584) hnwOb (by omega) (by omega) (by omega) ?_
      exact ProverX64V3Clmul.Hints.inRange_off0 hk'
  -- the function's other blocks
  have agOwn : ∀ r ∈ own, r ≠ (ob, outBytes * gs.length) → ∀ q, InRange r.1 r.2 q →
      d'.get? q = d.get? q := fun r hr' hne q hq ↦ ho q ⟨r, hr', hq⟩ fun hl ↦ by
    obtain ⟨k, hk', rfl⟩ := InRange.exists hl
    refine not_inRange_of_apart' (hdj.1 r hr') hnwOb (pairwise_apart hdj.2 hr' hob hne) hq ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_in hj (show 440 + k < 584 by omega)
  have agObl : ∀ i < gs.length, ∀ q, InRegions (obl i) q → d'.get? q = d.get? q :=
    fun i hi q ⟨r, hr', hin⟩ ↦ agOwn r (hR.sub i hi hr') (hR.fresh i hi r hr') q hin
  -- output `j`'s heap
  obtain ⟨⟨x, hO, hx1, hx2, -⟩, hHp, -⟩ := h.out
  have hHp' : SegWalk.Kit.HeapAt SegRun.walkConsts d (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) gj.1 gj.2.1 gj.2.2 (obl j) := hHp
  have e440 : slot ob j + 288#64 + 152#64 = slot ob j + 440#64 := by rw [BitVec.add_assoc]; rfl
  have hnwS : NoWrap (slot ob j + 288#64) segBytes := slot_seg_noWrap hj hnwOb
  obtain ⟨ctrl, t, lvh, bl', hsub, hperm, hHn, hL0, hG, hvh, h0, rs, hrs, hrsub⟩ :=
    heapAt_taken (d' := d') (e := e) hHp' hnwS (fun q hq ↦ by
      rcases hq with hq | ⟨hq, hn⟩ | hq | hq | hq
      · obtain ⟨k, hk', rfl⟩ := InRange.exists hq
        have hrb : k < 288 := hk'
        exact hsl hj (by omega) fun _ ↦ .inl (by omega)
      · obtain ⟨k, hk', rfl⟩ := InRange.exists hq
        have hsb : k < 272 := hk'
        rw [e440] at hn
        refine ho _ ⟨_, hob, ?_⟩ hn
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact slot_in hj (show 288 + k < 584 by omega)
      · obtain ⟨k, hk', rfl⟩ := InRange.exists hq
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsl hj (show 560 + k < 584 by omega) fun _ ↦ .inr (by omega)
      · exact hk q (.inl hq)
      · exact agObl j hj q hq) (by rw [e440]; exact w0)
      (by rw [e440, show slot ob j + 440#64 + 8#64 = slot ob j + 448#64 by
        rw [BitVec.add_assoc]; rfl]; exact w8)
      (by rw [e440, show slot ob j + 440#64 + 16#64 = slot ob j + 456#64 by
        rw [BitVec.add_assoc]; rfl]; exact w16)
      (by rw [e440, show slot ob j + 440#64 + 24#64 = slot ob j + 464#64 by
        rw [BitVec.add_assoc]; rfl]; exact w24) hal hby hro
  rw [e440] at hL0 hG
  set F := HashTable.block 32 ctrl t.mask ++ linkBlocks t lvh with hF
  have hFj : ∀ b ∈ F, b ∈ obl j := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_right _ hb)
  have hFo : ∀ b ∈ F, b ∈ own := fun b hb ↦ hR.sub j hj (hFj b hb)
  -- output `j`'s blocks and the function's are distinct
  have hnd : own.Nodup := nodup_of_disjoint hdj hpos
  have hndj : (bl' ++ F).Nodup := by
    refine hperm.nodup_iff.mp (nodup_of_disjoint ⟨fun r hr' ↦ hdj.1 r (hR.sub j hj hr'),
      (List.pairwise_flatMap.mp hR.apart.2).1 j (List.mem_range.2 hj)⟩ fun b hb ↦
        hpos b (hR.sub j hj hb))
  obtain ⟨hndb, hndF, hbF⟩ := List.nodup_append.mp hndj
  obtain ⟨obl', ej, ei⟩ : ∃ f : Nat → List Region, f j = bl' ∧ ∀ i, i ≠ j → f i = obl i :=
    ⟨fun i ↦ if i = j then bl' else obl i, by simp, fun i hi ↦ by simp [hi]⟩
  set own' := own.filter fun b ↦ decide (b ∉ F) with hown'
  have hmem' : ∀ b, b ∈ own' ↔ b ∈ own ∧ b ∉ F := fun b ↦ by
    rw [hown', List.mem_filter, decide_eq_true_iff]
  have hPo : own.Perm (own' ++ F) := by
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_append.mpr ⟨hnd.filter _, hndF,
      fun a ha b hb e ↦ ((hmem' a).mp ha).2 (e ▸ hb)⟩)).mpr fun b ↦ ?_
    rw [List.mem_append, hmem']
    by_cases hb : b ∈ F
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ hFo b hb⟩
    · exact ⟨fun h1 ↦ .inl ⟨h1, hb⟩, fun h1 ↦ h1.elim (·.1) fun h2 ↦ absurd h2 hb⟩
  have hs : ∀ i < gs.length, (obl' i).Sublist (obl i) := fun i _ ↦ by
    by_cases hij : i = j
    · rw [hij, ej]; exact hsub
    · rw [ei i hij]
  have hSh := OutsHeld.shrink (own' := own') hR.toOutsHeld hs fun b ↦ by
    rw [hmem']
    refine and_congr_right fun hb ↦ ⟨fun hbn ⟨i, hi, hbi⟩ ↦ ?_, fun himp hbF' ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact ⟨i, hi, by
          rw [ej]
          exact (List.mem_append.mp (hperm.mem_iff.mp hbi)).resolve_right hbn⟩
      · exact ⟨i, hi, by rw [ei i hij]; exact hbi⟩
    · obtain ⟨i, hi, hbi⟩ := himp ⟨j, hj, hFj b hbF'⟩
      by_cases hij : i = j
      · rw [hij, ej] at hbi
        exact hbF b hbi b hbF' rfl
      · rw [ei i hij] at hbi
        have h1 := outs_apart hR.apart hi hj hij hbi (hFj b hbF')
        have h2 := hpos b hb
        unfold Apart at h1
        omega
  -- the frame's words
  have fw : ∀ {o v : Nat}, (o, 8) ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8),
      (1744, gpowBytes)] ++ heldW → WordAt d (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt d' (c.R + BitVec.ofNat 64 o) 8 v := fun hm hw ↦ WordAt.of_agree hw (hf _ hm)
  -- the outputs held
  have hRan : OutsPin c yp p n own' ob obl' gs.length d' := by
    obtain ⟨hh, buf, hH, eob, ecap⟩ := hSh.held
    have hH' := hH.agree (fun r hr' ↦ hf r (List.mem_append_right _ hr')) hr
      fun q ⟨r, hr', hin⟩ ↦ agOwn r ((hmem' r).mp (hH.table_sub hr')).1 (by
        have := hH.table_ne r hr'
        rwa [eob, ecap] at this) q hin
    obtain ⟨m, hm1, hm2⟩ := hSh.counts
    refine { hSh with
      table := ⟨hh.hg, hH'.table, hH'.table_sub, fun i hi b hb hbt ↦ hH.off b ⟨i, hi, hb⟩
        (List.mem_append_right _ (List.mem_append_left _ hbt))⟩
      cap := fw (List.mem_append_left _ (by simp)) hSh.cap
      held := ⟨hh, buf, hH', eob, ecap⟩
      counts := ⟨m, hm1.of_agree hr, fun i hi ↦ (hm2 i hi).of_agree fun k hk' ↦ ?_⟩
      rows := fun i hi ↦ ?_
      pin := hR.pin
      links := fun h ↦ (hR.links h).kept hlk }
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsl hi (show 40 + k < 584 by omega) fun _ ↦ .inl (by omega)
    · by_cases hij : i = j
      · subst hij
        rw [ej]
        refine (hR.rows i hi).part hrs (fun k hk' ↦ ?_) (fun q ⟨r, hr', hin⟩ ↦
          agObl i hi q ⟨r, hsub.subset (hrsub.subset hr'), hin⟩) hrsub
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsl hi (show 48 + k < 584 by omega) fun _ ↦ .inl (by omega)
      · rw [ei i hij]
        refine (hR.rows i hi).keep fun q hq ↦ hq.elim (fun hq ↦ ?_) (agObl i hi q)
        obtain ⟨k, hk', rfl⟩ := InRange.exists hq
        exact hsl hi hk' fun e ↦ absurd e hij
  refine ⟨ctrl, t, lvh, own', obl', hPo, hFj, ei, by rw [ej]; exact hsub, ?_, hL0, hG, hvh, h0⟩
  refine { h with
    others := fun i g' hne hg' ↦ ?_
    out := ?_
    blocks := ⟨(hmem' _).mpr ⟨hob, fun hb ↦ hR.fresh j hj _ (hFj _ hb) rfl⟩, hRan⟩
    words := ⟨fw (List.mem_append_left _ (by simp)) h.words.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.2.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.2.2.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.2.2.2⟩ }
  · -- the other outputs
    have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg').1
    have h' := h.others i g' hne hg'
    rw [ei i hne]
    dsimp only at h' ⊢
    obtain ⟨⟨y, hOi, hy⟩, hHi, fx, fp, cl, tt, cp, nch, addr, hFi, hin⟩ := h'
    have agS : ∀ q, InRange (slot ob i) outBytes q → d'.get? q = d.get? q := fun q hq ↦ by
      obtain ⟨k, hk', rfl⟩ := InRange.exists hq
      exact hsl hi hk' fun e ↦ absurd e hne
    refine ⟨⟨y, c.KS.out_frame d d' _ y _ _ hHi hOi (fun q hq ↦ ?_) fun q hq ↦ hk q (.inl hq), hy⟩,
      c.KS.heap_move d d' _ _ _ _ _ _ _ _ _ _ hHi (fun k hk' ↦ ?_) (fun k hk' ↦ ?_) (fun k hk' ↦ ?_)
        (agObl i hi) (fun q hq ↦ hk q (.inl hq)), fx, fp, cl, tt, cp, nch, addr,
      SegFixupsAt.of_agree hFi (fun q hq ↦ (hin q hq).elim (agS q) (agObl i hi q)), hin⟩
    · rcases hq with hq | hq | hq
      · exact agS q hq
      · exact agObl i hi q hq
      · exact hk q (.inr hq)
    · have hrb : k < 288 := hk'
      exact hsl hi (by omega) fun e ↦ absurd e hne
    · have hsb : k < 272 := hk'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsl hi (show 288 + k < 584 by omega) fun e ↦ absurd e hne
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsl hi (show 560 + k < 584 by omega) fun e ↦ absurd e hne
  · -- output `j`
    rw [ej]
    obtain ⟨x', hx'⟩ := SegWalk.Kit.objs_out_of hHn (SegWalk.Kit.AgreeAt.moved fun _ _ ↦ rfl)
      (SegWalk.Kit.AgreeAt.moved fun _ _ ↦ rfl) (SegWalk.Kit.AgreeAt.moved fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    have agH : ∀ o, o + 32 ≤ 152 → AgreeAt d d' (slot ob j + 288#64 + BitVec.ofNat 64 o) 32 :=
      fun o ho' k hk' ↦ by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact hsl hj (show 288 + (o + k) < 584 by omega) fun _ ↦ .inl (by omega)
    have c1 : x'.seg.seedCtrl = x.seg.seedCtrl :=
      BitVec.eq_of_toNat_eq (hx'.seg.seeds.hdr.ptr.2.symm.trans
        (wAgree0 hO.seg.seeds.hdr.ptr (agH 88 (by decide)) (by decide)).2)
    have c2 : x'.seg.overCtrl = x.seg.overCtrl :=
      BitVec.eq_of_toNat_eq (hx'.seg.overlay.hdr.ptr.2.symm.trans
        (wAgree0 hO.seg.overlay.hdr.ptr (agH 120 (by decide)) (by decide)).2)
    have c3 : x'.seg.linkCtrl = e := by
      have h1 := hx'.seg.links.hdr.ptr
      rw [e440] at h1
      exact BitVec.eq_of_toNat_eq (h1.2.symm.trans w0.2)
    exact ⟨⟨x', hx', by rw [c1]; exact hx1, by rw [c2]; exact hx2, by rw [c3]; exact hal⟩, hHn,
      heapAt_fixups hHn (fun b hb ↦ hlow b (hR.sub j hj (hsub.subset hb))) hfix⟩

end

#guard_axioms MergeOuts.take

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
