module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopErase
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopHeld
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopMiss
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Erase

/-!
# `Mem::spread` (x86-64): the pop

`pop_step`: from the pop with the stack `p :: todo`, the links' probe for `p` (`pop_probe`); a
miss (`miss_step`) or the erase of `p`'s bucket (`hit_step`: `erase_run`, then
`MemFullAt.eraseLinks` for the `Mem` without `p`'s links and `SInv.erase` for the invariant, the
bucket's `Vec` now `spread`'s own) reach `p`'s first linked cell (`ElemAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off vecHdr_unique eq_base_add not_both_off)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : SCtx} {k : Nat}

/-- No byte of the `Mem`'s regions is `TABLE`'s. -/
theorem SInv.notTable {s : St} {tmp : List Region} {m : MachineData} (h : SInv c s tmp m)
    {q : BitVec 64} (hq : InRegions (memRegions c.ma s.hm s.x) q) : ¬ TableMem s.tb q := by
  have H := h.held
  obtain ⟨r, hr, hqr⟩ := hq
  rintro (hT | ⟨g, hg, b, hb, hqb⟩)
  · exact not_inRange_of_apart' (H.disj.1 r hr) H.table.2.1 (H.offTable r hr).1 hqr hT
  · have ht := H.table
    rw [hg] at ht
    exact not_inRange_of_apart' (H.disj.1 r hr) (ht.2.2.2.2.2.2.2.1 b hb).2.2
      ((H.offTable r hr).2 g hg b hb) hqr hqb

/-- **The hit**: the bucket `I` erased, its `Vec` moved to the frame, at `p`'s first linked
cell. -/
theorem hit_step (hP : c.Pre) (hp : Placed code k) {s : St} {th : VecHdr} {todo : List Nat}
    {p I : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 83))
    (H : Popped c s th todo p st.data) (hf : s.hm.t.find p = some I)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 I)
    (hr9 : reg st.data .r9 = s.hm.ctrl - BitVec.ofNat 64 (32 * I)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ElemAt c k (s.x.setLinks p []) todo (s.x.links p) st' ∨ AllocAbort st') st := by
  obtain ⟨hI, hfull⟩ := H.hit hf
  have hm0 : s.hm.t.mask ≠ 0 := H.inv.mask_ne_of_full hI hfull
  have HH := H.inv.held
  have HF := HH.full
  obtain ⟨-, vh, hvh, hwords⟩ := HF.mem.links.full I hI hfull
  have hcap : 4 * vh.cap.toNat < 2 ^ 63 := by
    obtain ⟨lvh0, -, hlvh0⟩ := HF.linkVecs
    rw [vecHdr_unique hvh (hlvh0 I hI hfull).1]
    exact (hlvh0 I hI hfull).2
  obtain ⟨mpL, hrL, hgetL⟩ := HF.mem.links.rep
  obtain ⟨hkI, hmpI⟩ := ProverAsm.Model.Segments.RawTable.find_some hrL hf
  have hlinks : s.x.links p = s.hm.t.val I := by rw [← hgetL p, hmpI]; rfl
  refine (erase_run hP hp hpc H hf hr8 hr9 hvh hcap).mono fun st' ⟨hpc', E, hK, hreg⟩ ↦ .inl ?_
  -- The regions.
  have hB := H.inv.base hP
  have hTb := tableBlk_mem (s := s) hm0
  have hOT := H.inv.off_held hP (List.mem_append_left _ hTb)
  have hnwT : NoWrap (tableBlk s.hm).1 (tableBlk s.hm).2 := hOT.2.1
  have CinT : ∀ {q : BitVec 64}, InRange s.hm.ctrl (s.hm.t.mask + 17) q →
      InRange (tableBlk s.hm).1 (tableBlk s.hm).2 q := fun hq ↦ by
    rw [eq_base_add s.hm.ctrl (32 * (s.hm.t.mask + 1))] at hq
    exact inRange_of_off hnwT (by simp only [tableBlk]; omega) hq
  have M716 : ∀ {q : BitVec 64}, InRange (c.ma + 712#64) 16 q → InRange c.ma memBytes q :=
    fun hq ↦ inRange_of_off (HH.disj.1 _ List.mem_cons_self) (by unfold memBytes; omega) hq
  have hMR : (c.ma, memBytes) ∈ memRegions c.ma s.hm s.x := List.mem_cons_self
  have hTR : tableBlk s.hm ∈ memRegions c.ma s.hm s.x := List.mem_cons_of_mem _ hTb
  -- A range apart from the `Mem`'s regions and the frame is kept.
  have keep : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart c.F frameBytes b n →
      (∀ r ∈ memRegions c.ma s.hm s.x, Apart b n r.1 r.2) →
      ∀ q, InRange b n q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    intro b n hnw hF hR q hq
    exact E.other q (not_inRange_of_apart' hnw hB.frameNw (apart_symm' hF) hq)
      (fun h ↦ not_inRange_of_apart' hnw (HH.disj.1 _ hMR) (hR _ hMR) hq (M716 h))
      (fun h ↦ not_inRange_of_apart' hnw hnwT (hR _ hTR) hq (CinT h))
  -- The `Mem` with `p`'s links taken out.
  obtain ⟨g, mp, -, EF⟩ := eraseFacts HF.linksGen hI hfull
  have hitems : WordAt st'.data.dmem (c.ma + 720#64) 8 (s.hm.t.items - 1) := by
    refine E.items _ ?_ ?_
    · have h1 := EF.items
      have h2 := EF.rep.items
      have h3 := count_pos_of_full EF.hI EF.full
      omega
    · have := HF.mem.links.hdr.items
      rwa [show c.ma + 696#64 + 24#64 = c.ma + 720#64 by rw [BitVec.add_assoc]; rfl] at this
  have notF : ∀ q, memFoot c.ma s.hm s.x q → ¬ InRange c.F frameBytes q := by
    rintro q (⟨r, hr, hqr⟩ | ⟨h0, -⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact not_inRange_of_apart' hB.memNw hB.frameNw (apart_symm' hB.fm) hqr
      · have hO := H.inv.off_held hP (List.mem_append_left _ hr)
        exact not_inRange_of_apart' hO.2.1 hB.frameNw (apart_symm' hO.2.2.1) hqr
    · exact absurd h0 hm0
  obtain ⟨lvh, hlv, hlvh, HF'⟩ := Spread.MemFullAt.eraseLinks HF HH.disj hI hfull
    (fun q hq h1 h2 ↦ E.other q (notF q hq) h1 h2) E.ctrlB E.growth hitems
  have hvl : lvh I = vh := vecHdr_unique (hlvh I hI hfull).1 hvh
  have hperm := blocks_perm_erase EF hlv s.x (s.hm.t.key I)
  rw [hvl] at hperm
  have hm0' : (eraseHdrs s.hm I lvh).t.mask ≠ 0 := by simpa [eraseHdrs] using hm0
  -- The writes: the frame below the pushes, the `Mem`'s regions.
  have hagT : ∀ q, TableMem s.tb q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    E.other q (fun h ↦ (H.inv.stack_off hP (hP.frame_in h)).2.2.2.2 hq)
      (fun h ↦ H.inv.notTable ⟨_, hMR, M716 h⟩ hq) (fun h ↦ H.inv.notTable ⟨_, hTR, CinT h⟩ hq)
  have hw : SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ InRange c.F 352 q ∨ InRegions (memRegions c.ma s.hm s.x) q) := by
    intro q hq
    by_cases hF : InRange c.F frameBytes q
    · have e : q = c.F + BitVec.ofNat 64 (q - c.F).toNat := by
        rw [toNat_ofNat_toNat]; ring
      have hi : (q - c.F).toNat < frameBytes := hF
      have hi' : ¬ (q - c.F).toNat < 352 := fun h ↦ hq (.inl h)
      rw [e]
      exact E.frame _ hi (by unfold eraseSlot; omega)
    · exact E.other q hF (fun h ↦ hq (.inr ⟨_, hMR, M716 h⟩)) (fun h ↦ hq (.inr ⟨_, hTR, CinT h⟩))
  have hkept : MemKept c.ma st.data st'.data := fun i hi ↦ by
    have hq : InRange c.ma memBytes (c.ma + BitVec.ofNat 64 i) :=
      SegWalk.inRange_of_lt _ (by unfold memBytes; omega)
    refine E.other _ (notF _ (.inl ⟨_, hMR, hq⟩)) (fun h ↦ ?_)
      (fun h ↦ not_inRange_of_apart' hnwT (HH.disj.1 _ hMR)
        (apart_symm' (List.rel_of_pairwise_cons HH.disj.2 hTb)) (CinT h) hq)
    exact not_both_off (o := i) (k := 1) (o' := 712) (k' := 16) (HH.disj.1 _ hMR)
      (by show i + 1 ≤ memBytes; unfold memBytes; omega) (by show 712 + 16 ≤ memBytes; decide) (by omega) (self_inRange _) h
  have I' := H.inv.erase hP hperm (HH.erase hperm HF' E.kept hagT hm0') E.kept hw
    (fun q hq ↦ hq) hkept hm0' (hK.2.2.2.2.trans H.inv.df) rfl
  -- The frame's words outside the moved `Vec`'s slots.
  have fw : ∀ o v, o + 8 ≤ frameBytes → (∀ i < 8, ¬ eraseSlot (o + i)) →
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun o v ho hs hv ↦
    WordAt.of_agree hv fun i hi ↦ by rw [addr_add]; exact E.frame _ (by omega) (hs i hi)
  have hFA : FrameAgree c 80 st.data.dmem st'.data.dmem := fun o h1 h2 ↦
    E.frame o h2 (by unfold eraseSlot; omega)
  have hagTh : ∀ q, InRegions (th.block 4) q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb, hq⟩
    have hO := H.inv.off_held hP (List.mem_append_right _ hb)
    exact keep hO.2.1 hO.2.2.1 (H.inv.tmpLive b hb).2.2 q hq
  obtain ⟨⟨⟨hcapw, hptrw⟩, hl, hc, hw'⟩, h16⟩ := H.stack
  have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  rw [e40] at hptrw
  have hstk : TodoAt c th todo st'.data.dmem :=
    ⟨⟨⟨fw 32 _ (by decide) (fun i hi ↦ by unfold eraseSlot; omega) hcapw, by
        rw [e40]; exact fw 40 _ (by decide) (fun i hi ↦ by unfold eraseSlot; omega) hptrw⟩,
      hl, hc, fun i hi ↦ vec_word hi hl hagTh (hw' i hi)⟩,
      fw 16 _ (by decide) (fun i hi ↦ by unfold eraseSlot; omega) h16⟩
  -- The moved `Vec`'s cells, as they were.
  have hpw := HH.pairwise_moved hperm
  have hTb' : tableBlk s.hm ∈ (eraseHdrs s.hm I lvh).blocks (s.x.setLinks (s.hm.t.key I) []) :=
    tableBlk_mem (s := ⟨s.σ, eraseHdrs s.hm I lvh, s.x.setLinks (s.hm.t.key I) [], s.tb⟩) hm0'
  have hcell : ∀ j (hj : j < (s.hm.t.val I).length),
      WordAt st'.data.dmem (vh.ptr + BitVec.ofNat 64 (4 * j)) 4 (s.hm.t.val I)[j] := by
    intro j hj
    have hc0 : vh.cap ≠ 0 := fun h0 ↦ by
      have h1 : (s.hm.t.val I).length ≤ vh.cap.toNat := hvh.2.2.2
      rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at h1
      omega
    have hmb : (vh.ptr, 4 * vh.cap.toNat) ∈ vh.block 4 := by
      rw [VecHdr.block_of_ne hc0]; exact List.mem_singleton_self _
    have hbo : (vh.ptr, 4 * vh.cap.toNat) ∈ s.hm.blocks s.x :=
      hperm.mem_iff.mpr (List.mem_append_right _ hmb)
    have hO := H.inv.off_held hP (List.mem_append_left _ hbo)
    have hTm : Apart (vh.ptr, 4 * vh.cap.toNat).1 (vh.ptr, 4 * vh.cap.toNat).2
        (tableBlk s.hm).1 (tableBlk s.hm).2 :=
      apart_symm ((List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).2.2 _ hTb' _ hmb)
    refine WordAt.of_agree (hwords j hj) fun i hi ↦ ?_
    rw [addr_add]
    have hq : InRange vh.ptr (4 * vh.cap.toNat) (vh.ptr + BitVec.ofNat 64 (4 * j + i)) :=
      SegWalk.inRange_of_lt _ (by have := hvh.2.2.2; omega)
    exact E.other _ (not_inRange_of_apart' hO.2.1 hB.frameNw (apart_symm' hO.2.2.1) hq)
      (fun h ↦ not_inRange_of_apart' hO.2.1 (HH.disj.1 _ hMR)
        (apart_symm (List.rel_of_pairwise_cons HH.disj.2 hbo)) hq (M716 h))
      (fun h ↦ not_inRange_of_apart' hO.2.1 hnwT hTm hq (CinT h))
  -- At `p`'s first linked cell.
  have hlen : (s.hm.t.val I).length = 0 ↔ s.x.links p = [] := by
    rw [hlinks, List.length_eq_zero_iff]
  refine ⟨by simpa only [hlen] using hpc', ⟨s.σ, eraseHdrs s.hm I lvh, s.x.setLinks (s.hm.t.key I) [],
    s.tb⟩, th, vh, s.hm.t.val I, 0, by rw [hkI], by rw [hlinks]; rfl,
    ⟨I', ⟨hK.1.trans H.regs.1, hK.2.1.trans H.regs.2.1,
      hK.2.2.1.trans H.regs.2.2⟩, hK.2.2.2.1.trans H.rbp,
      fw 56 _ (by decide) (fun i hi ↦ by unfold eraseSlot; omega) H.out, H.v.agree hFA le_rfl, hstk,
      H.saved.agree hFA (by decide), H.cells, E.cap, E.ptr, ⟨hvh.2.2.2, hcap⟩, hcell,
      fun h ↦ (hreg (by omega)).1, fun h ↦ (hreg (by omega)).2.trans rfl, Nat.zero_le _⟩⟩

/-- **The pop**: from the pop with the stack `p :: todo`, `p`'s first linked cell with its links
moved out, or a stop. -/
theorem pop_step (hP : c.Pre) (hp : Placed code k) : Pop c k := by
  intro x p todo st h
  refine (pop_probe hP hp h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc, s, th, I, rfl, H, hf, hr8, hr9⟩ | hmiss
  · exact hit_step hP hp hpc H hf hr8 hr9
  · exact miss_step hP hp hmiss

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
