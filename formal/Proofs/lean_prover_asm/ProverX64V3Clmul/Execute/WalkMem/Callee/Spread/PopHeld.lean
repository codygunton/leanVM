module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEraseKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkGrow

/-!
# `Mem::spread`: the `Mem` held after a cell's links are moved out

- `linkBlocks_perm`, `blocks_perm_erase`: the links' `Vec`s' blocks after the erase at `I`, with
  bucket `I`'s, are the old ones;
- `MemHeld.erase`: the `Mem` held in new headers whose blocks, with the blocks `mb` moved out,
  are the old ones;
- `SInv.erase`: the run's invariant, the blocks `mb` now `spread`'s own, after writes on the frame
  below the pushes and in the `Mem`'s regions.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt not_own_of_live)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **The links' `Vec`s' blocks** after the erase at `I`, with bucket `I`'s. -/
theorem linkBlocks_perm {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} {t : LinkT} {I : Nat} (E : EraseFacts t I g mp)
    (lvh : Nat → VecHdr) :
    (linkBlocks t lvh).Perm (linkBlocks (eraseT t I) lvh ++ (lvh I).block 4) := by
  have hIm : I ≤ t.mask := E.mask ▸ E.hI
  have hfI : (t.ctrl I).toNat < 0x80 := by
    have := E.full
    unfold HashTable.RawTable.Full at this
    rwa [E.ctrl] at this
  have hd : ((List.range (t.mask + 1)).filter fun i ↦
      decide (((eraseT t I).ctrl i).toNat < 0x80)).Nodup := List.nodup_range.filter _
  have hp : ((List.range (t.mask + 1)).filter fun i ↦ decide ((t.ctrl i).toNat < 0x80)).Perm
      (((List.range (t.mask + 1)).filter fun i ↦ decide (((eraseT t I).ctrl i).toNat < 0x80)) ++
        [I]) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      (hd.append (List.nodup_singleton I) fun a ha hb ↦ ?_)).mpr fun i ↦ ?_
    · rw [List.mem_singleton] at hb
      subst hb
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
      exact (E.full' (by omega) ha.2).1 rfl
    · simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_singleton]
      constructor
      · rintro ⟨hi, hfi⟩
        by_cases hiI : i = I
        · exact .inr hiI
        · exact .inl ⟨hi, by rw [E.ctrl_other (by omega) hiI]; exact hfi⟩
      · rintro (⟨hi, hfi⟩ | rfl)
        · exact ⟨hi, (E.full' (by omega) hfi).2⟩
        · exact ⟨by omega, hfI⟩
  have := hp.flatMap_right (fun i ↦ (lvh i).block 4)
  simpa [linkBlocks, List.flatMap_append] using this

/-- **The `Mem`'s blocks after the erase at `I`**, with bucket `I`'s `Vec`'s, are the old ones. -/
theorem blocks_perm_erase {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} {h : MemHdrs} {I : Nat} (E : EraseFacts h.t I g mp)
    {lvh : Nat → VecHdr} (hlv : h.lv = linkBlocks h.t lvh) (x : Mem GPow) (key : Nat) :
    (h.blocks x).Perm ((eraseHdrs h I lvh).blocks (x.setLinks key []) ++ (lvh I).block 4) := by
  have hp := linkBlocks_perm E lvh
  refine List.perm_iff_count.mpr fun a ↦ ?_
  have := hp.count_eq a
  simp only [List.count_append] at this
  simp only [MemHdrs.blocks, eraseHdrs, hlv, List.count_append, eraseT_mask, Mem.setLinks]
  omega

section
variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm hm' : MemHdrs}
  {x x' : Mem GPow} {tb : Option GPowHdr} {mb : List Region}

omit [Kraken.Labels] in
/-- A region of the `Mem` in the new headers is one in the old. -/
theorem memRegions_sub (hperm : (hm.blocks x).Perm (hm'.blocks x' ++ mb)) {r : Region}
    (hr : r ∈ memRegions ma hm' x') : r ∈ memRegions ma hm x := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hperm.mem_iff.mpr (List.mem_append_left _ hr))

/-- The old regions, reordered: the new ones, then the blocks moved out, pairwise apart. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.pairwise_moved (H : MemHeld σ d ma hm x tb)
    (hperm : (hm.blocks x).Perm (hm'.blocks x' ++ mb)) :
    ((ma, memBytes) :: (hm'.blocks x' ++ mb)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  (List.Perm.cons _ hperm).pairwise H.disj.2 fun hab ↦ apart_symm hab

/-- **The `Mem` held in new headers** whose blocks, with the blocks `mb` moved out, are the old
ones: memory kept mapped, `TABLE`'s the same, the new `MemFullAt`, the links' table not empty. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.erase (H : MemHeld σ d ma hm x tb)
    (hperm : (hm.blocks x).Perm (hm'.blocks x' ++ mb)) (hfull : MemFullAt d' ma hm' x')
    (hk : Kept d d') (hagT : ∀ p, TableMem tb p → d'.get? p = d.get? p)
    (hmask : hm'.t.mask ≠ 0) : MemHeld σ d' ma hm' x' tb := by
  have sub : ∀ r, r ∈ memRegions ma hm' x' → r ∈ memRegions ma hm x := fun r hr ↦
    memRegions_sub hperm hr
  have bsub : ∀ b, b ∈ hm'.blocks x' → b ∈ hm.blocks x := fun b hb ↦
    hperm.mem_iff.mpr (List.mem_append_left _ hb)
  have hpw := H.pairwise_moved hperm
  refine {
    full := hfull
    mapped := fun i hi ↦ hk _ (H.mapped i hi)
    live := fun b hb ↦ ⟨(H.live b (bsub b hb)).1, fun i hi ↦ hk _ ((H.live b (bsub b hb)).2.1 i hi),
      (H.live b (bsub b hb)).2.2⟩
    table := DlogTableAt.of_agree H.table hagT
    disj := ⟨fun r hr ↦ H.disj.1 r (sub r hr),
      hpw.sublist (List.Sublist.cons_cons _ (List.sublist_append_left _ _))⟩
    notOwned := fun p ⟨r, hr, hp⟩ ↦ H.notOwned p ⟨r, sub r hr, hp⟩
    got := fun r hr ↦ H.got r (sub r hr)
    offTable := fun r hr ↦ H.offTable r (sub r hr)
    consts := fun r hr ↦ H.consts r (sub r hr)
    vtable := fun r hr ↦ H.vtable r (sub r hr)
    pos := fun b hb ↦ H.pos b (bsub b hb)
    liveOff := H.liveOff
    empty := ⟨fun _ _ h0 ↦ absurd (wordAt_eq (links_words hfull).2 h0) hmask,
      fun h0 ↦ absurd h0 hmask⟩ }

end

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m m' : MachineData}

/-- **The invariant with blocks moved out of the `Mem`**: the `Mem` held in new headers whose
blocks, with `mb`, are the old ones; memory changed on the frame below the pushes and in the
`Mem`'s regions; `mb` now `spread`'s own. -/
theorem SInv.erase (h : SInv c s tmp m) (hP : c.Pre) {hm' : MemHdrs} {x' : Mem GPow}
    {mb : List Region} (hperm : (s.hm.blocks s.x).Perm (hm'.blocks x' ++ mb))
    (hheld : MemHeld s.σ m'.dmem c.ma hm' x' s.tb) (hk : Kept m.dmem m'.dmem)
    {W' : BitVec 64 → Prop} (hw : SameOutside m.dmem m'.dmem W')
    (hW' : ∀ p, W' p → InRange c.F 352 p ∨ InRegions (memRegions c.ma s.hm s.x) p)
    (hkept : MemKept c.ma m m') (hmask : hm'.t.mask ≠ 0) (hdf : m'.df = false)
    (hg : x'.g = s.x.g) :
    SInv c ⟨s.σ, hm', x', s.tb⟩ (tmp ++ mb) m' := by
  have H := h.held
  have hpw := H.pairwise_moved hperm
  have mbsub : ∀ b ∈ mb, b ∈ s.hm.blocks s.x := fun b hb ↦
    hperm.mem_iff.mpr (List.mem_append_right _ hb)
  have hok : ∀ p, W' p → (c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.B0 p ∨ c.W p) ∧
      ¬ s.σ.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro p hp
    rcases hW' p hp with hf | ⟨r, hr, hpr⟩
    · have hs := hP.frame_scratch (o := 0) (n := 352) le_rfl (by rwa [BitVec.add_zero])
      refine ⟨.inr (.inr (.inr (.inl hs))), (h.stack_off hP (scratchRet_of_scratch hs)).1,
        fun l hl i hi he ↦ hP.1.rt.2.2.2.2.2 l hl i hi (he ▸ scratchRet_of_scratch hs)⟩
    · refine ⟨?_, H.notOwned p ⟨r, hr, hpr⟩, fun l hl i hi he ↦ H.got r hr l hl i hi (he ▸ hpr)⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact .inr (.inr (.inr (.inr (.inl hpr))))
      · have := (h.src hP (List.mem_append_left _ hr') hpr).1
        rcases this with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
  refine ⟨(h.step.write hk hw (fun p hp ↦ (hok p hp).1) (fun p hp ↦ (hok p hp).2.1)
      (fun l hl i hi hs ↦ (hok _ hs).2.2 l hl i hi rfl)).mono (fun _ h ↦ h) (fun b ↦ ?_),
    hheld, fun i hi ↦ (hkept i hi).trans (h.kept i hi), fun h0 ↦ absurd h0 hmask,
    fun b hb ↦ ?_, ?_, fun r hr ↦ ?_, hdf, hg.trans h.g⟩
  · simp only [List.mem_append, hperm.mem_iff]
    tauto
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hl, hpos, hap⟩ := h.tmpLive b hb
      exact ⟨hl, hpos, fun r hr ↦ hap r (memRegions_sub hperm hr)⟩
    · refine ⟨(H.live b (mbsub b hb)).1, H.pos b (mbsub b hb), fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact apart_symm (List.rel_of_pairwise_cons hpw (List.mem_append_right _ hb))
      · exact apart_symm ((List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).2.2 r hr b hb)
  · refine List.pairwise_append.mpr ⟨h.tmpApart, ?_, fun a ha b hb ↦
      (h.tmpLive a ha).2.2 b (List.mem_cons_of_mem _ (mbsub b hb))⟩
    exact (List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).2.1
  · rcases List.mem_append.mp hr with hr | hr
    · exact h.tmpTable r hr
    · exact H.offTable r (List.mem_cons_of_mem _ (mbsub r hr))

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
