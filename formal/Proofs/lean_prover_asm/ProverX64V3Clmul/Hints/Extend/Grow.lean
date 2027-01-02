module

public import ProverX64V3Clmul.Hints.Extend.Call
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GPow::extend`: the calls' preconditions, and `grow_one`

- `Carry.rtPre`: the runtime's precondition at a call from the frame's base, `S` bytes of stack.
- `Carry.growOnePre`: `grow_one`'s precondition on the strides.
- `Carry.grow`: after `grow_one`, the strides in the block it returned, twice the capacity.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

/-- **A word copied**: the `k` bytes at `o` of a copy of `N ≥ o + k` bytes hold the word they held. -/
theorem wordAt_of_copy {d d' : DataMem} {a a' : BitVec 64} {N o k v : Nat}
    (hc : BytesAt d' a' (NativeRustcX64.bytesOf d a N)) (hw : WordAt d (a + BitVec.ofNat 64 o) k v)
    (hle : o + k ≤ N) : WordAt d' (a' + BitVec.ofNat 64 o) k v := by
  have he : ∀ i < k, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hc (o + i) (by simp [NativeRustcX64.bytesOf]; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hs := hw.1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    rw [hx, Option.getD_some]
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

variable [Host] {c : Call}

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame) :
    RtPre c.rt c.S σ d := by
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  have hb := C.base_toNat
  have hS : c.N = c.S + 112 := rfl
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 112 := by rw [hr, hb]
  have hsub : ∀ q, scratchRet d c.S q → scratchRet c.m0 c.N q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega), hr, hb] at hq
    rw [C.stk_iff]
    omega
  refine ⟨⟨by rw [hr, hb]; omega, by rw [hr, hb]; omega, fun i hi ↦ ?_⟩, cr.fr.2.1, cr.fr.2.2.1,
    fun q hq ↦ cr.stk_not_own C (hsub q hq), cr.fr.2.2.2.2.2.1,
    fun l hl i hi hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hsub _ hq)⟩
  refine cr.stk_mapped C (hsub _ ?_)
  rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega),
    toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]; rw [hr, hb]; omega),
    KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]
  omega

/-- The strides' block. -/
theorem strides_blk (cr : Carry c σ h t d) :
    (⟨h.cap, h.strides⟩ : VecHdr).block 8 = [(h.strides, 8 * h.cap.toNat)] := by
  have hc : h.cap ≠ 0 := cr.gp.2.1
  simp only [VecHdr.block, hc, ↓reduceIte]

omit [Host] in
/-- The table's blocks: the strides', then the indices'. -/
theorem blocks_eq (h : GPowHdr) (t : GPow) :
    h.blocks t = [(h.strides, 8 * h.cap.toNat)] ++
      (h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size) := by
  simp [GPowHdr.blocks]

end Carry

omit [Host] in
theorem inRange_mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hn : n ≤ n') :
    InRange a n' p := by
  unfold InRange at *; omega

omit [Host] in
theorem apart_prefix {a b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (hn : n' ≤ n) :
    Apart a n' b m := by
  unfold Apart at *; omega

omit [Host] in
/-- **The strides regrown**: a `RawVecInner` with a capacity at least the length, its block a copy
of the old one's, the rest of the `GPow` and its blocks where memory agrees. -/
theorem GPowAt.regrow {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} {vh : VecHdr}
    (hg : GPowAt d a h t) (hdisj : Disjoint ((a, gpowBytes) :: h.blocks t))
    (hraw : RawVecAt d' a vh) (hle : h.cap.toNat ≤ vh.cap.toNat) (hc : vh.cap ≠ 0)
    (hcopy : BytesAt d' vh.ptr (NativeRustcX64.bytesOf d h.strides (8 * h.cap.toNat)))
    (hag : ∀ q, ¬ InRange a 16 q → (InRange a gpowBytes q ∨
      InRegions (h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size) q) →
      d'.get? q = d.get? q) :
    GPowAt d' a { h with cap := vh.cap, strides := vh.ptr } t := by
  obtain ⟨hv, -, hs, hi, hco, hf, hfw⟩ := hg
  have hanw : NoWrap a gpowBytes := hdisj.1 _ List.mem_cons_self
  have hlo : ∀ o m, 0 < m → 16 ≤ o → o + m ≤ gpowBytes → ∀ q, InRange (a + BitVec.ofNat 64 o) m q →
      d'.get? q = d.get? q := fun o m hm0 ho hm q hq ↦ by
    refine hag q (fun h16 ↦ ?_) (.inl (inRange_sub hm hq))
    rw [off_iff hanw hm hm0] at hq
    unfold InRange at h16
    rw [show q = a + BitVec.ofNat 64 (q - a).toNat by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at hq
    rw [toNat_add_of_lt (by unfold NoWrap at hanw; omega)] at hq
    omega
  have hidx : ∀ (o : Nat) (hd : IndexHdr) (u : Index), o + indexBytes ≤ gpowBytes → 24 ≤ o →
      (∀ b ∈ hd.blocks u.slots.size,
        b ∈ h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size) →
      IndexAt d (a + BitVec.ofNat 64 o) hd u → IndexAt d' (a + BitVec.ofNat 64 o) hd u :=
    fun o hd u ho ho' hbs' hia ↦ IndexAt.of_agree hia fun q hq ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact hlo o indexBytes (by decide) (by omega) ho q hq
      · refine hag q (fun h16 ↦ ?_) (.inr ⟨b, hbs' b hb, hq⟩)
        have hbm : b ∈ h.blocks t := by simp only [GPowHdr.blocks]; exact List.mem_cons_of_mem _ (hbs' b hb)
        exact not_inRange_of_apart hanw (hdisj.1 b (List.mem_cons_of_mem _ hbm))
          (List.rel_of_pairwise_cons hdisj.2 hbm) (inRange_mono h16 (by decide)) hq
  obtain ⟨-, -, hlen, hlc⟩ := hv
  refine ⟨⟨?_, hraw.2, ?_, by simp only at hlc ⊢; omega⟩, hc, fun j hj ↦ ?_,
    hidx indexOff h.index t.index (by decide) (by decide) (fun b hb ↦ List.mem_append_left _ hb) hi,
    hidx coarseOff h.coarse t.coarse (by decide) (by decide)
      (fun b hb ↦ List.mem_append_right _ hb) hco, hf, fun i hi' ↦ ?_⟩
  · exact hraw.1
  · exact hlen.of_agree fun i hi ↦ by
      rw [add_off]
      exact hlo (16 + i) 1 (by decide) (by omega) (by simp only [gpowBytes]; omega) _
        (by unfold InRange; rw [BitVec.sub_self]; decide)
  · simp only at hlc
    exact wordAt_of_copy hcopy (hs j hj) (by omega)
  · have hi64 : i < 64 := by rw [← hf]; exact hi'
    exact (hfw i hi').of_agree fun k hk ↦
      hlo (firstOff + 8 * i) 8 (by decide) (by simp only [firstOff]; omega)
        (by simp only [firstOff, gpowBytes]; omega) _ (inRange_off0 hk)

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

/-- The callee's stack from the frame's base is the start of the function's. -/
theorem stk_call (C : Ctx c) (hr : rspOf d = stackBelow c.m0 extendFrame) :
    (stackRegion d c.S).1 = (stackRegion c.m0 c.N).1 := by
  have hT := C.T
  have hN := C.N_ge
  have hb := C.base_toNat
  have hS : c.N = c.S + 112 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [stackRegion]
  rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega), KeccakGkr.toNat_sub_of_le hT, hr, hb]
  omega

/-- A region apart from the function's stack is apart from a callee's from the frame's base. -/
theorem apart_call (C : Ctx c) (hr : rspOf d = stackBelow c.m0 extendFrame) {b : BitVec 64}
    {n : Nat} (h : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 b n) :
    Apart (stackRegion d c.S).1 (stackRegion d c.S).2 b n := by
  rw [stk_call C hr]
  exact apart_prefix h (by simp only [stackRegion, Call.N]; omega)

/-- **`grow_one`'s precondition** on the strides, from the frame's base. -/
theorem growOnePre (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame)
    (hrdi : reg d .rdi = c.a) (hdf : d.df = false) :
    GrowOnePreFor 8 c.rt c.S σ ⟨h.cap, h.strides⟩ d := by
  have hsb := strides_mem h t
  have hl := (cr.live _ hsb).1
  have hdisj := cr.disj
  have hstk := C.stk_noWrap
  unfold GrowOnePreFor
  rw [hrdi, cr.strides_blk]
  refine ⟨(by call_rule hdf), cr.rtPre C hr, ⟨cr.gp.1.1, cr.gp.1.2.1⟩, Nat.lt_trans (cr.fr.2.2.1.2.2 _ hl).2.2.2.1 (by decide),
    fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact cr.live _ hsb, ⟨?_, ?_⟩,
    fun q ⟨r, hr', hq⟩ ↦ cr.own q ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton] at hr'; subst hr'; exact inRange_mono hq (by show 16 ≤ gpowBytes; decide)⟩,
    fun l hl i hi hq ↦ C.heap.2.2.2.2 l hl i hi (inRange_mono hq (by show 16 ≤ gpowBytes; decide))⟩
  · intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · have := C.a_noWrap; unfold NoWrap at this ⊢; dsimp only; simp only [gpowBytes] at this; omega
    · unfold NoWrap at hstk ⊢
      rw [stk_call C hr]
      simp only [stackRegion, Call.N] at hstk ⊢
      omega
    · exact hdisj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsb))
  · have hsa := C.stk_a
    have hss : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 h.strides (8 * h.cap.toNat) :=
      List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ hsb)
    have has : Apart c.a gpowBytes h.strides (8 * h.cap.toNat) :=
      List.rel_of_pairwise_cons (List.pairwise_cons.mp hdisj.2).2 hsb
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨apart_prefix (apart_symm (apart_call C hr hsa)) (by show 16 ≤ gpowBytes; decide),
      apart_prefix has (by show 16 ≤ gpowBytes; decide)⟩, apart_call C hr hss⟩

/-- A callee's scratch stack from the frame's base is the function's. -/
theorem scratch_sub (C : Ctx c) (hr : rspOf d = stackBelow c.m0 extendFrame) {q : BitVec 64}
    (hq : scratch d c.S q) : InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := by
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  have hb := C.base_toNat
  have hS : c.N = c.S + 112 := rfl
  rw [scratch_iff (by rw [hr, hb]; omega), hr, hb] at hq
  show scratchRet c.m0 c.N q
  rw [C.stk_iff]
  omega

/-- **After `grow_one`** on the strides from the frame's base: the strides in the block it returned,
of twice the capacity, at least 4. -/
theorem grow (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame)
    (hrdi : reg d .rdi = c.a) {d' : MachineData}
    (hpost : GrowOnePostFor 8 8 c.rt c.S σ ⟨h.cap, h.strides⟩ d d') :
    ∃ σ' h', Carry c σ' h' t d' ∧ h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧
      h'.index = h.index ∧ h'.coarse = h.coarse := by
  unfold GrowOnePostFor GrownPost at hpost
  obtain ⟨σ', vh', hrt, hraw, hcap, -, -, hlive, hcopy, hl, hmv, hown, -, hhk, -⟩ := hpost
  simp only at hcap hcopy
  rw [hrdi] at hrt hraw hown
  have hc' : vh'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap; omega
  have hN : vh'.block 8 = [(vh'.ptr, 8 * vh'.cap.toNat)] := by
    simp only [VecHdr.block, hc', ↓reduceIte]
  have hsb := strides_mem h t
  have hpos : 0 < 8 * h.cap.toNat := blocks_pos cr.gp cr.inv hsb
  rw [cr.strides_blk] at hrt hmv hl
  rw [hN] at hlive hmv hl
  set tl := h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size with htl
  have hdisj := cr.disj
  have hda : Disjoint ((c.a, gpowBytes) :: h.blocks t) :=
    ⟨fun r hr' ↦ hdisj.1 r (List.mem_cons_of_mem _ hr'), (List.pairwise_cons.mp hdisj.2).2⟩
  have hanw := C.a_noWrap
  have has : Apart c.a gpowBytes h.strides (8 * h.cap.toNat) :=
    List.rel_of_pairwise_cons hda.2 hsb
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) := hda.1 _ (List.mem_cons_of_mem _ hsb)
  have htlm : ∀ b ∈ tl, b ∈ h.blocks t := fun b hb ↦ by rw [blocks_eq]; exact List.mem_append_right _ hb
  have hstb : ∀ b ∈ tl, Apart h.strides (8 * h.cap.toNat) b.1 b.2 := fun b hb ↦ by
    have hp := (List.pairwise_cons.mp hda.2).2
    rw [blocks_eq] at hp
    exact (List.pairwise_cons.mp hp).1 b hb
  refine ⟨σ', { h with cap := vh'.cap, strides := vh'.ptr }, cr.call C hr hrt (fun q hq ↦ ⟨hq, .inr hq⟩) (P := [])
    (O := [(h.strides, 8 * h.cap.toNat)]) (N := [(vh'.ptr, 8 * vh'.cap.toNat)]) (Q := tl)
    (fun q hq ↦ hq.elim (fun hq ↦ .inl (inRange_mono hq (by show 16 ≤ gpowBytes; decide))) .inr)
    (fun q hq ha ho ↦ hq.elim (fun hq ↦ hown q ⟨_, List.mem_singleton_self _, hq⟩ ho)
      fun ⟨b, hb, hq⟩ ↦ by
        rw [List.mem_singleton] at hb; subst hb
        exact not_inRange_of_apart hanw hsnw has ha hq)
    (by rw [blocks_eq]; rfl) (by rw [blocks_eq]; rfl) ?_ cr.inv hlive ?_ hmv
    (List.pairwise_singleton _ _) hhk, hcap, rfl, rfl⟩
  · refine GPowAt.regrow cr.gp hda hraw (by rw [hcap]; omega) hc' hcopy fun q h16 hq ↦
      hrt.2.2.2.1 q fun h' ↦ ?_
    have hstk : ¬ InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := fun hs ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact not_inRange_of_apart C.stk_noWrap hanw C.stk_a hs hq
      · exact not_inRange_of_apart C.stk_noWrap (hdisj.1 b (by simp [htlm b hb]))
          (List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ (htlm b hb))) hs hq
    rcases h' with h' | h' | h' | h'
    · rcases hq with hq | ⟨b, hb, hq⟩
      · exact cr.own q ⟨_, List.mem_singleton_self _, hq⟩ h'
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact cr.fr.2.2.1.1 b (cr.live b (htlm b hb)).1 i hi h'
    · exact hstk (scratch_sub C hr h')
    · rcases h' with h' | ⟨b, hb, h'⟩
      · exact h16 h'
      · rw [List.mem_singleton] at hb; subst hb
        rcases hq with hq | ⟨b', hb', hq⟩
        · exact not_inRange_of_apart hanw hsnw has hq h'
        · exact not_inRange_of_apart hsnw (hda.1 b' (List.mem_cons_of_mem _ (htlm b' hb')))
            (hstb b' hb') h' hq
    · rcases hq with hq | ⟨b, hb, hq⟩
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact not_isNone_of_isSome (cr.map i hi) h'
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact not_isNone_of_isSome ((cr.live b (htlm b hb)).2.1 i hi) h'
  · intro b
    rw [hl, List.mem_append, List.foldl_cons, List.foldl_nil,
      mem_erase_iff cr.fr.2.2.1.2.1 (fun hx ↦ by unfold Apart at hx; omega), List.mem_singleton,
      List.mem_singleton]
    tauto

end Carry

end

end ProverX64V3Clmul.Hints.ExtendProof
