module

public import ProverX64V3Clmul.Hints.Extend.Grow
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GPow::extend`: `Index::insert` on `coarse`

- `Carry.insertPre`: `insert`'s precondition on `coarse` (at `self + 80`), from the frame's base.
- `Carry.insert`: after it, `coarse` holds the key inserted, in the blocks `insert` returned.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

/-- A region inside a non-wrapping one apart from `X` is apart from `X`. -/
theorem apart_sub {X b : BitVec 64} {n m o m' : Nat} (h : Apart X n b m) (hb : NoWrap b m)
    (ho : o + m' ≤ m) (hm : 0 < m') : Apart X n (b + BitVec.ofNat 64 o) m' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

theorem noWrap_sub {b : BitVec 64} {m o m' : Nat} (hb : NoWrap b m) (ho : o + m' ≤ m) (hm : 0 < m') :
    NoWrap (b + BitVec.ofNat 64 o) m' := by
  unfold NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- The coarse index's 56 bytes inside the `GPow`. -/
theorem coarse_sub {a q : BitVec 64} (hq : InRange (a + BitVec.ofNat 64 coarseOff) indexBytes q) :
    InRange a gpowBytes q :=
  inRange_sub (by decide) hq

/-- **The `GPow` with `coarse` replaced**, where memory agrees on the rest. -/
theorem GPowAt.recoarse {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} {hc : IndexHdr}
    {u : Index} (hg : GPowAt d a h t) (hdisj : Disjoint ((a, gpowBytes) :: h.blocks t))
    (hag : ∀ q, ¬ InRange (a + BitVec.ofNat 64 coarseOff) indexBytes q →
      (InRange a gpowBytes q ∨
        InRegions ((h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size) q) →
      d'.get? q = d.get? q)
    (hidx : IndexAt d' (a + BitVec.ofNat 64 coarseOff) hc u) :
    GPowAt d' a { h with coarse := hc } { t with coarse := u } := by
  obtain ⟨hv, hcap, hs, hi, -, hf, hfw⟩ := hg
  have hanw : NoWrap a gpowBytes := hdisj.1 _ List.mem_cons_self
  have hlo : ∀ o m, 0 < m → o + m ≤ coarseOff ∨ firstOff ≤ o → o + m ≤ gpowBytes → ∀ q,
      InRange (a + BitVec.ofNat 64 o) m q → d'.get? q = d.get? q := fun o m hm0 ho hm q hq ↦ by
    refine hag q (fun hc' ↦ ?_) (.inl (inRange_sub hm hq))
    rw [off_iff hanw hm hm0] at hq
    rw [off_iff hanw (by decide) (by decide)] at hc'
    simp only [coarseOff, firstOff, indexBytes] at *
    omega
  have hblk : ∀ b ∈ (h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size, ∀ q,
      InRange b.1 b.2 q → d'.get? q = d.get? q := fun b hb q hq ↦ by
    refine hag q (fun hc' ↦ ?_) (.inr ⟨b, hb, hq⟩)
    have hbm : b ∈ h.blocks t := by
      simp only [GPowHdr.blocks, List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
      tauto
    exact not_inRange_of_apart hanw (hdisj.1 b (List.mem_cons_of_mem _ hbm))
      (List.rel_of_pairwise_cons hdisj.2 hbm) (coarse_sub hc') hq
  obtain ⟨hv0, hv8, hv16, hlc⟩ := hv
  have hw : ∀ o v, o + 8 ≤ 24 → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ hw.of_agree fun i hi ↦
    hlo o 8 (by decide) (.inl (by simp only [coarseOff]; omega)) (by simp only [gpowBytes]; omega) _
      (inRange_off0 hi)
  refine ⟨⟨?_, hw 8 _ (by decide) hv8, hw 16 _ (by decide) hv16, hlc⟩, hcap, fun j hj ↦ ?_,
    IndexAt.of_agree hi fun q hq ↦ ?_, hidx, hf, fun i hi' ↦ ?_⟩
  · have := hw 0 _ (by decide) (by rwa [BitVec.add_zero])
    rwa [BitVec.add_zero] at this
  · have hlc' : t.strides.size ≤ h.cap.toNat := hlc
    have hj' : j < t.strides.size := hj
    exact (hs j hj).of_agree fun i hi ↦ hblk _ List.mem_cons_self _ (inRange_off (by omega))
  · rcases hq with hq | ⟨b, hb, hq⟩
    · exact hlo indexOff indexBytes (by decide) (.inl (by decide)) (by decide) q hq
    · exact hblk b (List.mem_cons_of_mem _ hb) q hq
  · have hi64 : i < 64 := by rw [← hf]; exact hi'
    exact (hfw i hi').of_agree fun k hk ↦
      hlo (firstOff + 8 * i) 8 (by decide) (.inr (by omega))
        (by simp only [firstOff, gpowBytes]; omega) _ (inRange_off0 hk)

/-- **A disjoint list shrunk**: its first two regions replaced by regions inside them, its tail by
a sublist. -/
theorem Disjoint.shrink {x y x' y' : Region} {L L' : List Region} (hd : Disjoint (x :: y :: L))
    (hx : NoWrap x'.1 x'.2) (hy : NoWrap y'.1 y'.2)
    (hxs : ∀ z : Region, Apart x.1 x.2 z.1 z.2 → Apart x'.1 x'.2 z.1 z.2)
    (hys : ∀ z : Region, Apart y.1 y.2 z.1 z.2 → Apart y'.1 y'.2 z.1 z.2) (hL : List.Sublist L' L) :
    Disjoint (x' :: y' :: L') := by
  obtain ⟨hw, hp⟩ := hd
  simp only [List.pairwise_cons, List.mem_cons] at hp
  obtain ⟨hpx, hpy, hpL⟩ := hp
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hx
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hy
    · exact hw r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hL.subset hr)))
  simp only [List.pairwise_cons, List.mem_cons]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ hys z (hpy z (hL.subset hz)), hpL.sublist hL⟩
  rcases hz with rfl | hz
  · exact apart_symm (hys x' (apart_symm (hxs y (hpx y (.inl rfl)))))
  · exact hxs z (hpx z (.inr (hL.subset hz)))

/-- `insert`'s key and exponent, as its contract reads them. -/
abbrev keyOf (d : MachineData) : K := ⟨UInt64.ofBitVec (reg d .rsi)⟩
abbrev expOf (d : MachineData) : Nat := ((reg d .rdx).setWidth 32).toNat

variable [Host] {c : Call}

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

omit [Host] in
/-- `coarse`'s blocks, the table's last. -/
theorem coarse_suffix (h : GPowHdr) (t : GPow) :
    h.blocks t = ((h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size) ++
      h.coarse.blocks t.coarse.slots.size ++ [] := by
  simp [GPowHdr.blocks]

/-- **`insert`'s precondition** on `coarse`, from the frame's base, the key `x` new. -/
theorem insertPre (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame)
    (hrdi : reg d .rdi = c.a + BitVec.ofNat 64 coarseOff) (hdf : d.df = false)
    (hx : (⟨UInt64.ofBitVec (reg d .rsi)⟩ : K) ≠ 0)
    (hnew : ∀ j, ¬ t.coarse.Mem ⟨UInt64.ofBitVec (reg d .rsi)⟩ j) :
    InsertPre c.rt c.Si σ h.coarse t.coarse d := by
  have e : c.Si + insertFrame = c.S := C.hS.symm
  have hanw := C.a_noWrap
  have hsub : ∀ q, InRange (c.a + BitVec.ofNat 64 coarseOff) indexBytes q → InRange c.a gpowBytes q :=
    fun q hq ↦ coarse_sub hq
  have hcb : ∀ b ∈ h.coarse.blocks t.coarse.slots.size, b ∈ h.blocks t := fun b hb ↦ by
    rw [coarse_suffix]; simp [hb]
  unfold InsertPre
  rw [hrdi, e]
  refine ⟨cr.rtPre C hr, (by call_rule hdf), C.hSi, cr.gp.2.2.2.2.1, cr.inv.coarse_wf, ⟨fun b hb ↦ cr.live b (hcb b hb),
    fun i hi ↦ ?_, ?_, fun q ⟨r, hr', hq⟩ ↦ cr.own q ⟨_, List.mem_singleton_self _, ?_⟩,
    fun l hl i hi hq ↦ C.heap.2.2.2.2 l hl i hi (hsub _ hq)⟩, hx, hnew⟩
  · rw [add_off]
    exact cr.map _ (by simp only [coarseOff, indexBytes, gpowBytes] at hi ⊢; omega)
  · have hd := cr.disj
    rw [coarse_suffix, List.append_nil] at hd
    refine Disjoint.shrink hd ?_ (noWrap_sub (o := coarseOff) (m' := indexBytes) hanw (by decide) (by decide))
      (fun z hz ↦ ?_) (fun z hz ↦ apart_symm (apart_sub (o := coarseOff) (m' := indexBytes)
        (apart_symm hz) hanw (by show coarseOff + indexBytes ≤ gpowBytes; decide) (by decide)))
      (List.sublist_append_right _ _)
    · have := C.stk_noWrap
      unfold NoWrap at this ⊢
      rw [stk_call C hr]
      simp only [stackRegion, Call.N] at this ⊢
      omega
    · rw [stk_call C hr]
      exact apart_prefix hz (by simp only [stackRegion, Call.N]; omega)
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact hsub q hq

/-- **After `insert`** on `coarse` from the frame's base: `coarse` holds `t.coarse.insert x k` in
the blocks `insert` returned, the table sound. -/
theorem insert (C : Ctx c) (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame)
    (hrdi : reg d .rdi = c.a + BitVec.ofNat 64 coarseOff) {d' : MachineData}
    (hpost : InsertPost c.rt c.Si σ h.coarse t.coarse d d')
    (hinv : ({ t with coarse := t.coarse.insert (keyOf d) (expOf d) } : GPow).Inv) :
    d'.df = false ∧ ∃ σ' hc, Carry c σ' { h with coarse := hc }
      { t with coarse := t.coarse.insert (keyOf d) (expOf d) } d' := by
  have e : c.Si + insertFrame = c.S := C.hS.symm
  unfold InsertPost at hpost
  rw [hrdi, e] at hpost
  obtain ⟨hdf', σ', hc, hrt, hown, hidx, hswap, -, hmv, hhk⟩ := hpost
  set u := t.coarse.insert (keyOf d) (expOf d)
  set O := h.coarse.blocks t.coarse.slots.size
  set P := (h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size
  set N := hc.blocks u.slots.size
  have hanw := C.a_noWrap
  have hd := cr.disj
  rw [coarse_suffix] at hd
  have hda : Disjoint ((c.a, gpowBytes) :: (P ++ O ++ [])) :=
    ⟨fun r hr' ↦ hd.1 r (List.mem_cons_of_mem _ hr'), (List.pairwise_cons.mp hd.2).2⟩
  have hOm : ∀ b ∈ O, b ∈ P ++ O ++ [] := fun b hb ↦ by simp [hb]
  have hPm : ∀ b ∈ P, b ∈ P ++ O ++ [] := fun b hb ↦ by simp [hb]
  have hPO : ∀ a ∈ P, ∀ b ∈ O, Apart a.1 a.2 b.1 b.2 := by
    have := (List.pairwise_cons.mp hda.2).2
    simp only [List.append_nil, List.pairwise_append] at this
    exact this.2.2
  have hgO : ∀ b ∈ O, Apart c.a gpowBytes b.1 b.2 := fun b hb ↦
    List.rel_of_pairwise_cons hda.2 (hOm b hb)
  have hcoff : ∀ q, InRange (c.a + BitVec.ofNat 64 coarseOff) indexBytes q → InRange c.a gpowBytes q :=
    fun q hq ↦ coarse_sub hq
  refine ⟨hdf', σ', hc, ?_⟩
  -- The new blocks: live, apart.
  have hpos' : ∀ b ∈ N, 0 < b.2 := fun b hb ↦ by
    obtain ⟨e1, he1, hs1⟩ := hinv.coarse_wf.pow
    have : 0 < u.slots.size := by rw [hs1]; exact Nat.two_pow_pos _
    simp only [N, IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> dsimp only <;> omega
  have hNl : ∀ b ∈ N, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inr hb)
  have hlive : BlocksLive σ' d'.dmem N := fun b hb ↦
    ⟨hNl b hb, (hrt.2.2.1.2.2 b (hNl b hb)).1, (hrt.2.2.1.2.2 b (hNl b hb)).2.1⟩
  have hNp : N.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
    simp only [N, IndexHdr.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    have h1 : (hc.slots, 16 * u.slots.size) ∈ N := by simp [N, IndexHdr.blocks]
    have h2 : (hc.tags, u.slots.size) ∈ N := by simp [N, IndexHdr.blocks]
    refine apart_of_live hrt.2.2.1.2.1 (hNl _ h1) (hNl _ h2) fun he ↦ ?_
    have := hpos' _ h2
    simp only [Prod.mk.injEq] at he
    dsimp only at this
    omega
  refine cr.call C hr hrt (fun q hq ↦ ⟨hq, .inr hq⟩) (P := P) (O := O) (N := N) (Q := [])
    (fun q hq ↦ hq.elim (fun hq ↦ .inl (hcoff q hq)) .inr)
    (fun q hq ha ho ↦ hq.elim (fun hq ↦ hown q ⟨_, List.mem_singleton_self _, hq⟩ ho)
      fun ⟨b, hb, hq⟩ ↦ not_inRange_of_apart hanw (hda.1 b (List.mem_cons_of_mem _ (hOm b hb)))
        (hgO b hb) ha hq)
    (coarse_suffix h t) (by simp [GPowHdr.blocks, P, N]) ?_ hinv hlive hswap hmv hNp hhk
  refine GPowAt.recoarse cr.gp ⟨fun r hr' ↦ cr.disj.1 r (List.mem_cons_of_mem _ hr'),
    (List.pairwise_cons.mp cr.disj.2).2⟩ ?_ hidx
  · intro q hq80 hq
    refine hrt.2.2.2.1 q fun h' ↦ ?_
    have hstk : ¬ InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := fun hs ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact not_inRange_of_apart C.stk_noWrap hanw C.stk_a hs hq
      · exact not_inRange_of_apart C.stk_noWrap (hd.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hPm b hb))))
          (List.rel_of_pairwise_cons hd.2 (List.mem_cons_of_mem _ (hPm b hb))) hs hq
    rcases h' with h' | h' | h' | h'
    · rcases hq with hq | ⟨b, hb, hq⟩
      · exact cr.own q ⟨_, List.mem_singleton_self _, hq⟩ h'
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact cr.fr.2.2.1.1 b (cr.live b (by rw [coarse_suffix]; exact hPm b hb)).1 i hi h'
    · exact hstk (scratch_sub C hr h')
    · rcases h' with h' | ⟨b, hb, h'⟩
      · exact hq80 h'
      · rcases hq with hq | ⟨b', hb', hq⟩
        · exact not_inRange_of_apart hanw (hda.1 b (List.mem_cons_of_mem _ (hOm b hb)))
            (hgO b hb) hq h'
        · exact not_inRange_of_apart (hda.1 b' (List.mem_cons_of_mem _ (hPm b' hb')))
            (hda.1 b (List.mem_cons_of_mem _ (hOm b hb))) (hPO b' hb' b hb) hq h'
    · rcases hq with hq | ⟨b, hb, hq⟩
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact not_isNone_of_isSome (cr.map i hi) h'
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        exact not_isNone_of_isSome
          ((cr.live b (by rw [coarse_suffix]; exact hPm b hb)).2.1 i hi) h'

end Carry

end

end ProverX64V3Clmul.Hints.ExtendProof
