module

public import ProverX64V3Clmul.Hints.Extend.Ret

/-!
# `GPow::extend`: a stride stored

`GPowAt.push`: the stride `p` stored at `strides[len]`, with room, and the length `len + 1`: the
`GPow` holds `withStride t p`.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters

public section

/-- A byte at offsets `[o, o + m)` of a non-wrapping range of `n ≥ o + m` bytes, as numbers. -/
theorem off_iff {a q : BitVec 64} {n o m : Nat} (ha : NoWrap a n) (h : o + m ≤ n) (hm : 0 < m) :
    InRange (a + BitVec.ofNat 64 o) m q ↔ a.toNat + o ≤ q.toNat ∧ q.toNat < a.toNat + o + m := by
  unfold NoWrap at ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega),
    toNat_add_of_lt (by omega)]

/-- The address of stride `j`. -/
abbrev eltAt (h : GPowHdr) (j : Nat) : BitVec 64 := h.strides + BitVec.ofNat 64 (8 * j)

/-- The strides' block of a table, its first block. -/
theorem strides_mem (h : GPowHdr) (t : GPow) : (h.strides, 8 * h.cap.toNat) ∈ h.blocks t := by
  simp [GPowHdr.blocks]

/-- **A stride stored** with room for it, and the length one more. -/
theorem GPowAt.push {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} {p : K}
    (hg : GPowAt d a h t) (hdisj : Disjoint ((a, gpowBytes) :: h.blocks t))
    (hL : t.strides.size < h.cap.toNat)
    (hag : ∀ q, (InRange a gpowBytes q ∨ InRegions (h.blocks t) q) → ¬ InRange (a + 16#64) 8 q →
      ¬ InRange (eltAt h t.strides.size) 8 q → d'.get? q = d.get? q)
    (hlen : WordAt d' (a + 16#64) 8 (t.strides.size + 1))
    (hp : WordAt d' (eltAt h t.strides.size) 8 p.lane.toNat) :
    GPowAt d' a h (withStride t p) := by
  obtain ⟨hv, hc, hs, hi, hco, hf, hfw⟩ := hg
  set L := t.strides.size with hLdef
  have hanw : NoWrap a gpowBytes := hdisj.1 _ List.mem_cons_self
  -- The blocks: the strides' first, then the indices' (`tl`).
  set tl := IndexHdr.blocks h.index t.index.slots.size ++ IndexHdr.blocks h.coarse t.coarse.slots.size
    with htl
  have hbs : h.blocks t = (h.strides, 8 * h.cap.toNat) :: tl := by
    simp [GPowHdr.blocks, htl]
  rw [hbs] at hdisj
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) := hdisj.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have has : Apart a gpowBytes h.strides (8 * h.cap.toNat) :=
    List.rel_of_pairwise_cons hdisj.2 List.mem_cons_self
  have hp2 := (List.pairwise_cons.mp hdisj.2).2
  -- A byte of the element is a byte of the strides' block.
  have hel : ∀ q, InRange (eltAt h L) 8 q → InRange h.strides (8 * h.cap.toNat) q := fun q hq ↦
    inRange_sub (by omega) hq
  have hA : ∀ q, InRange a gpowBytes q → ¬ InRange (eltAt h L) 8 q := fun q hq he ↦
    not_inRange_of_apart hanw hsnw has hq (hel q he)
  have hB : ∀ b ∈ tl, ∀ q, InRange b.1 b.2 q →
      ¬ InRange (eltAt h L) 8 q ∧ ¬ InRange (a + 16#64) 8 q := fun b hb q hq ↦ by
    have hbnw := hdisj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    refine ⟨fun he ↦ not_inRange_of_apart hsnw hbnw ((List.pairwise_cons.mp hp2).1 b hb)
      (hel q he) hq, fun he ↦ ?_⟩
    have h16 : InRange a gpowBytes q := inRange_sub (o := 16) (by decide) he
    exact not_inRange_of_apart hanw hbnw
      (List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ hb)) h16 hq
  have hlo : ∀ o m, 0 < m → 24 ≤ o → o + m ≤ gpowBytes → ∀ q, InRange (a + BitVec.ofNat 64 o) m q →
      d'.get? q = d.get? q := fun o m hm0 ho hm q hq ↦ by
    refine hag q (.inl (inRange_sub hm hq)) (fun h16 ↦ ?_) (hA q (inRange_sub hm hq))
    rw [off_iff hanw hm (by omega)] at hq
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_iff hanw (by decide) (by decide)] at h16
    omega
  have hidx : ∀ (o : Nat) (hd : IndexHdr) (u : Index), o + indexBytes ≤ gpowBytes → 24 ≤ o →
      (∀ b ∈ hd.blocks u.slots.size, b ∈ tl) →
      IndexAt d (a + BitVec.ofNat 64 o) hd u → IndexAt d' (a + BitVec.ofNat 64 o) hd u :=
    fun o hd u ho ho' hbs' hia ↦ IndexAt.of_agree hia fun q hq ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact hlo o indexBytes (by decide) ho' ho q hq
      · obtain ⟨n1, n2⟩ := hB b (hbs' b hb) q hq
        exact hag q (.inr ⟨b, by rw [hbs]; exact List.mem_cons_of_mem _ (hbs' b hb), hq⟩) n2 n1
  have hsz : (withStride t p).strides.size = L + 1 := by simp [withStride, hLdef]
  -- The header's capacity and pointer words.
  have hw : ∀ o v, o + 8 ≤ 16 → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ hw.of_agree fun i hi ↦ by
    have hq : InRange (a + BitVec.ofNat 64 o) 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      inRange_off0 hi
    refine hag _ (.inl (inRange_sub (by simp only [gpowBytes]; omega) hq)) (fun h16 ↦ ?_)
      (hA _ (inRange_sub (by simp only [gpowBytes]; omega) hq))
    rw [off_iff hanw (by simp only [gpowBytes]; omega) (by decide)] at hq
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_iff hanw (by decide) (by decide)] at h16
    omega
  obtain ⟨hv0, hv8, -, -⟩ := hv
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hc, fun j hj ↦ ?_, hidx indexOff h.index t.index (by decide) (by decide)
    (fun b hb ↦ List.mem_append_left _ hb) hi, hidx coarseOff h.coarse t.coarse (by decide)
    (by decide) (fun b hb ↦ List.mem_append_right _ hb) hco, by simpa [withStride] using hf,
    fun i hi' ↦ ?_⟩
  · have := hw 0 _ (by decide) (by rwa [BitVec.add_zero])
    rwa [BitVec.add_zero] at this
  · exact hw 8 _ (by decide) hv8
  · rw [hsz]; exact hlen
  · rw [hsz]; show L + 1 ≤ h.cap.toNat; omega
  · rw [hsz] at hj
    simp only [withStride]
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [Array.getElem_push_lt hjL]
      refine (hs j hjL).of_agree fun i hi ↦ ?_
      have hq : InRange h.strides (8 * h.cap.toNat) (eltAt h j + BitVec.ofNat 64 i) :=
        inRange_off (by omega)
      refine hag _ (.inr ⟨_, by rw [hbs]; exact List.mem_cons_self, hq⟩) (fun h16 ↦ ?_) (fun he ↦ ?_)
      · exact not_inRange_of_apart hanw hsnw has (inRange_sub (o := 16) (by decide) h16) hq
      · rw [off_iff hsnw (by omega) (by decide)] at he
        rw [ProverX64V3Clmul.Runtime.inRange_iff hsnw] at hq
        rw [show eltAt h j + BitVec.ofNat 64 i = h.strides + BitVec.ofNat 64 (8 * j + i) from
          add_off _ _ _, toNat_add_of_lt (by unfold NoWrap at hsnw; omega)] at he
        omega
    · obtain rfl : j = L := by omega
      rw [Array.getElem_push_eq]
      exact hp
  · simp only [withStride] at hi' ⊢
    have hi64 : i < 64 := hf ▸ hi'
    exact (hfw i hi').of_agree fun k hk ↦
      hlo (firstOff + 8 * i) 8 (by decide) (by simp only [firstOff]; omega)
        (by simp only [firstOff, gpowBytes]; omega) _ (inRange_off0 hk)

end

end ProverX64V3Clmul.Hints.ExtendProof
