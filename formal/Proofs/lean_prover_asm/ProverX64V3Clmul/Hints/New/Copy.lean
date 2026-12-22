module

public import ProverX64V3Clmul.Hints.New.Run

/-!
# `GPow::new`: the table before `extend`, and copies

- `base`: `GPow::new`'s table before it grows (`GPow.new upto = base.growTo upto`), sound.
- `bytes_sub`: part of a copy is a copy.
- `IndexAt.of_copy`, `GPowAt.of_copy`: an `Index`, a `GPow` copied, their blocks kept.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Hints.ExtendProof (add_off wordAt_of_copy)

@[expose] public section

/-- `GPow::new`'s table before it grows: `g^0` in `coarse`. -/
def base : GPow :=
  ⟨#[1], Array.ofFn (fun i : Fin stride ↦ g ^ i.val), Index.new, Index.new.insert 1 0⟩

end

public section

theorem new_eq (upto : Nat) : GPow.new upto = base.growTo upto := rfl

/-- **The table before it grows is sound.** -/
theorem base_inv : base.Inv := by
  obtain ⟨hwf0, hm0⟩ := Index.WF.new
  obtain ⟨hcw, hcm⟩ := hwf0.insert one_ne_zero (hm0 1) 0
  refine ⟨by simp [base], by simp [base], fun j hj ↦ ?_, by simp [base, stride_eq], fun i hi ↦ ?_,
    hwf0, fun y k h ↦ absurd h (hm0 y k), hcw, fun y k h ↦ ?_⟩
  · simp only [base, List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simp [base]
  · rw [base, getElem!_eq_getD, Array.getElem?_ofFn]
    simp [stride_eq, hi]
  · rcases (hcm y k).mp h with h | ⟨rfl, rfl⟩
    · exact absurd h (hm0 y k)
    · simp [base]

/-- **Part of a copy** is a copy. -/
theorem bytes_sub {d d' : DataMem} {a a' : BitVec 64} {N o n : Nat}
    (hc : BytesAt d' a' (bytesOf d a N)) (h : o + n ≤ N) :
    BytesAt d' (a' + BitVec.ofNat 64 o) (bytesOf d (a + BitVec.ofNat 64 o) n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  have := hc (o + i) (by simp only [bytesOf, List.length_map, List.length_range]; omega)
  rw [add_off, this]
  simp only [bytesOf, List.getElem_map, List.getElem_range, add_off]

/-- **An `Index` copied**, its blocks kept. -/
theorem IndexAt.of_copy {d d' : DataMem} {a a' : BitVec 64} {hd : IndexHdr} {t : Index}
    (h : IndexAt d a hd t) (hc : BytesAt d' a' (bytesOf d a indexBytes))
    (hb : ∀ p, InRegions (hd.blocks t.slots.size) p → d'.get? p = d.get? p) : IndexAt d' a' hd t := by
  obtain ⟨⟨s0, s8, s16, sl⟩, ⟨t0, t8, t16, tl⟩, hl, hsl, hts, htb⟩ := h
  have w : ∀ o v, o + 8 ≤ indexBytes → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a' + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ wordAt_of_copy hc hw ho
  have e0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  refine ⟨⟨?_, w 8 _ (by decide) s8, w 16 _ (by decide) s16, sl⟩, ⟨?_, ?_, ?_, tl⟩,
    w 48 _ (by decide) hl, fun i hi ↦ ?_, hts, fun i hi ↦ ?_⟩
  · rw [e0 a'] ; exact w 0 _ (by decide) (by rwa [← e0 a])
  · exact w 24 _ (by decide) t0
  · rw [add_off]; exact w (24 + 8) _ (by decide) (add_off a 24 8 ▸ t8)
  · rw [add_off]; exact w (24 + 16) _ (by decide) (add_off a 24 16 ▸ t16)
  · obtain ⟨h1, h2⟩ := hsl i hi
    have hreg : ∀ j, j < 12 → InRegions (hd.blocks t.slots.size)
        (hd.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := fun j hj ↦
      InRegions.of_mem (r := (hd.slots, 16 * t.slots.size)) (by simp [IndexHdr.blocks])
        (inRange_off (by omega))
    refine ⟨h1.of_agree fun j hj ↦ hb _ (hreg j (by omega)), h2.of_agree fun j hj ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (hreg (8 + j) (by omega))
  · simp only [Array.length_toList] at hi
    rw [← htb i (by simpa using hi)]
    exact hb _ (InRegions.of_mem (r := (hd.tags, t.slots.size)) (by simp [IndexHdr.blocks])
      (inRange_off0 (by omega)))

/-- **A `GPow` copied**, its blocks kept. -/
theorem GPowAt.of_copy {d d' : DataMem} {a a' : BitVec 64} {hd : GPowHdr} {t : GPow}
    (h : GPowAt d a hd t) (hc : BytesAt d' a' (bytesOf d a gpowBytes))
    (hb : ∀ p, InRegions (hd.blocks t) p → d'.get? p = d.get? p) : GPowAt d' a' hd t := by
  obtain ⟨⟨v0, v8, v16, vl⟩, hcap, hs, hi, hco, hf, hfw⟩ := h
  have w : ∀ o v, o + 8 ≤ gpowBytes → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a' + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ wordAt_of_copy hc hw ho
  have e0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  have hsm : (hd.strides, 8 * hd.cap.toNat) ∈ hd.blocks t := by simp [GPowHdr.blocks]
  refine ⟨⟨?_, w 8 _ (by decide) v8, w 16 _ (by decide) v16, vl⟩, hcap, fun j hj ↦ ?_,
    IndexAt.of_copy hi (bytes_sub hc (by decide)) fun p hp ↦ hb p ?_,
    IndexAt.of_copy hco (bytes_sub hc (by decide)) fun p hp ↦ hb p ?_, hf, fun i hi' ↦ ?_⟩
  · rw [e0 a']; exact w 0 _ (by decide) (by rwa [← e0 a])
  · have hlc : t.strides.size ≤ hd.cap.toNat := vl
    exact (hs j hj).of_agree fun i hi ↦ hb _ ⟨_, hsm, inRange_off (by omega)⟩
  · obtain ⟨r, hr, hq⟩ := hp
    exact ⟨r, by simp [GPowHdr.blocks, hr], hq⟩
  · obtain ⟨r, hr, hq⟩ := hp
    exact ⟨r, by simp [GPowHdr.blocks, hr], hq⟩
  · have hi64 : i < 64 := by rw [← hf]; exact hi'
    exact w _ _ (by simp only [firstOff, gpowBytes]; omega) (hfw i hi')

end

end ProverX64V3Clmul.Hints.NewProof
