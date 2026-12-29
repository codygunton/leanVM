module

public import ProverX64V3Clmul.Hints.Extend.GrowDef
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew

/-!
# Part of `Copy` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.New.Copy`:
`bytes_sub`, `of_copy`, `of_copy`, `of_words`.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Hints.ExtendProof (add_off wordAt_of_copy)

public section

/-- **Part of a copy** is a copy. -/
theorem bytes_sub {d d' : DataMem} {a a' : BitVec 64} {N o n : Nat}
    (hc : BytesAt d' a' (bytesOf d a N)) (h : o + n ≤ N) :
    BytesAt d' (a' + BitVec.ofNat 64 o) (bytesOf d (a + BitVec.ofNat 64 o) n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  have := hc (o + i) (by simp only [bytesOf, List.length_map, List.length_range]; omega)
  rw [add_off, this]
  simp only [bytesOf, List.getElem_map, List.getElem_range, add_off]

/-- **An `Index` whose words are copied**, its blocks kept. -/
theorem IndexAt.of_words {d d' : DataMem} {a a' : BitVec 64} {hd : IndexHdr} {t : Index}
    (h : IndexAt d a hd t) (w' : ∀ j v, j < 7 → WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 v →
      WordAt d' (a' + BitVec.ofNat 64 (8 * j)) 8 v)
    (hb : ∀ p, InRegions (hd.blocks t.slots.size) p → d'.get? p = d.get? p) : IndexAt d' a' hd t := by
  obtain ⟨⟨s0, s8, s16, sl⟩, ⟨t0, t8, t16, tl⟩, hl, hsl, hts, htb⟩ := h
  have w : ∀ o v, o ∈ [0, 8, 16, 24, 32, 40, 48] → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a' + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w' 0 v (by decide) hw
    · exact w' 1 v (by decide) hw
    · exact w' 2 v (by decide) hw
    · exact w' 3 v (by decide) hw
    · exact w' 4 v (by decide) hw
    · exact w' 5 v (by decide) hw
    · exact w' 6 v (by decide) hw
  have e0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x ↦ (BitVec.add_zero x).symm
  refine ⟨⟨?_, w 8 _ (by simp) s8, w 16 _ (by simp) s16, sl⟩, ⟨?_, ?_, ?_, tl⟩,
    w 48 _ (by simp) hl, fun i hi ↦ ?_, hts, fun i hi ↦ ?_⟩
  · rw [e0 a'] ; exact w 0 _ (by simp) (by rwa [← e0 a])
  · exact w 24 _ (by simp) t0
  · rw [add_off]; exact w (24 + 8) _ (by simp) (add_off a 24 8 ▸ t8)
  · rw [add_off]; exact w (24 + 16) _ (by simp) (add_off a 24 16 ▸ t16)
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

/-- **An `Index` copied**, its blocks kept. -/
theorem IndexAt.of_copy {d d' : DataMem} {a a' : BitVec 64} {hd : IndexHdr} {t : Index}
    (h : IndexAt d a hd t) (hc : BytesAt d' a' (bytesOf d a indexBytes))
    (hb : ∀ p, InRegions (hd.blocks t.slots.size) p → d'.get? p = d.get? p) : IndexAt d' a' hd t :=
  NewProof.IndexAt.of_words h (fun j _ hj hw ↦ wordAt_of_copy hc hw (by simp only [indexBytes]; omega)) hb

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
