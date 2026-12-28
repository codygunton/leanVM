module

public import ProverX64V3Clmul.Hints.Contract
import ProverX64V3Clmul.Execute.ExecOnce.Steps1
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Runtime.DispatchRt
import ProverX64V3Clmul.Runtime.Common

/-!
# `memcpy` in `execute_once` (x86-64): the runtime across it, and a `GPow` copied

- `memcpy_ret`: `memcpy`'s return as an `RtPost` that leaves the runtime as it was, with the bytes copied;
- `GPowAt.of_copy`: a `GPow` at another place in the same blocks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`memcpy`'s return** from RSP's `S` bytes of stack: an `RtPost` that leaves the runtime at `σ`,
its destination none of the runtime's bytes or of its GOT slots'; the bytes copied, off the
callee's stack, from a mapped source; memory changed nowhere else. -/
theorem memcpy_ret [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (hpre : RtPre rt S σ m) (h : UpToScratch S MemcpyPost m m')
    (hsrc : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat)
    (hown : ∀ a, InRange (reg m .rdi) (reg m .rdx).toNat a → ¬ σ.own a)
    (hgot : GotApart (reg m .rdi) (reg m .rdx).toNat)
    (hscr : ∀ i < (reg m .rdx).toNat, ¬ scratch m S (reg m .rdi + BitVec.ofNat 64 i)) :
    RtPost rt S σ σ (InRange (reg m .rdi) (reg m .rdx).toNat) m m' ∧
      (∀ i < (reg m .rdx).toNat, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)) ∧
      SameOutside m.dmem m'.dmem
        (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hsc⟩, hk⟩ := h
  obtain ⟨-, hinv, hla, hsr, hgs, hgo⟩ := hpre
  have hso : SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) := fun p hp ↦
    (hsc p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h))
  have hnot : ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hso p fun h ↦
    h.elim (fun h ↦ hown p h hp) fun h ↦ hsr p (scratchRet_of_scratch' h) hp
  refine ⟨⟨⟨hsv.1, fun p _ h ↦ hk p h⟩, rt.inv_frame σ _ _ hinv hnot,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hso p fun h ↦ hp ?_,
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso
        fun l hl i hi h ↦ h.elim (hgot l hl i hi) fun h ↦
          hgo l hl i hi (scratchRet_of_scratch' h), rfl, rfl⟩, fun i hi ↦ ?_, hso⟩
  · exact h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)
  · refine (hsc _ (hscr i hi)).trans ?_
    have h1 := hb i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
    have h2 := hsrc i hi
    show dd.get? _ = _
    rw [h1]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    rw [hv]
    rfl

end

end ProverX64V3Clmul.Execute.ExecOnce

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

public section

/-- `b + o + i` is `b + (o + i)`. -/
private theorem add_off (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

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
  IndexAt.of_words h (fun j _ hj hw ↦ wordAt_of_copy hc hw (by simp only [indexBytes]; omega)) hb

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

end ProverX64V3Clmul.Hints
