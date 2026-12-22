module

public import ProverX64V3Clmul.Hints.Insert.Facts

/-!
# Memory of an `Index` after a store (x86-64)

`IndexAt.place_of`: the `Index` after `place`, from its parts in memory (the two headers, the
length, each slot, the tags). `wordAt_of_bytes`: a word of `n ≤ 8` bytes written by the executor.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Hints ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Parameters ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr

public section

/-- The sum of a number's first `n` base-256 digits, each at its place, is the number modulo
`256^n`. -/
theorem digits_sum (v : Nat) : ∀ n,
    ((List.range n).map fun i ↦ v / 256 ^ i % 256 * 256 ^ i).sum = v % 256 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, digits_sum v n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (v / 256 ^ n % 256)]

/-- A little-endian word of `n` bytes, the low bytes of `v`. -/
theorem wordAt_of_bytes {d : DataMem} {a v : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (byteOf v))) : WordAt d a n (v.toNat % 256 ^ n) := by
  have hget : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i) := fun i hi ↦ by
    have := h i (by simp [hi])
    rw [List.getElem_map, List.getElem_range] at this
    exact this
  refine ⟨fun i hi ↦ by rw [hget i hi]; rfl, ?_⟩
  unfold wordOf
  rw [← digits_sum]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [hget i (List.mem_range.mp hi), Option.getD_some, byteOf, UInt8.toNat_ofNat',
    show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]

/-- **The `Index` after `place`** from its parts: the headers, the length plus one, slot `p` the
new entry and every other slot as before, the tags with the key's bit set. -/
theorem IndexAt.place_of {d : DataMem} {a : BitVec 64} {hc : IndexHdr} {t : Index} {x : K}
    {kk : Nat} (hs : VecHdrAt d a ⟨BitVec.ofNat 64 t.slots.size, hc.slots⟩ t.slots.size)
    (ht : VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 t.slots.size, hc.tags⟩ t.slots.size)
    (hl : WordAt d (a + 48#64) 8 (t.len + 1))
    (hsl : ∀ i (hi : i < t.slots.size), SlotAt d (hc.slots + BitVec.ofNat 64 (16 * i))
      (if i = Index.vacant t.slots t.slots.size (home t.slots.size x).1 then (x, kk)
        else t.slots[i]))
    (hts : t.tags.size = t.slots.size)
    (htb : BytesAt d hc.tags (tagged t x).tags.toList) :
    IndexAt d a hc (t.place x kk) := by
  have hsz : (t.place x kk).slots.size = t.slots.size := by
    simp only [Index.place, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  refine ⟨by rw [hsz]; exact hs, by rw [hsz]; exact ht, hl, fun i hi ↦ ?_, ?_, htb⟩
  · rw [hsz] at hi
    have := hsl i hi
    have e : (t.place x kk).slots[i] =
        if i = Index.vacant t.slots t.slots.size (home t.slots.size x).1 then (x, kk)
        else t.slots[i] := by
      simp only [Index.place, Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds]
      by_cases he : Index.vacant t.slots t.slots.size (home t.slots.size x).1 = i
      · rw [ite_eq_left he, ite_eq_left he.symm]
      · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
    rw [e]
    exact this
  · rw [hsz]
    simp only [Index.place, Array.size_modify]
    exact hts

/-- The address `b + o` as a number, below `2^64`. -/
theorem toNat_off {b : BitVec 64} {o : Nat} (h : b.toNat + o < 2 ^ 64) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt h

/-- **An `Index` after the probe's store**: from `t0` (`tc`, its tag bit maybe set) in `d`, memory
changed only at the length, at slot `p` (its 12 bytes) and at the tag byte of the home slot, which
hold the length plus one, the entry and the tag with the bit set; `p` the probe's empty slot. -/
theorem IndexAt.store {d d' : DataMem} {a : BitVec 64} {hc : IndexHdr} {tc t0 : Index} {x : K}
    {kk p : Nat} (hd : IndexAt d a hc t0) (hs0 : t0.slots = tc.slots)
    (htag0 : ∀ i, i ≠ (home tc.slots.size x).1 → t0.tags[i]? = tc.tags[i]?)
    (hts : tc.tags.size = tc.slots.size)
    (hp : p = Index.vacant tc.slots tc.slots.size (home tc.slots.size x).1)
    (hpn : p < tc.slots.size) (hhn : (home tc.slots.size x).1 < tc.slots.size)
    (hA : a.toNat + 56 ≤ 2 ^ 64) (hS : hc.slots.toNat + 16 * tc.slots.size ≤ 2 ^ 64)
    (hT : hc.tags.toNat + tc.slots.size ≤ 2 ^ 64)
    (hAS : a.toNat + 56 ≤ hc.slots.toNat ∨ hc.slots.toNat + 16 * tc.slots.size ≤ a.toNat)
    (hAT : a.toNat + 56 ≤ hc.tags.toNat ∨ hc.tags.toNat + tc.slots.size ≤ a.toNat)
    (hST : hc.slots.toNat + 16 * tc.slots.size ≤ hc.tags.toNat ∨
      hc.tags.toNat + tc.slots.size ≤ hc.slots.toNat)
    (hag : ∀ q, ¬ InRange (a + 48#64) 8 q → ¬ InRange (hc.slots + BitVec.ofNat 64 (16 * p)) 12 q →
      q ≠ hc.tags + BitVec.ofNat 64 (home tc.slots.size x).1 → d'.get? q = d.get? q)
    (hlen : WordAt d' (a + 48#64) 8 (tc.len + 1))
    (hslot : SlotAt d' (hc.slots + BitVec.ofNat 64 (16 * p)) (x, kk))
    (htag : d'.get? (hc.tags + BitVec.ofNat 64 (home tc.slots.size x).1) =
      some ((tagged tc x).tags[(home tc.slots.size x).1]!)) :
    IndexAt d' a hc (tc.place x kk) := by
  obtain ⟨hsv, htv, -, hslv, htsz, htb⟩ := hd
  rw [hs0] at hsv htv hslv htsz
  set n := tc.slots.size
  set hh := (home n x).1
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  -- The header's first 48 bytes keep their values.
  have hhdr : ∀ q, InRange a 48 q → d'.get? q = d.get? q := fun q hq ↦ by
    rw [Runtime.inRange_iff (by omega)] at hq
    refine hag q ?_ ?_ ?_
    · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]; omega
    · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]; omega
    · intro he; rw [he, toNat_off (by omega)] at hq; omega
  refine IndexAt.place_of (VecHdrAt.of_agree hsv fun q hq ↦ hhdr q ?_)
    (VecHdrAt.of_agree htv fun q hq ↦ hhdr q (inRange_sub (o := 24) (by decide) hq)) hlen
    (fun i hi ↦ ?_) hts ?_
  · rw [Runtime.inRange_iff (by omega)] at hq; rw [Runtime.inRange_iff (by omega)]; omega
  · -- Slot `i`: the entry at `p`, else as before.
    by_cases hip : i = Index.vacant tc.slots n hh
    · rw [ite_eq_left hip, hip, ← hp]
      exact hslot
    · rw [ite_eq_right hip]
      have hi' : i ≠ p := by rw [hp]; exact hip
      obtain ⟨h1, h2⟩ := hslv i (by omega)
      have hq : ∀ j < 12, d'.get? (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) =
          d.get? (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
        have ht : (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j).toNat =
            hc.slots.toNat + 16 * i + j := by
          rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
        refine hag _ ?_ ?_ ?_
        · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), ht]; omega
        · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), ht]
          omega
        · intro he
          have := congrArg BitVec.toNat he
          rw [ht, toNat_off (by omega)] at this
          omega
      refine ⟨h1.of_agree fun j hj ↦ hq j (by omega), h2.of_agree fun j hj ↦ ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hq (8 + j) (by omega)
  · -- The tags: the home slot's byte with the bit, the others as before.
    intro i hi
    simp only [tagged, Array.length_toList, Array.size_modify] at hi
    have hin : i < n := by omega
    by_cases hih : i = hh
    · subst hih
      rw [htag]
      congr 1
      rw [Array.getElem_toList, getElem!_of_getElem? (Array.getElem?_eq_getElem _)]
    · have hb := htb i (by simp only [Array.length_toList]; omega)
      have ha : d'.get? (hc.tags + BitVec.ofNat 64 i) = d.get? (hc.tags + BitVec.ofNat 64 i) := by
        refine hag _ ?_ ?_ ?_
        · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega),
            toNat_off (by omega)]; omega
        · rw [Runtime.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega),
            toNat_off (by omega)]; omega
        · intro he
          have := congrArg BitVec.toNat he
          rw [toNat_off (by omega), toNat_off (by omega)] at this
          omega
      rw [ha, hb]
      congr 1
      have e1 := htag0 i hih
      simp only [tagged, Array.getElem_toList]
      rw [Array.getElem_modify_of_ne (Ne.symm hih)]
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at e1
      exact Option.some.inj e1

/-- An `Index` with other tags, of the same size, in memory. -/
theorem IndexAt.of_tags {d : DataMem} {a : BitVec 64} {hc : IndexHdr} {t t' : Index}
    (h1 : VecHdrAt d a ⟨BitVec.ofNat 64 t.slots.size, hc.slots⟩ t.slots.size)
    (h2 : VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 t.slots.size, hc.tags⟩ t.slots.size)
    (h3 : WordAt d (a + 48#64) 8 t.len)
    (h4 : ∀ i (hi : i < t.slots.size), SlotAt d (hc.slots + BitVec.ofNat 64 (16 * i)) t.slots[i])
    (hs : t'.slots = t.slots) (hl : t'.len = t.len)
    (hsz : t'.tags.size = t.slots.size) (hb : BytesAt d hc.tags t'.tags.toList) :
    IndexAt d a hc t' := by
  obtain ⟨s', tg', l'⟩ := t'
  obtain ⟨s, tg, l⟩ := t
  simp only at hs hl hsz hb
  subst hs hl
  exact ⟨h1, h2, h3, h4, hsz, hb⟩

/-- **An `Index` after the tag bit's store**: memory changed only at the home slot's tag byte. -/
theorem IndexAt.tag {d d' : DataMem} {a : BitVec 64} {hc : IndexHdr} {tc : Index} {x : K}
    (hd : IndexAt d a hc tc) (hhn : (home tc.slots.size x).1 < tc.slots.size)
    (hA : a.toNat + 56 ≤ 2 ^ 64) (hS : hc.slots.toNat + 16 * tc.slots.size ≤ 2 ^ 64)
    (hT : hc.tags.toNat + tc.slots.size ≤ 2 ^ 64)
    (hAS : a.toNat + 56 ≤ hc.slots.toNat ∨ hc.slots.toNat + 16 * tc.slots.size ≤ a.toNat)
    (hAT : a.toNat + 56 ≤ hc.tags.toNat ∨ hc.tags.toNat + tc.slots.size ≤ a.toNat)
    (hST : hc.slots.toNat + 16 * tc.slots.size ≤ hc.tags.toNat ∨
      hc.tags.toNat + tc.slots.size ≤ hc.slots.toNat)
    (hag : ∀ q, q ≠ hc.tags + BitVec.ofNat 64 (home tc.slots.size x).1 → d'.get? q = d.get? q)
    (htag : d'.get? (hc.tags + BitVec.ofNat 64 (home tc.slots.size x).1) =
      some ((tagged tc x).tags[(home tc.slots.size x).1]!)) :
    IndexAt d' a hc (tagged tc x) := by
  have hd' := hd
  obtain ⟨hsv, htv, hlv, hslv, htsz, htb⟩ := hd
  set n := tc.slots.size
  set hh := (home n x).1
  have hT0 : ∀ q, (∀ i < n, q ≠ hc.tags + BitVec.ofNat 64 i) → d'.get? q = d.get? q := fun q h ↦
    hag q (h hh hhn)
  have hoff : ∀ q, (q.toNat < hc.tags.toNat ∨ hc.tags.toNat + n ≤ q.toNat) →
      ∀ i < n, q ≠ hc.tags + BitVec.ofNat 64 i := fun q hq i hi he ↦ by
    rw [he, toNat_off (by omega)] at hq; omega
  have hhdr : ∀ q, InRange a 56 q → d'.get? q = d.get? q := fun q hq ↦ by
    rw [Runtime.inRange_iff (by omega)] at hq
    exact hT0 q (hoff q (by omega))
  have hsv' := VecHdrAt.of_agree hsv fun q hq ↦ hhdr q (by
    rw [Runtime.inRange_iff (by omega)] at hq; rw [Runtime.inRange_iff (by omega)]; omega)
  have htv' := VecHdrAt.of_agree htv fun q hq ↦ hhdr q (inRange_sub (o := 24) (by decide) hq)
  have hlv' := WordAt.of_agreeIn (o := 48) (N := 56) hlv (by decide) hhdr
  have hslv' : ∀ i (hi : i < n), SlotAt d' (hc.slots + BitVec.ofNat 64 (16 * i)) tc.slots[i] :=
    fun i hi ↦ by
      obtain ⟨h1, h2⟩ := hslv i hi
      have hq : ∀ j < 12, d'.get? (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) =
          d.get? (hc.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
        refine hT0 _ (hoff _ ?_)
        rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
        omega
      refine ⟨h1.of_agree fun j hj ↦ hq j (by omega), h2.of_agree fun j hj ↦ ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hq (8 + j) (by omega)
  have htsz' : (tagged tc x).tags.size = tc.slots.size := by
    rw [tagged_tags, Array.size_modify]
    exact htsz
  refine IndexAt.of_tags (t := tc) hsv' htv' hlv' hslv' (tagged_slots tc x)
    (tagged_len tc x) htsz' fun i hi ↦ ?_
  rw [Array.length_toList, htsz'] at hi
  by_cases hih : i = hh
  · subst hih
    rw [htag, Array.getElem_toList, getElem!_of_getElem? (Array.getElem?_eq_getElem _)]
  · have hb := htb i (by rw [Array.length_toList]; omega)
    rw [hag _ (fun he ↦ hih (by
      have := congrArg BitVec.toNat he
      rw [toNat_off (by omega), toNat_off (by omega)] at this
      omega)), hb]
    congr 1
    simp only [Array.getElem_toList, tagged_tags]
    rw [Array.getElem_modify_of_ne (Ne.symm hih)]

end

end ProverX64V3Clmul.Hints.Insert
