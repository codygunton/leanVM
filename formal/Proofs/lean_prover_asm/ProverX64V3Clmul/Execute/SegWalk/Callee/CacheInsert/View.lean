module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Search
public import ProverX64V3Clmul.Execute.Links.TableRep

/-!
# The cache's insert (x86-64): the table as 16-byte entries

`CacheInsertSpec` gives an entry's first 12 bytes (`enc64`, the key and the exponent), the code moves all
16. The run holds the table as `RawTable UInt64 (Vector UInt8 8)`, an entry's value the 8 bytes after its key
(`Hash.enc16`); `lo` reads the exponent off them.

- `entries_of`: the entry's table so; `entries_to`: back to the contract's.
- `Tbl`: the table at `ctrl` in memory `d`, its map the contract's at every key but the inserted one.
- `Tbl.tab`: what the search reads (`Tab`); `Tbl.put`: a full bucket's value replaced.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hash (blkOf BlkN blkN_of block_ne bytes8 enc16)
open ProverX64V3Clmul.Execute.Links (withVal valMap rep_valMap valMap_full valMap_some rep_some setVal rep_setVal)

@[expose] public section

/-- The exponent in an entry's last 8 bytes. -/
def lo (x : Vector UInt8 8) : UInt32 :=
  UInt32.ofNat (x[0].toNat + 256 * x[1].toNat + 65536 * x[2].toNat + 16777216 * x[3].toNat)

/-- Bucket `i`'s last 8 bytes in `d`. -/
def last8 (d : DataMem) (ctrl : BitVec 64) (i : Nat) : Vector UInt8 8 :=
  Vector.ofFn fun j ↦ (d.get? (bucketAt ctrl 16 i + BitVec.ofNat 64 (8 + j.val))).getD 0

/-- The run's table. -/
abbrev CT := RawTable UInt64 (Vector UInt8 8)

/-- **The run's table at `a`, `ctrl` in memory `d`**: its entries' 16 bytes; it holds `gm`, which is the
contract's `mp` at every key but `key`. -/
structure Tbl (a ctrl : BitVec 64) (key : UInt64) (mp : UInt64 → Option UInt32) (g : CT)
    (gm : UInt64 → Option (Vector UInt8 8)) (d : DataMem) : Prop where
  tab : RawTableAtBy 16 (bytesE enc16) d a ctrl g
  rep : g.Rep ProverX64V3Clmul.Hash.hash64 gm
  rel : ∀ k, k ≠ key → (gm k).map lo = mp k

end

public section

theorem lo_byte (x : Vector UInt8 8) {j : Nat} (hj : j < 4) : UInt8.ofNat ((lo x).toNat / 256 ^ j) = x[j] := by
  have h0 := x[0].toNat_lt; have h1 := x[1].toNat_lt; have h2 := x[2].toNat_lt; have h3 := x[3].toNat_lt
  refine UInt8.toNat_inj.1 ?_
  rw [UInt8.toNat_ofNat', lo, UInt32.toNat_ofNat']
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.div_one] <;> omega

theorem lo_eq {x : Vector UInt8 8} {v : UInt32} (h : ∀ j (hj : j < 4), x[j] = UInt8.ofNat (v.toNat / 256 ^ j)) :
    lo x = v := by
  have hv := v.toNat_lt
  refine UInt32.toNat_inj.1 ?_
  rw [lo, UInt32.toNat_ofNat', h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.div_one]
  omega

theorem last8_get (d : DataMem) (ctrl : BitVec 64) (i : Nat) {j : Nat} (hj : j < 8) :
    (last8 d ctrl i)[j] = (d.get? (bucketAt ctrl 16 i + BitVec.ofNat 64 (8 + j))).getD 0 := by
  simp [last8]

theorem bytes8_len (k : UInt64) : (bytes8 k).length = 8 := by simp [bytes8]

theorem enc16_len (k : UInt64) (x : Vector UInt8 8) : (enc16 k x).length = 16 := by
  show (bytes8 k ++ x.toList).length = 16
  rw [List.length_append, bytes8_len, Vector.length_toList]

/-- **An entry's 16 bytes**: its key's word, its value the bytes after. -/
theorem entry_iff {d : DataMem} {b : BitVec 64} {k : UInt64} {x : Vector UInt8 8} : BytesAt d b (enc16 k x) ↔
    WordAt d b 8 k.toNat ∧ ∀ j (hj : j < 8), d.get? (b + BitVec.ofNat 64 (8 + j)) = some x[j] := by
  constructor
  · intro h
    have h' : BytesAt d b (bytes8 k ++ x.toList) := h
    refine ⟨⟨fun i hi ↦ ?_, ProverX64V3Clmul.Hash.wordOf_u64 h'⟩, fun j hj ↦ ?_⟩
    · rw [h i (by rw [enc16_len]; omega)]; rfl
    · rw [h (8 + j) (by rw [enc16_len]; omega)]
      simp only [enc16]
      rw [List.getElem_append_right (by rw [bytes8_len]; omega)]
      simp [bytes8_len]
  · rintro ⟨h1, h2⟩ i hi
    rw [enc16_len] at hi
    simp only [enc16]
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by rw [bytes8_len]; exact h8), h1.byte h8]
      simp [bytes8]
    · have := h2 (i - 8) (by omega)
      rw [show 8 + (i - 8) = i by omega] at this
      rw [this, List.getElem_append_right (by rw [bytes8_len]; omega)]
      simp [bytes8_len]

/-- The entry's table, its values the buckets' last 8 bytes. -/
theorem entries_of {d : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt64 UInt32} {mp : UInt64 → Option UInt32}
    (h : RawTableAtBy 16 (bytesE enc64) d a ctrl t) (hr : t.Rep foldHash64 mp) (key : UInt64)
    (hmap : ∀ i ≤ t.mask, t.Full i → Mapped d (bucketAt ctrl 16 i) 16) :
    Tbl a ctrl key mp (withVal t (last8 d ctrl)) (valMap t (last8 d ctrl)) d := by
  have hlen : ∀ k v, (enc64 k v).length = 12 := fun k v ↦ by simp [enc64, u64Bytes, u32Bytes]
  have hval : ∀ i ≤ t.mask, t.Full i → lo (last8 d ctrl i) = t.val i := fun i hi hf ↦ lo_eq fun j hj ↦ by
    have := h.elems i hi hf (8 + j) (by rw [hlen]; omega)
    rw [last8_get d ctrl i (by omega), this, Option.getD_some]
    simp only [enc64]
    rw [List.getElem_append_right (by simp [u64Bytes])]
    simp [u64Bytes, u32Bytes]
  refine ⟨⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, fun i hi hf ↦ ?_⟩, rep_valMap hr _, fun k _ ↦ ?_⟩
  · have hm := hmap i hi hf
    refine entry_iff.2 ⟨ProverAsm.Runtime.wordAt_of_digits (t.key i).toNat_lt fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have := h.elems i hi hf j (by rw [hlen]; omega)
      rw [this]
      simp only [enc64]
      rw [List.getElem_append_left (by simp [u64Bytes]; omega)]
      simp [u64Bytes, withVal]
    · show _ = some (last8 d ctrl i)[j]
      rw [last8_get d ctrl i hj]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hm (8 + j) (by omega))
      rw [hb]; rfl
  · cases hk : mp k with
    | none =>
      cases hx : valMap t (last8 d ctrl) k with
      | none => rfl
      | some x =>
        obtain ⟨i, hi, hf, rfl, -⟩ := valMap_some hx
        rw [hr.full i hi hf] at hk
        cases hk
    | some v =>
      obtain ⟨i, hi, hf, rfl, rfl⟩ := (rep_some hr).1 hk
      rw [valMap_full hr _ hi hf]
      exact congrArg some (hval i hi hf)

/-- **The contract's table**, the exponents read off. -/
theorem entries_to {d : DataMem} {a ctrl : BitVec 64} {g : CT} {gm : UInt64 → Option (Vector UInt8 8)}
    {mp' : UInt64 → Option UInt32} (h : RawTableAtBy 16 (bytesE enc16) d a ctrl g)
    (hr : g.Rep ProverX64V3Clmul.Hash.hash64 gm) (hmp : ∀ k, (gm k).map lo = mp' k) :
    RawTableAtBy 16 (bytesE enc64) d a ctrl (withVal g fun i ↦ lo (g.val i)) ∧
      (withVal g fun i ↦ lo (g.val i)).Rep foldHash64 mp' := by
  have hm : valMap g (fun i ↦ lo (g.val i)) = mp' := funext fun k ↦ by
    rw [← hmp]
    cases hk : gm k with
    | none =>
      cases hx : valMap g (fun i ↦ lo (g.val i)) k with
      | none => rfl
      | some x =>
        obtain ⟨i, hi, hf, rfl, -⟩ := valMap_some hx
        rw [hr.full i hi hf] at hk
        cases hk
    | some v =>
      obtain ⟨i, hi, hf, rfl, rfl⟩ := (rep_some hr).1 hk
      rw [valMap_full hr _ hi hf]
      rfl
  refine ⟨⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, fun i hi hf ↦ ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := entry_iff.1 (h.elems i hi hf)
    intro j hj
    have hj' : j < 12 := by
      have : (enc64 (g.key i) (lo (g.val i))).length = 12 := by simp [enc64, u64Bytes, u32Bytes]
      exact this ▸ hj
    show _ = some (enc64 (g.key i) (lo (g.val i)))[j]
    simp only [enc64]
    by_cases h8 : j < 8
    · rw [List.getElem_append_left (by simp [u64Bytes]; exact h8), h1.byte h8]
      simp [u64Bytes]
    · have := h2 (j - 8) (by omega)
      rw [show 8 + (j - 8) = j by omega] at this
      rw [this, List.getElem_append_right (by simp [u64Bytes]; omega), ← lo_byte (g.val i) (show j - 8 < 4 by omega)]
      simp [u64Bytes, u32Bytes]
  · have := rep_valMap hr fun i ↦ lo (g.val i)
    rw [hm] at this
    exact this

variable {a ctrl : BitVec 64} {key : UInt64} {mp : UInt64 → Option UInt32} {g : CT}
  {gm : UInt64 → Option (Vector UInt8 8)} {d d' : DataMem}

theorem Tbl.maskLt (h : Tbl a ctrl key mp g gm d) : g.mask < 2 ^ 64 :=
  lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.mask) (by decide)

/-- **A full bucket's value replaced**: memory changed only in bucket `I`'s last 8 bytes, which hold `x`. -/
theorem Tbl.put (h : Tbl a ctrl key mp g gm d) (hN : BlkN 16 ctrl g.mask) {I : Nat} (hI : I ≤ g.mask)
    (hf : g.Full I) (hk : g.key I = key)
    (hh : ∀ i < 32, ¬InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 8 (a + BitVec.ofNat 64 i))
    (hs : SameOutside d d' (InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 8)) (hkp : Kept d d') :
    RawTableAtBy 16 (bytesE enc16) d' a ctrl (setVal g I (last8 d' ctrl I)) ∧
      (setVal g I (last8 d' ctrl I)).Rep ProverX64V3Clmul.Hash.hash64
        (fun k ↦ if k = key then some (last8 d' ctrl I) else gm k) := by
  have hbn : NoWrap (bucketAt ctrl 16 I) 16 := hN.bk_noWrap hI
  have hin : ∀ {p}, InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 8 p → InRange (bucketAt ctrl 16 I) 16 p :=
    fun hp ↦ ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_part (o := 8) hbn (by decide) hp
  have hw : ∀ {o n v}, o + n ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by rw [addr_add]; exact hs _ (hh _ (by omega))
  refine ⟨⟨?_, hw (o := 8) (by decide) h.tab.mask, hw (o := 16) (by decide) h.tab.growth,
    hw (o := 24) (by decide) h.tab.items, h.tab.align, fun j hj ↦ ?_, fun i hi hfi ↦ ?_⟩, ?_⟩
  · have := h.tab.ptr
    rw [← BitVec.add_zero a] at this ⊢
    exact hw (o := 0) (by decide) this
  · have hj' : j < g.mask + 16 := hj
    rw [hs _ fun h' ↦ hN.ctrl_bk hI (by omega) (hin h')]
    exact h.tab.ctrlBytes j hj
  · by_cases hiI : i = I
    · subst hiI
      obtain ⟨h1, h2⟩ := entry_iff.1 (h.tab.elems i hi hf)
      show BytesAt d' _ (enc16 (g.key i) (if i = i then last8 d' ctrl i else g.val i))
      rw [ite_eq_left rfl]
      refine entry_iff.2 ⟨h1.of_agree fun j hj ↦ hs _ fun h' ↦ ?_, fun j hj ↦ ?_⟩
      · have hN1 : (bucketAt ctrl 16 i + BitVec.ofNat 64 8).toNat = (bucketAt ctrl 16 i).toNat + 8 :=
          toNat_add_ofNat _ _ (by unfold NoWrap at hbn; omega)
        rw [inRange_iff (by unfold NoWrap at hbn; omega), hN1,
          toNat_add_ofNat _ _ (by unfold NoWrap at hbn; omega)] at h'
        omega
      · rw [last8_get d' ctrl i hj]
        have := hkp _ (show (d.get? (bucketAt ctrl 16 i + BitVec.ofNat 64 (8 + j))).isSome by rw [h2 j hj]; rfl)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 this
        rw [hb]; rfl
    · show BytesAt d' _ (enc16 (g.key i) (if i = I then last8 d' ctrl I else g.val i))
      rw [ite_eq_right hiI]
      intro j hj
      rw [hs _ fun h' ↦ hN.bk_bk hi hI hiI (by rw [enc16_len] at hj; exact hj) (hin h')]
      exact h.tab.elems i hi hfi j hj
  · have := rep_setVal h.rep hI hf (last8 d' ctrl I)
    rw [hk] at this
    exact this

/-- **What the search reads.** -/
theorem Tbl.search [Kraken.Labels] {E : RunCfg} {F rbx rbp : BitVec 64} (h : Tbl a ctrl key mp g gm d) (hb : CBase F a d)
    (hN : g.mask ≠ 0 → BlkN 16 ctrl g.mask)
    (hblk : ∀ r ∈ regions 16 ctrl g.mask, COff F a d r.1 r.2) (hU : Frd E F a)
    (hrd : ∀ q, InRegions (regions 16 ctrl g.mask) q → E.Rd d q) :
    Tab E (⟨F, a, ctrl, g, key, rbx, rbp⟩ : Cx (Vector UInt8 8)) d := by
  have hlt := h.maskLt
  by_cases h0 : g.mask = 0
  · have hr : COff F a d ctrl 16 := hblk (ctrl, 16) (by unfold regions; rw [ite_eq_left h0]; exact List.mem_singleton_self _)
    refine ⟨hb, h.tab.ctrlBytes, fun pos hp ↦ ?_, fun I hI hf ↦ ?_, h.tab.align, h.rep.shape, hlt, hU, fun pos hp i hi ↦ ?_,
      fun I hI hf ↦ ?_⟩
    · obtain rfl : pos = 0 := by have : pos ≤ g.mask := hp; omega
      show COff F a d (ctrl + BitVec.ofNat 64 0) 16
      rw [show ctrl + BitVec.ofNat 64 0 = ctrl from BitVec.add_zero _]
      exact hr
    · have hI' : I ≤ g.mask := hI
      have := (h.rep.empty h0).2.2 I (by omega)
      have hf' : (g.ctrl I).toNat < 0x80 := hf
      rw [this] at hf'
      exact absurd hf' (by decide)
    · obtain rfl : pos = 0 := by have : pos ≤ g.mask := hp; omega
      refine hrd _ ⟨(ctrl, 16), by unfold regions; rw [ite_eq_left h0]; exact List.mem_singleton_self _, ?_⟩
      show InRange ctrl 16 (ctrl + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)
      rw [show ctrl + BitVec.ofNat 64 0 = ctrl from BitVec.add_zero _]
      exact ProverX64V3Clmul.Hash.inRange_add _ hi
    · have hI' : I ≤ g.mask := hI
      have := (h.rep.empty h0).2.2 I (by omega)
      have hf' : (g.ctrl I).toNat < 0x80 := hf
      rw [this] at hf'
      exact absurd hf' (by decide)
  · have hN := hN h0
    have hr : COff F a d (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 :=
      hblk _ (by rw [regions_ne h0]; exact List.mem_singleton_self _)
    have hsub : ∀ {b : BitVec 64} {o n : Nat}, b = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 o →
        o + n ≤ (blkOf 16 ctrl g.mask).2 → 0 < n → COff F a d b n := fun hb h1 h2 ↦ hb ▸ hr.sub h1 h2
    refine ⟨hb, h.tab.ctrlBytes, fun pos hp ↦ ?_, fun I hI hf ↦ ⟨?_, (entry_iff.1 (h.tab.elems I hI hf)).1⟩, h.tab.align,
      h.rep.shape, hlt, hU, fun pos hp i hi ↦ hrd _ ⟨_, by rw [regions_ne h0]; exact List.mem_singleton_self _, ?_⟩,
      fun I hI _ i hi ↦ hrd _ ⟨_, by rw [regions_ne h0]; exact List.mem_singleton_self _, ?_⟩⟩
    · have hp' : pos ≤ g.mask := hp
      refine hsub (o := 16 * (g.mask + 1) + pos) ?_ (by unfold blkOf; simp only; omega) (by decide)
      show ctrl + _ = ctrl - BitVec.ofNat 64 (16 * (g.mask + 1)) + _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · have hI' : I ≤ g.mask := hI
      refine hsub (o := 16 * (g.mask - I)) ?_ (by unfold blkOf; simp only; omega) (by decide)
      show ctrl - BitVec.ofNat 64 (16 * (I + 1)) = ctrl - BitVec.ofNat 64 (16 * (g.mask + 1)) + _
      rw [show 16 * (g.mask + 1) = 16 * (I + 1) + 16 * (g.mask - I) by omega, BitVec.ofNat_add, ← BitVec.sub_sub,
        BitVec.sub_add_cancel]
    · have hp' : pos ≤ g.mask := hp
      show InRange _ _ (ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i)
      rw [addr_add]
      exact hN.in_ctrl (by omega)
    · exact hN.in_bk hI (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
