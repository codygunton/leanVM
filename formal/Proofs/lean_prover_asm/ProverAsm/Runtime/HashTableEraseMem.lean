module

public import ProverAsm.Runtime.HashTableErase

/-!
# hashbrown's `erase` in memory

- `RawTableAtBy size E d a ctrl t`: `RawTableAt` with each full bucket's entry stated by `E` (the
  bucket's address, its key and value) rather than as exact bytes: for entries with padding, whose
  bytes the code leaves unknown (the seeds' `(u32, Cell)`). `RawTableAt` is the case of `E` the
  entry's bytes (`RawTableAt.toBy`, `RawTableAtBy.toAt`).
- `RawTableAtBy.erase`, `RawTableAt.erase`: memory that held the table `t` holds `t.erase i` once its
  two control-byte stores (bucket `i`'s byte at `ctrl + i` and its mirror at
  `ctrl + mirrorPos mask i`, both `eraseCtrl`) are done and the header's `growth_left` and `items`
  are `erase`'s, the other control bytes and the other full buckets' entries kept. The bucket
  erased is not full any more, so its bytes may be anything. A loop that erases (`retain`) carries
  the table's representation at its cut, and each erase's walk gives these hypotheses address by
  address.
-/

namespace ProverAsm.Runtime.HashTable

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

namespace RawTable

variable {K V : Type}

/-- `erase`'s byte is not a full one. -/
theorem eraseCtrl_not_full (t : RawTable K V) (i : Nat) : ¬ (t.eraseCtrl i).toNat < 0x80 := by
  unfold eraseCtrl
  split <;> decide

/-- `erase`'s control bytes: `eraseCtrl` at bucket `i` and its mirror, the others kept. -/
theorem erase_ctrl_eq (t : RawTable K V) (i j : Nat) :
    (t.erase i).ctrl j = if j = i ∨ j = mirrorPos t.mask i then t.eraseCtrl i else t.ctrl j := rfl

/-- A bucket full after `erase i` is another one, full before. -/
theorem full_of_erase {t : RawTable K V} {i j : Nat} (h : (t.erase i).Full j) : j ≠ i ∧ t.Full j := by
  unfold Full at h
  rw [erase_ctrl_eq] at h
  split at h
  · exact absurd h (eraseCtrl_not_full t i)
  · rename_i hne
    exact ⟨fun hj ↦ hne (.inl hj), h⟩

end RawTable

variable {K V : Type}

/-- **Memory `d` holds the `RawTable` `t` at `a`**, its control bytes at `ctrl`, each full bucket's
entry as `E` says of the bucket's `size` bytes. -/
structure RawTableAtBy (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop) (d : DataMem)
    (a ctrl : BitVec 64) (t : RawTable K V) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  growth : WordAt d (a + 16#64) 8 t.growth
  items : WordAt d (a + 24#64) 8 t.items
  align : ctrl.toNat % 16 = 0
  ctrlBytes : ∀ j < ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  elems : ∀ i ≤ t.mask, t.Full i → E d (bucketAt ctrl size i) (t.key i) (t.val i)

/-- An entry given as its bytes `enc k v`. -/
def bytesE (enc : K → V → List UInt8) (d : DataMem) (b : BitVec 64) (k : K) (v : V) : Prop :=
  BytesAt d b (enc k v)

theorem RawTableAt.toBy {size : Nat} {enc : K → V → List UInt8} {d : DataMem} {a ctrl : BitVec 64}
    {t : RawTable K V} (h : RawTableAt size enc d a ctrl t) :
    RawTableAtBy size (bytesE enc) d a ctrl t :=
  ⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, h.elems⟩

theorem RawTableAtBy.toAt {size : Nat} {enc : K → V → List UInt8} {d : DataMem}
    {a ctrl : BitVec 64} {t : RawTable K V} (h : RawTableAtBy size (bytesE enc) d a ctrl t) :
    RawTableAt size enc d a ctrl t :=
  ⟨h.ptr, h.mask, h.growth, h.items, h.align, h.ctrlBytes, h.elems⟩

open RawTable in
/-- **The table after `erase i` in memory**: its header's `growth_left` and `items` written, bucket
`i`'s control byte and its mirror `eraseCtrl`, the other control bytes kept and the other full
buckets' entries holding in `d'`. -/
theorem RawTableAtBy.erase {size : Nat} {E : DataMem → BitVec 64 → K → V → Prop} {d d' : DataMem}
    {a ctrl : BitVec 64} {t : RawTable K V} {i : Nat} (h : RawTableAtBy size E d a ctrl t)
    (hptr : WordAt d' a 8 ctrl.toNat) (hmask : WordAt d' (a + 8#64) 8 t.mask)
    (hgrowth : WordAt d' (a + 16#64) 8 (t.erase i).growth)
    (hitems : WordAt d' (a + 24#64) 8 (t.erase i).items)
    (hc : d'.get? (ctrl + BitVec.ofNat 64 i) = some (t.eraseCtrl i))
    (hcm : d'.get? (ctrl + BitVec.ofNat 64 (mirrorPos t.mask i)) = some (t.eraseCtrl i))
    (hctrl : ∀ j < ctrlLen t.mask, j ≠ i → j ≠ mirrorPos t.mask i →
      d'.get? (ctrl + BitVec.ofNat 64 j) = d.get? (ctrl + BitVec.ofNat 64 j))
    (hel : ∀ j ≤ t.mask, j ≠ i → t.Full j → E d' (bucketAt ctrl size j) (t.key j) (t.val j)) :
    RawTableAtBy size E d' a ctrl (t.erase i) where
  ptr := hptr
  mask := hmask
  growth := hgrowth
  items := hitems
  align := h.align
  ctrlBytes j hj := by
    rw [erase_ctrl_eq]
    by_cases h1 : j = i
    · subst h1; rw [hc]; simp
    by_cases h2 : j = mirrorPos t.mask i
    · subst h2; rw [hcm]; simp
    rw [hctrl j hj h1 h2, h.ctrlBytes j hj]
    simp [h1, h2]
  elems j hj hf := by
    obtain ⟨hne, hf⟩ := full_of_erase hf
    exact hel j hj hne hf

open RawTable in
/-- **`RawTableAtBy.erase` for a table of exact bytes**: the other full buckets' bytes kept. -/
theorem RawTableAt.erase {size : Nat} {enc : K → V → List UInt8} {d d' : DataMem}
    {a ctrl : BitVec 64} {t : RawTable K V} {i : Nat} (h : RawTableAt size enc d a ctrl t)
    (hptr : WordAt d' a 8 ctrl.toNat) (hmask : WordAt d' (a + 8#64) 8 t.mask)
    (hgrowth : WordAt d' (a + 16#64) 8 (t.erase i).growth)
    (hitems : WordAt d' (a + 24#64) 8 (t.erase i).items)
    (hc : d'.get? (ctrl + BitVec.ofNat 64 i) = some (t.eraseCtrl i))
    (hcm : d'.get? (ctrl + BitVec.ofNat 64 (mirrorPos t.mask i)) = some (t.eraseCtrl i))
    (hctrl : ∀ j < ctrlLen t.mask, j ≠ i → j ≠ mirrorPos t.mask i →
      d'.get? (ctrl + BitVec.ofNat 64 j) = d.get? (ctrl + BitVec.ofNat 64 j))
    (hel : ∀ j ≤ t.mask, j ≠ i → t.Full j → ∀ k < (enc (t.key j) (t.val j)).length,
      d'.get? (bucketAt ctrl size j + BitVec.ofNat 64 k) =
        d.get? (bucketAt ctrl size j + BitVec.ofNat 64 k)) :
    RawTableAt size enc d' a ctrl (t.erase i) :=
  (h.toBy.erase hptr hmask hgrowth hitems hc hcm hctrl fun j hj hne hf k hk ↦ by
    rw [hel j hj hne hf k hk]; exact h.elems j hj hf k hk).toAt

end

end ProverAsm.Runtime.HashTable
