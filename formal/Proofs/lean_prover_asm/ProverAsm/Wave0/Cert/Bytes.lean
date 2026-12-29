import Bridge.Elf.X64.BinaryBridge

/-!
# The bytes of a file in the kernel

`img t n`: the byte array of the `n` bytes that the tree `t` holds, 1024 to a leaf, each leaf one natural number
(little-endian). The kernel reads a byte of it in a few steps, where a literal array takes as many as the offset.

`Rd` is what the ELF parser and the decoder read of a byte array: its size and the words at an offset. `rd_of`: it
depends on the array's bytes and size alone. `slice_rd`: the reader of a slice of `img t n`, in the tree.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

def imgByte (t : NatTree) (i : Nat) : UInt8 := UInt8.ofNat ((t.get (i / 1024) >>> (8 * (i % 1024))) % 256)

def img (t : NatTree) (n : Nat) : ByteArray := ⟨Array.ofFn (n := n) fun i => imgByte t i⟩

theorem img_size (t : NatTree) (n : Nat) : (img t n).size = n := Array.size_ofFn

theorem readU8_img (t : NatTree) (n i : Nat) :
    readU8 (img t n) i = bif Nat.blt i n then some (imgByte t i) else none := by
  unfold readU8
  by_cases h : i < n
  · have h' : i < (img t n).size := by rw [img_size]; exact h
    rw [dite_eq_left h', show Nat.blt i n = true from Nat.blt_eq.mpr h]
    exact congrArg some (Array.getElem_ofFn (by simpa using h))
  · have h' : ¬ i < (img t n).size := by rw [img_size]; exact h
    rw [dite_eq_right h', show Nat.blt i n = false from Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)]
    rfl

/-- `n` hexadecimal digits of `v`, the lowest first. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 16) :: digits n (v / 16)

/-! ## The words, from the bytes -/

def u16Of (u : Nat → Option UInt8) (o : Nat) : Option UInt16 :=
  (u o).bind fun b0 => (u (o + 1)).bind fun b1 => some (b0.toUInt16 ||| (b1.toUInt16 <<< 8))

def u32Of (u : Nat → Option UInt8) (o : Nat) : Option UInt32 :=
  (u o).bind fun b0 => (u (o + 1)).bind fun b1 => (u (o + 2)).bind fun b2 => (u (o + 3)).bind fun b3 =>
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))

def u64Of (u : Nat → Option UInt8) (o : Nat) : Option UInt64 :=
  (u o).bind fun b0 => (u (o + 1)).bind fun b1 => (u (o + 2)).bind fun b2 => (u (o + 3)).bind fun b3 =>
  (u (o + 4)).bind fun b4 => (u (o + 5)).bind fun b5 => (u (o + 6)).bind fun b6 => (u (o + 7)).bind fun b7 =>
    let lo := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)
    let hi := b4.toUInt64 ||| (b5.toUInt64 <<< 8) ||| (b6.toUInt64 <<< 16) ||| (b7.toUInt64 <<< 24)
    some (lo ||| (hi <<< 32))

theorem readU8_in {bs : ByteArray} {i : Nat} (h : i < bs.size) : readU8 bs i = some (bs.get i h) := by
  unfold readU8
  rw [dite_eq_left h]

theorem readU8_out {bs : ByteArray} {i : Nat} (h : ¬ i < bs.size) : readU8 bs i = none := by
  unfold readU8
  rw [dite_eq_right h]

theorem u16_eq (bs : ByteArray) (o : Nat) : readU16LE bs o = u16Of (readU8 bs) o := by
  unfold readU16LE u16Of
  by_cases h : o + 2 ≤ bs.size
  · rw [dite_eq_left h, readU8_in (i := o) (by omega), readU8_in (i := o + 1) (by omega)]
    rfl
  · rw [dite_eq_right h, readU8_out (i := o + 1) (by omega)]
    simp

theorem u32_eq (bs : ByteArray) (o : Nat) : readU32LE bs o = u32Of (readU8 bs) o := by
  unfold readU32LE u32Of
  by_cases h : o + 4 ≤ bs.size
  · rw [dite_eq_left h, readU8_in (i := o) (by omega), readU8_in (i := o + 1) (by omega),
      readU8_in (i := o + 2) (by omega), readU8_in (i := o + 3) (by omega)]
    rfl
  · rw [dite_eq_right h, readU8_out (i := o + 3) (by omega)]
    simp

theorem u64_eq (bs : ByteArray) (o : Nat) : readU64LE bs o = u64Of (readU8 bs) o := by
  unfold readU64LE u64Of
  by_cases h : o + 8 ≤ bs.size
  · rw [dite_eq_left h, readU8_in (i := o) (by omega), readU8_in (i := o + 1) (by omega),
      readU8_in (i := o + 2) (by omega), readU8_in (i := o + 3) (by omega), readU8_in (i := o + 4) (by omega),
      readU8_in (i := o + 5) (by omega), readU8_in (i := o + 6) (by omega), readU8_in (i := o + 7) (by omega)]
    rfl
  · rw [dite_eq_right h, readU8_out (i := o + 7) (by omega)]
    simp

/-- What the decoder reads of a byte array. -/
structure Rd where
  size : Nat
  u8 : Nat → Option UInt8
  u16 : Nat → Option UInt16
  u32 : Nat → Option UInt32
  u64 : Nat → Option UInt64
  get : (i : Nat) → i < size → UInt8
  bang : Nat → UInt8

def Rd.of (bs : ByteArray) : Rd := 
  ⟨bs.size, readU8 bs, readU16LE bs, readU32LE bs, readU64LE bs, fun i h => bs.get i h, bs.get!⟩

def rdOf (n : Nat) (u : Nat → Option UInt8) : Rd := 
  ⟨n, u, u16Of u, u32Of u, u64Of u, fun i _ => (u i).getD 0, fun i => (u i).getD 0⟩

theorem get!_eq (bs : ByteArray) (i : Nat) : bs.get! i = (readU8 bs i).getD 0 := by
  by_cases h : i < bs.size
  · rw [readU8_in h]
    exact getElem!_pos bs.data i h
  · rw [readU8_out h]
    exact getElem!_neg bs.data i h

theorem rd_of (bs : ByteArray) : Rd.of bs = rdOf bs.size (readU8 bs) := by
  unfold Rd.of rdOf
  rw [show readU16LE bs = _ from funext (u16_eq bs), show readU32LE bs = _ from funext (u32_eq bs),
    show readU64LE bs = _ from funext (u64_eq bs), show bs.get! = _ from funext (get!_eq bs),
    show (fun i h => bs.get i h) = (fun (i : Nat) (_ : i < bs.size) => (readU8 bs i).getD 0) from
      funext fun i => funext fun h => by rw [readU8_in h]; rfl]

/-- The reader of the `n` bytes of the tree from `a`. -/
def win (t : NatTree) (a n : Nat) : Rd := rdOf n fun i => bif Nat.blt i n then some (imgByte t (a + i)) else none

theorem slice_rd {t : NatTree} {n a len : Nat} {s : ByteArray} (h : sliceBytes (img t n) a len = some s) :
    Rd.of s = win t a len := by
  unfold sliceBytes at h
  split at h
  · rename_i hle
    rw [img_size] at hle
    cases h
    have hsz : ((img t n).extract a (a + len)).size = len := by
      rw [ByteArray.size_extract, img_size]
      omega
    rw [rd_of, hsz]
    unfold win
    congr 1
    funext i
    by_cases hi : i < len
    · have hb : a + i < (img t n).size := by rw [img_size]; omega
      have e := readU8_img t n (a + i)
      rw [readU8_in hb, show Nat.blt (a + i) n = true from Nat.blt_eq.mpr (by omega)] at e
      rw [readU8_in (by rw [hsz]; exact hi), show Nat.blt i len = true from Nat.blt_eq.mpr hi]
      refine Eq.trans ?_ e
      exact congrArg some (ByteArray.getElem_extract (by rw [hsz]; exact hi))
    · rw [readU8_out (by rw [hsz]; exact hi),
        show Nat.blt i len = false from Bool.eq_false_iff.mpr fun e => hi (Nat.blt_eq.mp e)]
      rfl
  · cases h

/-- The reader of the whole image. -/
theorem img_rd (t : NatTree) (n : Nat) : Rd.of (img t n) = win t 0 n := by
  rw [rd_of, img_size]
  unfold win
  congr 1
  funext i
  rw [readU8_img, Nat.zero_add]

end Wave0.Cert
