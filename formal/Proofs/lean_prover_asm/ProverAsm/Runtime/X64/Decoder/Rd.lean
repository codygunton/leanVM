module

public import Bridge.Elf.Binary.Elf64

/-!
# A reader of bytes

`Rd` is what the bridge's ELF parser and decoder read of a byte array: its size, and the bytes and words at an offset. **`rd_of`**: `Rd.of bs`, with the
bridge's reads, is `rdOf`, which makes each word from single bytes. Nothing here says that a file passes the parser or the decoder.
-/

namespace ProverAsm.Runtime.X64.ParseFast

open NativeRustc.Binary.Elf64

@[expose] public section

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

end

end ProverAsm.Runtime.X64.ParseFast
