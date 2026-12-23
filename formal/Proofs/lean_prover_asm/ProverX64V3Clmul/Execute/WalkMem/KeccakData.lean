module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Spec.Keccak
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Runtime.Bytes

/-!
# `walk::<Mem>`'s `KECCAK` handler: its read-only data and its lanes' push (x86-64)

The handler (`execute.rs:1411`, `.LBB484_586`) reads three read-only objects besides the plan:

- `.Lanon.fa7bb112913a791c48da4d7d7df50f96.80` (272 bytes): `KeccakOp::cell_parts`' table, one
  entry of 16 bytes per read cell `c < 17`: the index of the operand in the decoded op (`u64` at `0`)
  and the cell's step from it (`u32` at `8`, its upper bytes zero);
- `.Lanon.94652743c5a109e45c8ff487e7f2c5e1.142` (192 bytes): Keccak-f's 24 round constants
  (`keccakRC`), which the inlined `keccak_f` reads round by round;
- `.Lanon.fa7bb112913a791c48da4d7d7df50f96.58` (24 bytes of zeros): the word of a cell on no page,
  which the place path's `m.get` reads.

`KeccakConsts` gives their bytes. `LanesPushed` is a step's push on `keccak_steps`, the
`Vec<Lanes>` the walk's kit (`MemWalkKit.Held`) holds.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open LeanVM.Parameters (keccakRC)
open ProverAsm.Model.Execute (keccakCells)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- `cell_parts`' table. -/
def cellPartsLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.80"

/-- The absent cell's word. -/
def zeroWordLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.58"

/-- The handler's read-only objects and their sizes. -/
def keccakRoLabels : List (Label × Nat) :=
  [(cellPartsLabel, 272), (ProverAsm.Statement.Keccak.rcLabel, 192), (zeroWordLabel, 24)]

/-- **The handler's read-only data in `d`**: `cell_parts`' 17 entries (`keccakCells`: each its
operand's index and its step as 8-byte words), the round constants at their label (`RcAt`, the
bytes of `keccakRC`, which the inlined `keccak_f` reads), the absent cell's 24 zero bytes. -/
def KeccakConsts [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ c (hc : c < keccakCells.length),
    WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c)) 8 keccakCells[c].1 ∧
      WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8)) 8 keccakCells[c].2) ∧
    RcAt d ∧
    ∀ i < 3, WordAt d (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * i)) 8 0

/-! ## The round constants' words -/

/-- A word's byte `t`, as `wordAt_of_digits` reads it. -/
theorem wordBytes_getElem (w : UInt64) {t : Nat} (ht : t < (wordBytes w).length) :
    (wordBytes w)[t] = UInt8.ofNat (w.toNat / 256 ^ t) := by
  have ht8 : t < 8 := by simpa [wordBytes] using ht
  simp only [wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 8 * t % 2 ^ 64 % 64 = 8 * t by omega,
    Nat.pow_mul]

/-- **Words laid out little-endian read back**: the bytes `ws.flatMap wordBytes` from `a` hold
word `i` of `ws` at `a + 8 i`. -/
theorem wordAt_of_bytesAt_words {d : DataMem} :
    ∀ {ws : List UInt64} {a : BitVec 64}, BytesAt d a (ws.flatMap wordBytes) →
      ∀ i (hi : i < ws.length), WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 ws[i].toNat
  | [], _, _, i, hi => absurd hi (by simp)
  | w :: ws, a, h, i, hi => by
    have hl : (wordBytes w).length = 8 := by simp [wordBytes]
    rw [List.flatMap_cons] at h
    cases i with
    | zero =>
      refine ProverAsm.Runtime.wordAt_of_digits (by have := w.toNat_lt; simpa using this)
        fun t ht ↦ ?_
      have := h t (by rw [List.length_append, hl]; omega)
      rw [List.getElem_append_left (by rw [hl]; omega), wordBytes_getElem] at this
      simpa using this
    | succ i =>
      have h' : BytesAt d (a + 8#64) (ws.flatMap wordBytes) := fun j hj ↦ by
        have := h (8 + j) (by rw [List.length_append, hl]; omega)
        rw [List.getElem_append_right (by rw [hl]; omega)] at this
        simp only [hl, Nat.add_sub_cancel_left] at this
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      have := wordAt_of_bytesAt_words h' i (by simpa using hi)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at this

/-- The round constants' bytes: 24 words. -/
theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp only [show ∀ w : UInt64, (wordBytes w).length = 8 from fun w ↦ by simp [wordBytes]]
  rfl

/-- **The round constants' words** at their label, from their bytes (`RcAt`). -/
theorem rcWords_of_rcAt [Kraken.Labels] {d : DataMem} (h : RcAt d) :
    ∀ i (hi : i < keccakRC.length), WordAt d (rcAddr + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat :=
  wordAt_of_bytesAt_words h

/-- **A step's Keccak lanes pushed**, from `d` to `d'`, the `Vec<Lanes>` at `la` going from `hk` and
`ks` to `hk'` and `ks'`: none (a step other than `KECCAK`: the `Vec`'s 24 bytes and its block
unchanged), or one lane state `lanes` (`keccak_steps.push`, `execute.rs:1436`): the `Vec` grown to
`ks.size + 1` elements, the new element's 25 lanes at `200 ks.size`, the old elements' bytes
carried to the (perhaps grown) block. -/
def LanesPushed (d d' : DataMem) (la : BitVec 64) (hk hk' : VecHdr) (ks ks' : Array KeccakState) :
    Prop :=
  (ks' = ks ∧ hk' = hk ∧
    ∀ p, InRange la 24 p ∨ InRegions (hk.block lanesBytes) p → d'.get? p = d.get? p) ∨
  ∃ lanes : KeccakState, ks' = ks.push lanes ∧ VecHdrAt d la hk ks.size ∧
    VecHdrAt d' la hk' ks'.size ∧
    (∀ i (hi : i < 25),
      WordAt d' (hk'.ptr + BitVec.ofNat 64 (lanesBytes * ks.size + 8 * i)) 8 lanes[i].toNat) ∧
    ∀ i < lanesBytes * ks.size,
      d'.get? (hk'.ptr + BitVec.ofNat 64 i) = d.get? (hk.ptr + BitVec.ofNat 64 i)

end

end ProverX64V3Clmul.Execute.WalkMem
