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

/-- **Each byte of the handler's read-only objects is a byte of `KeccakConsts`'**: an offset `i`
into `cell_parts` (17 entries of two words), the round constants or the absent cell's 3 words. -/
private theorem keccakRo_cases [Kraken.Labels] {P : BitVec 64 → Prop}
    (hcp : ∀ c < keccakCells.length, ∀ j < 8,
      P (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 j) ∧
      P (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8) + BitVec.ofNat 64 j))
    (hrc : ∀ i < 192, P (rcAddr + BitVec.ofNat 64 i))
    (hz : ∀ c < 3, ∀ j < 8, P (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 j)) :
    ∀ o ∈ keccakRoLabels, ∀ i < o.2, P (addrOf o.1 + BitVec.ofNat 64 i) := by
  intro o ho i hi
  simp only [keccakRoLabels, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp only at hi ⊢
    have hc : i / 16 < keccakCells.length := by
      rw [show keccakCells.length = 17 from rfl]; omega
    by_cases h8 : i % 16 < 8
    · have := (hcp (i / 16) hc (i % 16) h8).1
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + i % 16 = i by omega] at this
    · have := (hcp (i / 16) hc (i % 16 - 8) (by omega)).2
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
  · exact hrc i hi
  · simp only at hi ⊢
    have := hz (i / 8) (by omega) (i % 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-- **The handler's read-only objects are mapped** where `KeccakConsts` holds. -/
theorem keccakRo_mapped [Kraken.Labels] {d : DataMem} (h : KeccakConsts d) :
    ∀ o ∈ keccakRoLabels, ∀ i < o.2, (d.get? (addrOf o.1 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨hcp, hrc, hz⟩ := h
  refine keccakRo_cases (P := fun p ↦ (d.get? p).isSome)
    (fun c hc j hj ↦ ⟨(hcp c hc).1.1 j hj, (hcp c hc).2.1 j hj⟩)
    (fun i hi ↦ ?_) fun c hc j hj ↦ (hz c hc).1 j hj
  rw [hrc i (by rw [rcBytes_length]; exact hi)]
  rfl

/-- **`KeccakConsts` survives a change of memory** that keeps the handler's read-only objects. -/
theorem keccakConsts_of_agree [Kraken.Labels] {d d' : DataMem} (h : KeccakConsts d)
    (hag : ∀ o ∈ keccakRoLabels, ∀ i < o.2,
      d'.get? (addrOf o.1 + BitVec.ofNat 64 i) = d.get? (addrOf o.1 + BitVec.ofNat 64 i)) :
    KeccakConsts d' := by
  have hb := keccakRo_cases (P := fun p ↦ d'.get? p = d.get? p)
  have cp : ∀ c < keccakCells.length, ∀ j < 8,
      d'.get? (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 j) =
          d.get? (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 j) ∧
        d'.get? (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8) + BitVec.ofNat 64 j) =
          d.get? (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8) + BitVec.ofNat 64 j) := by
    intro c hc j hj
    have hc' : c < 17 := by rwa [show keccakCells.length = 17 from rfl] at hc
    refine ⟨?_, ?_⟩
    · have := hag _ (List.mem_cons_self ..) (16 * c + j) (by simp only; omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have := hag _ (List.mem_cons_self ..) (16 * c + 8 + j) (by simp only; omega)
      rwa [BitVec.ofNat_add (16 * c + 8), ← BitVec.add_assoc] at this
  have zw : ∀ c < 3, ∀ j < 8,
      d'.get? (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 j) =
        d.get? (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 j) := by
    intro c hc j hj
    have := hag (zeroWordLabel, 24) (by simp [keccakRoLabels]) (8 * c + j) (by simp only; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  obtain ⟨hcp, hrc, hz⟩ := h
  refine ⟨fun c hc ↦ ⟨(hcp c hc).1.of_agree fun j hj ↦ (cp c hc j hj).1,
      (hcp c hc).2.of_agree fun j hj ↦ (cp c hc j hj).2⟩, fun i hi ↦ ?_,
    fun c hc ↦ (hz c hc).of_agree fun j hj ↦ zw c hc j hj⟩
  have := hag (ProverAsm.Statement.Keccak.rcLabel, 192) (by simp [keccakRoLabels]) i
    (by rw [rcBytes_length] at hi; exact hi)
  exact this.trans (hrc i hi)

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
