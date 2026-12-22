module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Spec.Keccak
public import ProverX64V3Clmul.Execute.WalkMem.Rows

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

@[expose] public section

/-- `cell_parts`' table. -/
def cellPartsLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.80"

/-- The round constants. -/
def keccakRcLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.142"

/-- The absent cell's word. -/
def zeroWordLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.58"

/-- The handler's read-only objects and their sizes. -/
def keccakRoLabels : List (Label × Nat) :=
  [(cellPartsLabel, 272), (keccakRcLabel, 192), (zeroWordLabel, 24)]

/-- `cell_parts`' entries, `(operand index, step)` for each read cell (`isa::KeccakOp::cell_parts`):
the four message operands, the tail's four cells, the rate-8 cell, the capacity's four, the two
value slots' two cells each. -/
def cellParts : List (Nat × Nat) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (6, 0), (6, 1), (6, 2),
    (6, 3), (8, 0), (8, 1), (9, 0), (9, 1)]

/-- **The handler's read-only data in `d`**: `cell_parts`' 17 entries (each its operand's index
and its step as 8-byte words), the 24 round constants, the absent cell's 24 zero bytes. -/
def KeccakConsts [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ c (hc : c < cellParts.length),
    WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c)) 8 cellParts[c].1 ∧
      WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8)) 8 cellParts[c].2) ∧
    (∀ i (hi : i < keccakRC.length),
      WordAt d (addrOf keccakRcLabel + BitVec.ofNat 64 (8 * i)) 8 keccakRC[i].toNat) ∧
    ∀ i < 3, WordAt d (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * i)) 8 0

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
