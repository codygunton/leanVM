module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Spec.Keccak
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Execute.SegWalk.PlaceValueTables

/-!
# `walk::<Mem>`'s `KECCAK` handler: its read-only data and its lanes (x86-64)

The labels of the read-only objects that the handler reads (`KeccakConsts`), and the lanes that the steps append (`LanesAppended`).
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

/-- The handler's own read-only objects, which its code reads, and their sizes. -/
def keccakOwnRoLabels : List (Label × Nat) :=
  [(cellPartsLabel, 272), (ProverAsm.Statement.Keccak.rcLabel, 192), (zeroWordLabel, 24)]

/-- The read-only objects of the handler's callee `place_value`, its constant pools
(`SegWalk.placeValueTables`), and their sizes. -/
def placeValueRoLabels : List (Label × Nat) :=
  SegWalk.placeValueTables.map fun t ↦ (t.1, t.2.length)

/-- **The handler's read-only objects and their sizes**: its own (`keccakOwnRoLabels`), then its
callee `place_value`'s pools (`placeValueRoLabels`). -/
def keccakRoLabels : List (Label × Nat) := keccakOwnRoLabels ++ placeValueRoLabels

/-- **The handler's read-only data in `d`**: `cell_parts`' 17 entries (`keccakCells`: each its
operand's index and its step as 8-byte words), the round constants at their label (`RcAt`, the
bytes of `keccakRC`, which the inlined `keccak_f` reads), the absent cell's 24 zero bytes; its
callee `place_value`'s pools, each its bytes at its label, aligned (`TableDataAt`, as
`PlaceValueSpec`'s `TablesAt` asks). -/
def KeccakConsts [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ c (hc : c < keccakCells.length),
    WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c)) 8 keccakCells[c].1 ∧
      WordAt d (addrOf cellPartsLabel + BitVec.ofNat 64 (16 * c + 8)) 8 keccakCells[c].2) ∧
    RcAt d ∧
    (∀ i < 3, WordAt d (addrOf zeroWordLabel + BitVec.ofNat 64 (8 * i)) 8 0) ∧
    ∀ t ∈ SegWalk.placeValueTables, ProverAsm.Statement.TableDataAt d t

/-! ## The round constants' words -/

/-- **The lane states `new` appended**, from `d` to `d'`, to the `Vec<Lanes>` at `la` of the states `ks`,
going from `hk` to `hk'`: its length, the new elements' lanes, the old elements' bytes carried to the
(perhaps grown) block. -/
def LanesAppended (d d' : DataMem) (la : BitVec 64) (hk hk' : VecHdr) (ks new : Array KeccakState) :
    Prop :=
  VecHdrAt d la hk ks.size ∧ VecHdrAt d' la hk' (ks ++ new).size ∧
    (∀ j (hj : j < new.size) i (hi : i < 25),
      WordAt d' (hk'.ptr + BitVec.ofNat 64 (lanesBytes * (ks.size + j) + 8 * i)) 8 new[j][i].toNat) ∧
    ∀ i < lanesBytes * ks.size,
      d'.get? (hk'.ptr + BitVec.ofNat 64 i) = d.get? (hk.ptr + BitVec.ofNat 64 i)

end

end ProverX64V3Clmul.Execute.WalkMem
