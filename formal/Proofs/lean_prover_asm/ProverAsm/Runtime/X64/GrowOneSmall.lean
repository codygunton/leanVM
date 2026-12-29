module

public import Bridge.ProverAsm.Statement.RawVec
public import ProverX64V3Clmul.Shim.Spec

/-!
# `RawVec<T>::grow_one` for a small capacity

`GrowOneSmallFor`: `GrowOneSpecFor` for a `RawVecInner` of capacity at most `2^15`, stopping only on an
allocation failure. A caller whose capacities are that small needs no more, and the capacity-overflow error, inside `finish_grow`, is
then impossible: the new block's size, `size · max (2 · cap) 4`, stays far below `2^63`.
`Program::new` calls `RawVec<u16>::grow_one` only so: a block's map has at most `2^14` entries
(one per word of the block), so each entry's `Vec<u16>` is at most `2^14` long and its capacity at
most `2^15` (`Chunk.VecsOk`).
-/

namespace ProverAsm.Runtime.X64.GrowOne

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Shim (SpecOrAlloc)

@[expose] public section

/-- **`grow_one`'s contract for a capacity of at most `2^15`.** -/
def GrowOneSmallFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, h.cap.toNat ≤ 2 ^ 15 → SpecOrAlloc (Kraken.label! sym) (GrowOnePreFor size rt S σ h)
    (GrowOnePostFor size align rt S σ h)

end

end ProverAsm.Runtime.X64.GrowOne
