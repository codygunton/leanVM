module

public import ProverAsm.Contract.Layout.Build

/-!
# `block_lanes_into` with either slot

`witness::block_lanes_into(depth, &[], slot)` as `Witness::from_committed` and `generate` call it for the
padding block: `slot` is `None`, or `Some` of a one-block extent, where the function also stores the
block's 25 rounds. `BlockLanesIntoSpec` (`ProverAsm.Contract.Layout.Build`) is the contract on `None`; here the
precondition and the return take the slot.

The return says more of the runtime than `BlockLanesIntoSpec`'s, which `from_committed` needs: the slot is a
heap block of the caller, so `RtPost` gives it to the runtime, and only `NoGift` keeps it the caller's
(`from_committed` hands it out in its result); its own return has `HoleKept`; the exact list of live blocks lets
its cuts free the lanes and count its blocks.
-/

namespace ProverAsm.Contract.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement (TablesAt tableRegions)
open ProverAsm.Contract.Layout (blockLanesIntoLabel blockLanesWords)

@[expose] public section

/-- The slot's bytes: a one-block extent's `320000` words at its base. -/
def slotRegions (slot : Option (BitVec 64)) : List (BitVec 64 × Nat) := slot.toList.map (·, 2560000)

/-- The slot's three words at `a`: the tag; for `Some`, the base and the stride `12800`, the base's bytes data
memory. -/
def SlotAt (d : DataMem) (a : BitVec 64) : Option (BitVec 64) → Prop
  | none => UsizeAt d a 0
  | some b => UsizeAt d a 1 ∧ UsizeAt d (off a 8) b.toNat ∧ UsizeAt d (off a 16) 12800 ∧ Mapped d b 2560000

/-- `block_lanes_into`'s entry state on no inputs: `BlockLanesIntoPre` with `slot` at RDX, its bytes among
the caller's regions and apart from the read-only data. -/
def BlockLanesPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (depth : Nat)
    (slot : Option (BitVec 64)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ (reg m .rsi).toNat = depth ∧ 0 < depth ∧
    depth ∣ 24 ∧ SlotAt m.dmem (reg m .rdx) slot ∧ Mapped m.dmem (reg m .rdx) 24 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S ([(reg m .rdi, 24), (reg m .rdx, 24)] ++ slotRegions slot) ∧
    TablesAt m S (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
      ProverAsm.Statement.Keccak.keccakFTables) ∧
    ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    ∀ r ∈ tableRegions (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)],
      ∀ i < r.2, ¬ σ.own (off r.1 i) ∧ ¬ InRegions (slotRegions slot) (off r.1 i)

/-- `block_lanes_into`'s return: at the result a `Vec<u64>` of `blockLanesWords depth` words in a fresh heap
block, the only new live one, word `i` the model's padding block's committed lanes; with a slot `base`, its
`320000` words the model's one-block extent's; memory changed only in the result, the slot's bytes and the
runtime's; the runtime owns nothing that was the caller's (`NoGift`); the hole left alone. -/
def BlockLanesPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (depth : Nat)
    (slot : Option (BitVec 64)) (m m' : MachineData) : Prop :=
  let r := ProverAsm.Model.KeccakGkr.Witness.blockLanesInto depth #[] (slot.map fun _ ↦ ⟨0, 12800⟩)
    ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  ∃ σ' ptr cap, RtPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRegions (slotRegions slot) p) m m' ∧
    NoGift σ σ' m ∧ HoleKept m m' ∧ σ'.live = (ptr, 8 * cap) :: σ.live ∧ m'.df = false ∧
    VecAt m'.dmem (reg m .rdi) ptr (blockLanesWords depth) ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    Fresh S σ σ' m m' ptr (8 * cap) ∧
    (∀ i < blockLanesWords depth, ProverAsm.Runtime.WordAt m'.dmem (off ptr (8 * i)) 8 (r.col i).toNat) ∧
    ∀ base, slot = some base →
      ∀ i < 320000, ProverAsm.Runtime.WordAt m'.dmem (off base (8 * i)) 8 (r.ext i).toNat

/-- **`block_lanes_into`'s contract**, with either slot. -/
def BlockLanesSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ depth slot, SpecOrStop (Kraken.label! blockLanesIntoLabel) (BlockLanesPre rt S σ depth slot)
    (BlockLanesPost rt S σ depth slot)

end

end ProverAsm.Contract.KeccakGkr
