module

public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Prove

/-!
# The growth of a `Vec` that stops only on an allocation failure

The contracts of `RawVec.lean` (`GrowOneSpecFor`, `ReserveSpecFor`) let the run stop at any stop
entry (`SpecOrStop`). The contracts here let it stop only at an allocation failure's entry
(`SpecOrAlloc`, decision 14(c)): `grow_one` and `do_reserve_and_handle` stop at
`raw_vec::handle_error` either for an allocation that fails (`AllocError`) or for a capacity that
overflows (`CapacityOverflow`, an internal panic). The precondition excludes the second: the new
block's size passes `Layout::array`'s test, `bytes ≤ isize::MAX - (align - 1)`, that is
`bytes + align ≤ 2^63`. `grow_one`'s postcondition is that of `RawVec.lean`.
`do_reserve_and_handle`'s postcondition is that of `RawVec.lean` with a bound above the new
capacity: the value of `grow_amortized` (`ReservePostForAlloc`).

This file is apart from `RawVec.lean` so that `RawVec.lean`'s importers do not import `Prove.lean`.
-/

@[expose] public section

namespace ProverAsm.Statement.RawVec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

/-- `grow_one`'s precondition when only an allocation failure may stop it: `GrowOnePreFor`, and
the new block of `max (2 · cap) (minCap size)` elements of `size` bytes aligned to `align` passes
`Layout::array`'s test (no `CapacityOverflow`). The bound is load-bearing once
`AtAllocFailure`'s `handle_error` member requires RDI ≠ 0 (decision 14(c), pending). -/
def GrowOnePreForAlloc [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (h : VecHdr) (m : MachineData) : Prop :=
  GrowOnePreFor size rt S σ h m ∧ max (2 * h.cap.toNat) (minCap size) * size + align ≤ 2 ^ 63

/-- **The contract of `grow_one`'s copy `sym` when only an allocation failure may stop it**, for
elements of `size` bytes aligned to `align`, for every runtime state and `RawVecInner`. -/
def GrowOneSpecForAlloc [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym) (GrowOnePreForAlloc size align rt S σ h)
    (GrowOnePostFor size align rt S σ h)

/-- `do_reserve_and_handle`'s precondition when only an allocation failure may stop it:
`ReservePreFor`, and the new block of `max (len + additional) (max (2 · cap) (minCap size))`
elements (RSI, RDX) of `size` bytes aligned to `align` passes `Layout::array`'s test (no
`CapacityOverflow`, and `len + additional` does not overflow). The bound is load-bearing once
`AtAllocFailure`'s `handle_error` member requires RDI ≠ 0 (decision 14(c), pending). -/
def ReservePreForAlloc [Kraken.Labels] (size align : Nat) (layoutArgs : Bool) (rt : Runtime)
    (S : Nat) (σ : RtState) (h : VecHdr) (m : MachineData) : Prop :=
  ReservePreFor size align layoutArgs rt S σ h m ∧
    max ((reg m .rsi).toNat + (reg m .rdx).toNat) (max (2 * h.cap.toNat) (minCap size)) * size +
      align ≤ 2 ^ 63

/-- `do_reserve_and_handle`'s postcondition when only an allocation failure may stop it: the
`RawVecInner` grown (`GrownPost`) to a capacity of at least `len + additional` (RSI, RDX) and at
most `grow_amortized`'s value `max (len + additional) (max (2 · cap) (minCap size))`, its first
`len` elements kept. -/
def ReservePostForAlloc [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (h : VecHdr) (m m' : MachineData) : Prop :=
  GrownPost size align rt S σ h (fun c ↦ (reg m .rsi).toNat + (reg m .rdx).toNat ≤ c ∧
      c ≤ max ((reg m .rsi).toNat + (reg m .rdx).toNat) (max (2 * h.cap.toNat) (minCap size)))
    (reg m .rsi).toNat m m'

/-- **The contract of `do_reserve_and_handle`'s copy `sym` when only an allocation failure may
stop it**, for elements of `size` bytes aligned to `align`, for every runtime state and
`RawVecInner`. -/
def ReserveSpecForAlloc [Host] (sym : Label) (size align : Nat) (layoutArgs : Bool) (rt : Runtime)
    (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym) (ReservePreForAlloc size align layoutArgs rt S σ h)
    (ReservePostForAlloc size align rt S σ h)

end ProverAsm.Statement.RawVec

end
