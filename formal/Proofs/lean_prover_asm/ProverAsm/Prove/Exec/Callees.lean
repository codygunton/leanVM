module

public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees

/-!
# The callee contracts of `cpu::prove_execution`'s glue pieces G2 to G5 (B2.7)

`ProveExecutionSpec` is a `SpecOrAlloc`: a run may stop only at an allocation failure. A callee whose contract is a
`SpecOrStop` (any stop entry, a panic included) cannot be composed into it, so the glue takes the allocation-only
form (`SpecOrAlloc`) of each callee that allocates. All four are **TEMPORARY**:

- `do_reserve_and_handle`, stopping only at an allocation failure (`ReserveAllocSpec`): lane A's
  `RawVec.ReserveSpecForAlloc` (`Statement/RawVecAlloc.lean`, a-allocforms 75756f5a7a) at a constant element size,
  its precondition `ReservePreForAlloc` unfolded with `RawVec.minCap`'s value at that size (`mc`), since that file
  and `minCap` are not on this line yet. The instances:
  - `CoreReserve40Spec`: `lean_vm_core`'s copy on the sum's products' `Vec` (40-byte elements aligned to 8, the
    layout in RCX and R8), G5;
  - `VerifierReserve16Spec`: the verifier's copy on the owners' `Vec<Option<(usize, usize)>>`s (16-byte elements,
    the size in RCX, the alignment `8` in its code), G4: the allocation-only form of lane A's
    `LayoutTables.VerifierReserveSpec rt S 16`;
  - `FsReserveSpec`: `fiat_shamir_prover`'s copy on the proof's `Vec<u8>`, G2: the allocation-only form of
    `TranscriptTier.ReserveSpec`.

  Replace each by lane A's statement by name when it reaches this line (`ReserveSpecForAlloc coreReserveSym 40 8
  true`, and lane A's allocation-only forms of `VerifierReserveSpec` and `TranscriptTier.ReserveSpec`).
- `AddRootSpecH`: `ProverState::add_root`, G3: `AddRootSpec`'s pre and post with `HoleKept` added to the post, as a
  `SpecOrAlloc`. It is stronger than today's `AddRootSpec` (a `SpecOrStop`): it also claims `add_root`'s internal
  panics dead. Delete it when lane A's `ProofGrown` carries `HoleKept` and `AddRootSpec` is in the allocation-only
  form (ProofGrownHK).

The other callees are taken under their owners' names: `ScaledSpec` (`Contract/Bus/Scaled.lean`), `powers`'
contract (`Field/Powers.lean`'s `powers_spec`), `DuplexSpec`, `MallocSpec`, `FreeSpec`, `MemcpySpec`,
`FutexWakeSpec`.
-/

namespace ProverAsm.Prove.Exec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host]

/-- **TEMPORARY. `do_reserve_and_handle`'s copy `sym` stopping only on an allocation failure**, for elements of
`size` bytes aligned to `align`, `mc` the smallest nonzero capacity at `size`, `extra` what the copy's caller passes
besides (the verifier's size in RCX): `ReservePreFor` and `Layout::array`'s test on the new block, then
`ReservePostFor`. It unfolds lane A's `RawVec.ReserveSpecForAlloc` (a-allocforms 75756f5a7a,
`Statement/RawVecAlloc.lean`, `ReservePreForAlloc`'s bound with `minCap size` = `mc`). TEMPORARY: replaced by name at
union 9, each instance checked there by a short lemma (lane A's precondition implied by this one, the same
postcondition). -/
def ReserveAllocSpec (sym : Label) (size align mc : Nat) (layoutArgs : Bool) (extra : MachineData → Prop)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym)
    (fun m ↦ ReservePreFor size align layoutArgs rt S σ h m ∧ extra m ∧
      max ((reg m .rsi).toNat + (reg m .rdx).toNat) (max (2 * h.cap.toNat) mc) * size + align ≤ 2 ^ 63)
    (ReservePostFor size align rt S σ h)

/-- **TEMPORARY. `lean_vm_core`'s `do_reserve_and_handle` on a `Vec` of 40-byte elements aligned to 8.** -/
def CoreReserve40Spec (rt : Runtime) (S : Nat) : Prop :=
  ReserveAllocSpec coreReserveSym 40 8 4 true (fun _ ↦ True) rt S

/-- **TEMPORARY. The verifier's `do_reserve_and_handle` on a `Vec` of 16-byte elements**: the size `16` in RCX, the
alignment `8`. -/
def VerifierReserve16Spec (rt : Runtime) (S : Nat) : Prop :=
  ReserveAllocSpec ProverAsm.Bus.X64.LayoutTables.verifierReserveLabel 16 8 4 false
    (fun m ↦ (reg m .rcx).toNat = 16) rt S

/-- **TEMPORARY. `fiat_shamir_prover`'s `do_reserve_and_handle` on a `Vec<u8>`.** -/
def FsReserveSpec (rt : Runtime) (S : Nat) : Prop :=
  ReserveAllocSpec reserveSym 1 1 8 false (fun _ ↦ True) rt S

/-- **TEMPORARY. `ProverState::add_root`'s contract, the hole left alone**, stopping only on an allocation
failure. -/
def AddRootSpecH (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h root, SpecOrAlloc (Kraken.label! addRootSym)
    (AddRootPre rt S σ sponge proof openings h root)
    (fun m m' ↦ AddRootPost rt S σ sponge proof openings h root m m' ∧ HoleKept m m')

end

end ProverAsm.Prove.Exec
