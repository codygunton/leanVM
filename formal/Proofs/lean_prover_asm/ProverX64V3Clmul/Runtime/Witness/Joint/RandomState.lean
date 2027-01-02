module

public import ProverX64V3Clmul.Shim.StartK.RandomStateMasked
public import ProverX64V3Clmul.Shim.StartK.RandomCaller
public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
public import ProverAsm.Witness.Place.Stand
import ProverAsm.Witness.ColdLib
import ProverAsm.Witness.CallPlace
import Elf.X64.DfHost
import ProverAsm.Heavy

/-!
# The random keys' contract for memory with the path's constant, on the witness host

- **`randomStateMasked_of`**, on each host: `RandomStateMasked` from the placed code of `RandomState::new` and its callees
  (`RandomPlaced`), `__tls_get_addr`'s contract and the contracts of the C library that `hashmap_random_keys` calls (`HrkLibc`),
  where these admit no failure: no refused `getrandom`, no failed `open64` and no failed `read`. The pinned code then has no stop:
  each stop of `randomState_call` needs such a failure (`AtEntropyCause`).
- **`randomStateMasked_stand`**, on `Place.Stand.hostS` (the host of `Joint/Host.lean`) for the witness's runtime `wrt B` and its
  thread block `EntryProve.tbP`, at each stack of at least `B + 848` bytes: `RandomStateMasked`, with no premise. The witness's
  four functions for the random keys and the model library's `syscall`, which returns the count asked (`syscallCode`), meet the
  contracts of `HrkLibc` (`hrkLibc_of`, `syscall_spec`).

**What this shows.** On the host where the runtime's premises hold together, the random keys' contract asks nothing that the
pinned code cannot give, once `syscall` returns the count asked. The witness's `getrandom` writes no byte, so the keys are the
bytes that the buffer had. It says nothing of the C library or the kernel.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Shim.StartK
open ProverAsm.Witness ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.LibHost
open ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.CallLabels
open ProverAsm.Contract.Prove.EntryImage

public section

section
variable [Host] {V : Seen} {rt : Runtime} {R : Retries rt} {S S0 St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop}

/-- **`RandomStateMasked` where the C library's calls cannot fail.** -/
theorem randomStateMasked_of (hp : RandomPlaced) (hL : HrkLibc R S0 e V) (hr : ¬ Refused V e) (ho : ¬ OpenFailed V e)
    (hd : ¬ ReadFailed V e) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (h0 : S0 + 848 ≤ S)
    (hSt : St + 16 ≤ S) : RandomStateMasked rt S SM tb := fun _ _ ⟨hpre, hmask⟩ ↦
  (randomState_call hp hL htls hplt h0 hSt hpre hmask).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
    fun ⟨_, _, _, h⟩ ↦ h.elim (fun h ↦ hr h.2.2) fun h ↦ h.2.2.elim ho hd

end

/-! ## On the witness host -/

/-- The witness's runtime owns the bump word, where `errno` is. -/
theorem ownsBump_wrt (B : Nat) : OwnsBump (wrt B) := fun _ _ ⟨_, h⟩ ↦
  ⟨fun i hi ↦ h.bump.1 i (by omega), fun i hi ↦ h.ownBump i (by omega)⟩

theorem libS_noDf : libS.all noDf = true := by decide +kernel

theorem codesS_noDf : (codesS.all fun f ↦ f.code.all noDf) = true :=
  List.all_eq_true.mpr fun f hf ↦ List.all_eq_true.mp codes_noDf f (by
    unfold codesS at hf
    unfold codes
    exact List.mem_append.mpr ((List.mem_append.mp hf).imp id fun h ↦ (mem_drop.mp h).1))

attribute [local instance high] hostS
attribute [local instance high] instLabelsOfHost

/-- **Each step of the host keeps the direction flag.** -/
theorem dfKeptS : DfKept :=
  dfKept_of_noDf hostS (fun _ h ↦ h) (show (placeProg codesS callLabels ++ libS).all noDf = true from place_noDf codesS_noDf libS_noDf)

/-- **`RandomState::new` and its callees are placed on the host.** -/
theorem randomPlacedS : RandomPlaced where
  new := placedS (f := Place.Isa1.fRandomRandomState)
    (ColdLib.in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[32]? = some Place.Isa1.fRandomRandomState from rfl))) (by decide +kernel)
  leaf := placedS (f := Place.Isa1.fLinuxHashmapRandomKeys)
    (ColdLib.in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[25]? = some Place.Isa1.fLinuxHashmapRandomKeys from rfl))) (by decide +kernel)
  error := placedS (f := Place.Isa1.fErrorError)
    (ColdLib.in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[3]? = some Place.Isa1.fErrorError from rfl))) (by decide +kernel)
  device := placedS (f := Place.Runtime1.fDeviceInit)
    (ColdLib.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[10]? = some Place.Runtime1.fDeviceInit from rfl))) (by decide +kernel)
  openC := placedS (f := Place.Runtime1.fFileOpenC)
    (ColdLib.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[14]? = some Place.Runtime1.fFileOpenC from rfl))) (by decide +kernel)
  interrupted := placedS (f := Place.Runtime1.fIsInterrupted)
    (ColdLib.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[38]? = some Place.Runtime1.fIsInterrupted from rfl))) (by decide +kernel)
  once := placedS_Isa_OnceCall

/-- The model library's `syscall` (block `16`, `syscallCode`) is placed on the host. -/
theorem syscallS : ∃ k, NativeRustcX64.Placed syscallCode k :=
  ⟨_, lib_part _ _ _ labelsS (infix_left (infix_right (in_libc (i := 16) (b := syscallCode) rfl)))⟩

/-- The witness's four functions for the random keys are placed on the host. -/
theorem entropyS : ∃ k, NativeRustcX64.Placed entropyCode k :=
  ⟨_, lib_part _ _ _ labelsS (infix_right (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _)))))))⟩

/-- **`RandomStateMasked` on the witness host**, for the witness's runtime and thread block, at each stack of at least
`B + 848` bytes. -/
theorem randomStateMasked_stand {B S : Nat} (hS : B + 848 ≤ S) {SM : BitVec 64 → Prop} :
    RandomStateMasked (wrt B) S SM EntryProve.tbP := by
  obtain ⟨_, he⟩ := entropyS
  obtain ⟨_, hsy⟩ := syscallS
  have hs := syscall_spec (rt := wrt B) dfKeptS hsy B bumpW
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩, -⟩ := stand_contracts (Nat.le_refl B) 0
  exact randomStateMasked_of randomPlacedS (hrkLibc_of dfKeptS he (ownsBump_wrt B) B hs) no_refused no_open_failed
    no_read_failed htls hplt hS (by omega)

end

#guard_axioms randomStateMasked_of
#guard_axioms randomStateMasked_stand

end ProverX64V3Clmul.Runtime.Witness.Joint
