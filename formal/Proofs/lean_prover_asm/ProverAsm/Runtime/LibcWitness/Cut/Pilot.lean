module

public import ProverAsm.Runtime.LibcWitness.Cut.Malloc
public import ProverAsm.Runtime.LibcWitness.Cut.Copy
public import ProverAsm.Runtime.LibcWitness.Host
public import Elf.X64.HostExt
import all Bridge.Elf.X64.BinaryBridge
public meta import ProverAsm.Runtime.LibcWitness.Cut.Basic
import ProverAsm.Heavy

/-!
# Two bodies of the model library at the addresses of one captured process

HELD, a pilot, no part of a landing. A host with three pieces of the model library: `malloc` at `0x29e1bc6bd750`, and one body with the names `memcpy` and `memmove` at
`0x29e1bc7967c0`. These are the words of the slots in one old capture of `wave0.elf`, less the load address. The rest is at `0x40000000`, a free place.

**It says nothing of glibc**: the code is the model's. The file's own code is not on this host. Each instruction has 4 bytes in this layout.
-/

namespace ProverAsm.Runtime.LibcWitness.Cut

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

public section

def pilotSpec : X64ElfSpec where
  codeFns := [("libcw_rest", restCode), ("malloc", mallocCode), ("memcpy", copyCode)]
  rodataSecs := []
  gotSyms := []
  hiddenSyms := []

def pilotLay : X64ElfLayout where
  codeAddrs := [0x40000000, 0x29e1bc6bd750, 0x29e1bc7967c0]
  instrSizes := pilotSpec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := []
  gotAddrs := []

theorem pilot_ok : pilotLay.structuralOk pilotSpec = true := by
  apply structuralOk_of_linear <;> decide +kernel

theorem pilot_okExt : pilotLay.structuralOkExt pilotSpec [] = true :=
  (X64ElfLayout.structuralOkExt_nil _ _).trans pilot_ok

/-- The host. -/
@[instance_reducible] def pilotHost : Host := mkX64HostExt pilotSpec pilotLay [] pilot_okExt

attribute [local instance high] pilotHost

theorem pilot_df : DfKept := dfKept_of_all <| by
  change (mkX64HostExt pilotSpec pilotLay [] pilot_okExt).prog.all noZmmsDf = true
  rw [mkX64HostExt_nil_prog _ _ _ pilot_ok]
  exact mkX64Host_prog_all pilotSpec pilotLay pilot_ok noZmmsDf (by decide +kernel) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem pilot_lib : ∃ κ, LibAt pinned κ := by
  obtain ⟨h, -⟩ := X64ElfLayout.structuralOkExt_layout pilot_okExt
  obtain ⟨_, h2, -⟩ := h 0 (by decide)
  obtain ⟨_, h3, -⟩ := h 1 (by decide)
  obtain ⟨_, h1, -⟩ := h 2 (by decide)
  exact ⟨_, pieces_libAt h1 h2 h3⟩

theorem pilot_addr : Kraken.label! "malloc" = Int64.ofNat 0x29e1bc6bd750 ∧ Kraken.label! "memcpy" = Int64.ofNat 0x29e1bc7967c0 ∧
    Kraken.label! "memmove" = Int64.ofNat 0x29e1bc7967c0 := by
  obtain ⟨h, -⟩ := X64ElfLayout.structuralOkExt_layout pilot_okExt
  obtain ⟨_, h3, a3⟩ := h 1 (by decide)
  obtain ⟨_, h1, a1⟩ := h 2 (by decide)
  exact ⟨(h3.label (j := 0) rfl).trans ((a3 0 (Nat.zero_le _)).trans (by decide +kernel)),
    (h1.label (j := 0) rfl).trans ((a1 0 (Nat.zero_le _)).trans (by decide +kernel)),
    (h1.label (j := 1) rfl).trans ((a1 1 (by decide +kernel)).trans (by decide +kernel))⟩

/-- **`malloc` meets its contract at its captured address.** -/
theorem pilot_malloc (B S : Nat) : MallocSpec (wrt B) S := by
  obtain ⟨_, hp⟩ := pilot_lib
  exact malloc_spec hp pilot_df

/-- **One body meets both contracts at the one captured address of `memcpy` and `memmove`.** -/
theorem pilot_copy (S : Nat) : MemmoveSpec S ∧ MemcpySpec S := by
  obtain ⟨_, hp⟩ := pilot_lib
  have h : MemmoveSpec S := memmove_spec hp pilot_df
  exact ⟨h, memcpy_of_memmove h (pilot_addr.2.1.trans pilot_addr.2.2.symm)⟩

end

#guard_axioms pilot_addr
#guard_axioms pilot_malloc
#guard_axioms pilot_copy

end ProverAsm.Runtime.LibcWitness.Cut
