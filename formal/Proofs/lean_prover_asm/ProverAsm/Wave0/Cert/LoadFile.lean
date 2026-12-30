import ProverAsm.Wave0.Cert.FinPlt
import ProverAsm.Wave0.Cert.LoadName
import ProverAsm.Wave0.Cert.LoadRel
import ProverAsm.Wave0.Cert.LoadSlot

/-!
# What the image's file says of the loader's work (the image alone, no process)

- `relocs_kinds`: each of the 1,681 dynamic relocations is `RELATIVE`, `GLOB_DAT` or `JUMP_SLOT`. So the file has no copy
  relocation and no thread-local one. It has no `DT_RELR` either: `parse` refuses a file with one, and `parse0` accepts this
  one.
- `loaderSlots_all`: each symbol of `proverLoaderSyms` has its loader slot in the file, at a multiple of 8 and inside
  `PT_GNU_RELRO`. The held certificate `got0Ok` has this for the 34 symbols of `proverGotSyms` only.
- `slots_pairwise`: these slots and that of `__tls_get_addr` share no byte.
- `resumeStub`: the linkage stub of `_Unwind_Resume`.

Which address the loader writes into a slot is no fact of the file: nothing here says it.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host


-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] elf0 imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 P.scanRipJmpsAux P.decodeX64Instr

theorem slot_of {l : Label} {s : Nat} (h : (l, s) ∈ loaderSlots) : x64LoaderSlot wave0 l = some s :=
  loaderSlot_of parse0 (loader_eq img0 dyn0_key (List.all_eq_true.mp slots_ok (l, s) h))

/-- **Each loader-bound symbol has its slot in the file**, inside the range that is read-only after relocation. -/
theorem loaderSlots_all : ∀ l ∈ proverLoaderSyms, ∃ s, x64LoaderSlot wave0 l = some s ∧
    0x19d760 ≤ s ∧ s + 8 ≤ 0x1a6000 ∧ s % 8 = 0 := by
  intro l hl
  have hm : l ∈ loaderSlots.map (·.1) := by
    rw [slots_names]
    exact List.mem_append_left _ hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp slots_in p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨p.2, slot_of hp, h.1.1, h.1.2, Nat.eq_of_beq_eq_true h.2⟩

/-- **`__tls_get_addr` has a slot too**, though no relaxed access reads it. -/
theorem tlsGetAddrSlot : x64LoaderSlot wave0 "__tls_get_addr" = some 0x1a5db8 :=
  slot_of (List.mem_of_getElem? (i := 40) rfl)

theorem apart8_pairwise : ∀ {l : List Nat}, apart8 l = true → l.Pairwise fun a b => a + 8 ≤ b ∨ b + 8 ≤ a
  | [], _ => .nil
  | a :: as, h => by
    simp only [apart8, Bool.and_eq_true] at h
    refine .cons (fun b hb => ?_) (apart8_pairwise h.2)
    simpa only [Bool.or_eq_true, Nat.ble_eq] using List.all_eq_true.mp h.1 b hb

/-- **The slots are pairwise apart**: that of `__tls_get_addr` too. -/
theorem slots_pairwise : (loaderSlots.map (·.2)).Pairwise fun a b => a + 8 ≤ b ∨ b + 8 ≤ a :=
  apart8_pairwise slots_apart8

/-- **The linkage stub of `_Unwind_Resume`.** -/
theorem resumeStub : x64PltStub wave0 "_Unwind_Resume" = some unwStub :=
  pltStub_of parse0 plt_syms (plt0Ok.trans (congrArg Except.ok plt0_def.symm))

#print axioms relocs_kinds
#print axioms loaderSlots_all
#print axioms slots_pairwise
#print axioms resumeStub

end

end Wave0.Cert
