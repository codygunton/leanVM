module

public import ProverAsm.Witness.EntryImg
public import ProverAsm.Witness.EntryImg.Host
public import Elf.X64.Rel32

/-!
# `LinkedPlaces` at the joint witness

The end statements' premise on the relocated tables' places (`LinkedPlaces`) under any labels that meet the joint
witness's `LabelPlan`: the tables are `0x800` bytes apart from `0x2000000`.

`linkedPlaces_j` has a hypothesis for `near`: the targets of the relative words are below `2 ^ 31`. `linkedPlaces_jhost`
is the premise on the joint host, in both link modes, without one. The host gives each target a section of one byte: it
shows that the premise can hold, and says nothing of the real code's distance from the tables, which the ELF checker
tests.
-/

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64

public section

variable [Kraken.Labels]

private theorem rel_nat (P : LabelPlan) {j : Nat} (hj : j < proverRelro.length) :
    (Kraken.label! proverRelro[j].1).toBitVec.toNat = 0x2000000 + 0x800 * j := by
  have h1 := relro_length
  have h : (Kraken.label! proverRelro[j].1).toBitVec = BitVec.ofNat 64 (relAddr j) := P.rel j hj
  rw [h]
  exact toNat_lit (by unfold relAddr; omega)

/-- **`LinkedPlaces` at the joint witness's labels**, the targets of its relative words below `2 ^ 31`. -/
theorem linkedPlaces_j (P : LabelPlan)
    (h : ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 → (Kraken.label! l).toBitVec.toNat < 2 ^ 31) :
    LinkedPlaces where
  near t ht l hl := by
    have hlow := h t ht l hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    refine signExtend_sub_low32 hlow ?_
    have h1 := relro_length
    rw [rel_nat P hj]
    omega
  placed t ht := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have h1 := relro_length
    have h2 := relro_size _ (List.getElem_mem hj)
    rw [rel_nat P hj]
    refine ⟨by omega, ?_, by omega⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (tableAlign_dvd _) ⟨0x80000 + 0x20 * j, by omega⟩)
  apart t ht t' ht' hne := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    have hij : i ≠ j := fun e ↦ hne (by subst e; rfl)
    have hsi := relro_size _ (List.getElem_mem hi)
    have hsj := relro_size _ (List.getElem_mem hj)
    unfold Apart
    rw [rel_nat P hi, rel_nat P hj]
    omega
  statics t ht := by
    obtain ⟨i, hi, rfl⟩ := mem_dat ht
    have hb := dat_bounds i hi
    have h : (Kraken.label! (dat i).1).toBitVec = BitVec.ofNat 64 (datAddr i) := P.dat i hi
    rw [h, toNat_lit (n := datAddr i) (by omega)]
    omega

/-- **`LinkedPlaces` on the joint host.** -/
theorem linkedPlaces_jhost (neg : Bool) : @LinkedPlaces (jlabels neg) :=
  @linkedPlaces_j (jlabels neg) (labelPlan neg) (jhost_rel32_low neg)

#guard_axioms linkedPlaces_j
#guard_axioms linkedPlaces_jhost

end

end ProverAsm.Witness.EntryImg
