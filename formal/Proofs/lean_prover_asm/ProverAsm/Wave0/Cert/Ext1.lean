import ProverAsm.Wave0.Cert.Ext0
import ProverAsm.Wave0.Cert.SymCert

/-! # The external names 600 to 1146, and the result (depends on `proverExtern`) -/

namespace Wave0.Cert

noncomputable section

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64 Wave0.Host

#ext_chunks 6 12
#kernel_true ext_len : Nat.beq proverExtern.length 1147
#kernel_true ext_count : countOk ext0 (extTb sy0 proverExtern)

theorem ext_len' {a : Nat} (h : a ≤ 1147) : Nat.ble a proverExtern.length = true := by
  rw [Nat.eq_of_beq_eq_true ext_len]
  exact Nat.ble_eq.mpr h

theorem extAll : extOk ext0 sy0 0 proverExtern = true := by
  have h : extOk ext0 sy0 0 (proverExtern.take 1200) = true :=
    ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step (ext_step
      (a := 0) rfl ext_0 (ext_len' (by omega)) rfl) ext_1 (ext_len' (by omega)) rfl) ext_2 (ext_len' (by omega)) rfl)
      ext_3 (ext_len' (by omega)) rfl) ext_4 (ext_len' (by omega)) rfl) ext_5 (ext_len' (by omega)) rfl)
      ext_6 (ext_len' (by omega)) rfl) ext_7 (ext_len' (by omega)) rfl) ext_8 (ext_len' (by omega)) rfl)
      ext_9 (ext_len' (by omega)) rfl) ext_10 (ext_len' (by omega)) rfl) ext_11 (ext_len' (by omega)) rfl
  rwa [List.take_of_length_le (by rw [Nat.eq_of_beq_eq_true ext_len]; omega)] at h

/-- The external address of a name, as the checker finds it. -/
def xt0 (l : Label) : Option Nat := elf0.definedSymAddr? l

theorem ae0_eq : aeT ext0 = pinnedSpec.allowExt := (ext_facts extAll ext_count).1

theorem xt0_ok : ExtOk ext0 xt0 := by
  intro l i x h
  unfold xt0
  rw [defined_key sym0_key l]
  exact (ext_facts extAll ext_count).2 l i x h

#print axioms ae0_eq
#print axioms xt0_ok

end

end Wave0.Cert
