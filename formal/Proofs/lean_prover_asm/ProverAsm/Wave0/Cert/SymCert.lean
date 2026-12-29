import ProverAsm.Wave0.Cert.Sym0
import ProverAsm.Wave0.Cert.Sym1
import ProverAsm.Wave0.Cert.Sym2

/-! # `.symtab` of the image is the literal table (the image alone) -/

namespace Wave0.Cert

#kernel_true pSc : Nat.beq sec0.shOffset symSec.1 && Nat.beq strs0.shOffset symSec.2.1 && Nat.beq strs0.shSize symSec.2.2 &&
  Nat.beq 1699 (sec0.shSize / 24)

#sym_join 34

theorem symsec_facts : sec0.shOffset = symSec.1 ∧ strs0.shOffset = symSec.2.1 ∧ strs0.shSize = symSec.2.2 ∧
    1699 = sec0.shSize / 24 := by
  obtain ⟨h, h4⟩ := and_split pSc
  obtain ⟨h, h3⟩ := and_split h
  obtain ⟨h1, h2⟩ := and_split h
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4⟩

theorem syms_ok : symsOk r0 symSec.1 symSec.2.1 symSec.2.2 0 sy0 = true := syms_to.1

theorem syms_len : sy0.length = 1699 := syms_to.2

-- closed for the elaborator, which shall not evaluate the image
attribute [local irreducible] imgTree r0 wave0 sh0 sec0 strs0 st0 sy0 symSec

theorem sym0_key : elf0.symtab.map symK = sy0 := by
  obtain ⟨h1, h2, h3, h4⟩ := symsec_facts
  have h := syms_ok
  rw [← h1, ← h2, ← h3] at h
  exact syms_key rd0 syms0 h (syms_len.trans h4)

#print axioms sym0_key

end Wave0.Cert
