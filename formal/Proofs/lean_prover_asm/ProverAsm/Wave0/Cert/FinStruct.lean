import ProverAsm.Wave0.Cert.FinTable

/-!
# The structural check of the layout (depends on the pinned lists)
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 roLit gotLit relLit daLit dtLit pltLit
  codeLit runLit code0 sizes0 rodata0 got0 relro0 data0 dtpoff0 P.scanRipJmpsAux P.decodeX64Instr

/-! ## The structural check -/

#kernel_true len_code : Nat.beq lay0.codeAddrs.length 718 && Nat.beq lay0.instrSizes.length 718 &&
  Nat.beq pinnedSpec.codeFns.length 718
#kernel_true len_ro : Nat.beq lay0.rodataAddrs.length 751 && Nat.beq (roD ++ proverRelroLocals).length 751
#kernel_true len_rel : Nat.beq lay0.relroAddrs.length 158 && Nat.beq pinnedSpec.relroSecs.length 158
#kernel_true len_da : Nat.beq lay0.dataAddrs.length 17 && Nat.beq pinnedSpec.dataSecs.length 17
#kernel_true len_small : Nat.beq lay0.gotAddrs.length 34 && Nat.beq lay0.dtpoffAddrs.length 9 &&
  Nat.ble ((pinnedSpec.relroSecs.zip lay0.relroAddrs).map fun x => x.1.2.length + 2).sum 5000 &&
  Nat.ble ((pinnedSpec.dataSecs.zip lay0.dataAddrs).map fun x => x.1.2.length + 2).sum 5000

theorem beq2 {a b n : Nat} (h : (Nat.beq a n && Nat.beq b n) = true) : a = b := by
  have h := and_split h
  exact (Nat.eq_of_beq_eq_true h.1).trans (Nat.eq_of_beq_eq_true h.2).symm

theorem fold0 : lay0.rodataFold = true := rfl

/-- The number of directives is below the check's limit, from the parts. -/
theorem dirs_le {spec : X64ElfSpec} {lay : X64ElfLayout} (hf : lay.rodataFold = true)
    (hc : (((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map fun x => x.1.1.2.length + 1).sum ≤ 540000)
    (hr : lay.rodataAddrs.length = spec.rodataSecs.length) (hn : lay.rodataAddrs.length = 751)
    (hs : (Nat.beq lay.gotAddrs.length 34 && Nat.beq lay.dtpoffAddrs.length 9 &&
      Nat.ble ((spec.relroSecs.zip lay.relroAddrs).map fun x => x.1.2.length + 2).sum 5000 &&
      Nat.ble ((spec.dataSecs.zip lay.dataAddrs).map fun x => x.1.2.length + 2).sum 5000) = true) :
    dirsOf (lay.rawSections spec) ≤ 1048576 := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  have h5 : (lay.rodataSections spec).length = 751 := by
    unfold X64ElfLayout.rodataSections x64RodataFoldSecs
    rw [ite_eq_left hf, List.length_mapIdx, List.length_zip, ← hr, Nat.min_self, hn]
  rw [dirs_eq, h5, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
  omega

theorem nodup_left {a b : List (Label × Nat)} (h : ((a ++ b).map fun p => labelKey p.1).Nodup) :
    (a.map fun p => labelKey p.1).Nodup := by
  rw [List.map_append] at h
  exact (List.nodup_append.mp h).1

theorem lens_code : lay0.codeAddrs.length = pinnedSpec.codeFns.length ∧
    lay0.instrSizes.length = pinnedSpec.codeFns.length := by
  have h := and_split len_code
  have h' := and_split h.1
  have e := (Nat.eq_of_beq_eq_true h.2).symm
  exact ⟨(Nat.eq_of_beq_eq_true h'.1).trans e, (Nat.eq_of_beq_eq_true h'.2).trans e⟩

theorem ro_all : pinnedSpec.rodataSecs = roD ++ proverRelroLocals := by rw [ro_spec, ro_raw, eraseDups_eq ro_dd]

attribute [local irreducible] lay0 roD

theorem lens_ro : lay0.rodataAddrs.length = pinnedSpec.rodataSecs.length := by
  rw [ro_all]
  exact beq2 len_ro

theorem lens_rel : lay0.relroAddrs.length = pinnedSpec.relroSecs.length := by
  have h := beq2 len_rel
  exact h

theorem lens_da : lay0.dataAddrs.length = pinnedSpec.dataSecs.length := by
  have h := beq2 len_da
  exact h

theorem structural0 : lay0.structuralOk pinnedSpec = true := by
  obtain ⟨d, hd, h⟩ := blk0
  exact structural_of lens_code.1 lens_code.2 lens_ro lens_rel lens_da
    (dirs_le fold0 (Nat.le_trans h.dirs hd) lens_ro (Nat.eq_of_beq_eq_true (and_split len_ro).1) len_small)
    (fun x hx => (h.all x hx).sum) raw_chain (nodup_left (keys_nodup table_ok))

#print axioms structural0

end

end Wave0.Cert
