import ProverAsm.Wave0.Disc.Side
import ProverAsm.Wave0.Disc.SymSide
import ProverAsm.Wave0.Disc.Verify
import ProverAsm.Wave0.Cert.Root

/-!
# The checker's search returns the certified layout, and the frozen P.02 for the image
-/

namespace Wave0.Disc

open NativeRustc NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host Wave0.LoadBind Wave0.Instance Wave0.Join W0P02
open Wave0.Cert

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] proverX64ElfSpec imgTree wave0 r0 st0 sy0 labels0 lay0 klAll plt0

theorem label_tab0 : ∀ p ∈ tabs pinnedSpec lay0, lkT labels0 p.1 = some p.2 := by
  intro p hp
  have hm : p ∈ table0 := by
    unfold table0
    exact List.mem_append_left _ (tabs_label hp)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
  unfold lkT
  rw [tableOk_get table_ok j hj]
  rfl

theorem refs0 : ∀ x ∈ fnsOf pinnedSpec lay0, Agree (tabs pinnedSpec lay0) (tablesOf elf0 x) :=
  scs_all.refs label_tab0 fun l hl q hq => List.all_eq_true.mp (List.all_eq_true.mp sd_refs l hl) q hq

theorem keys0 : ((lay0.labelTable pinnedSpec).map fun p => labelKey p.1).Nodup := by
  have h := keys_nodup table_ok
  unfold table0 at h
  exact nodup_left h

theorem low0 : ∀ a ∈ lay0.dataAddrs, a < 2 ^ 31 := by
  intro a ha
  have h := List.all_eq_true.mp sd_low a ha
  exact Nat.blt_eq.mp h

theorem fnNames0 : (pinnedSpec.codeFns.map (·.1)).Nodup := names_ok0 lens_code.1

theorem scans0 : ∀ x ∈ fnsOf pinnedSpec lay0,
    ∃ c, scanX64Func elf0 x.1.2 x.1.1.2 = .ok (x.2, c, slotsOf elf0 x, tablesOf elf0 x) := by
  rw [fns0]
  exact scs_all.scans

theorem found0 : Found pinnedSpec wave0 elf0 lay0 (slotsOf elf0) (tablesOf elf0) := by
  apply found_of_verify
  · exact verify0
  · exact parse0
  · exact img0.dyn
  · exact keys0
  · exact low0
  · exact fnNames0
  · exact syms_ok0
  · exact scans0
  · exact gots0
  · exact refs0
  · exact data0Named
  · exact relro0Named
  · exact rodata0Named

/-- **The checker's own search returns the certified layout.** -/
theorem search0 : ∃ d, discoverX64ElfLayout pinnedSpec wave0 [] = .ok d ∧ lay0 = { d with rodataFold := true } := by
  obtain ⟨d, h1, h2⟩ := search found0
  rw [fold0] at h2
  exact ⟨d, h1, h2⟩

/-- **The trusted checker, search and check, accepts the image and returns the certified layout.** -/
theorem checkLinked0 : checkLinkedElfX64 pinnedSpec wave0 [] (foldRodata := true) = .ok lay0 :=
  checkLinked_iff.mpr ⟨search0, verify0⟩

/-- **The FROZEN P.02 for the image**, for every external runtime with `structuralOkExt`. -/
theorem p02_0 {X : List (FlatSec Instr ConstExpr)} {hX : lay0.structuralOkExt pinnedSpec X = true} :
    P02 wave0 lay0 calls0 X hX := Proposed.P02_iff.mpr ⟨p02P0, search0⟩

#print axioms search
#print axioms found_of_verify
#print axioms search0
#print axioms checkLinked0
#print axioms p02_0

end Wave0.Disc
