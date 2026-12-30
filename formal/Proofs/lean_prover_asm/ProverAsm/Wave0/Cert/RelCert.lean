import ProverAsm.Wave0.Cert.Rel0
import ProverAsm.Wave0.Cert.Rel1
import ProverAsm.Wave0.Cert.Rel2
import ProverAsm.Wave0.Cert.Rel3

/-!
# The relocated tables (depends on the pinned lists)

`rel_facts`: each of the 158 relocated tables holds its items at its address.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

#kernel_true rel_len : Nat.ble rtT.length 160 && Nat.ble relLit.length 160 && Nat.beq rtT.length 158

-- closed for the elaborator
attribute [local irreducible] rtT relLit rt0 imgTree labels0 ext0

theorem relAll : all2 relP rtT relLit = true := by
  have h := and_split (and_split rel_len).1
  exact all2_done (a := 160)
    (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join
      (all2_join (all2_join (all2_join (all2_join (all2_join (all2_join all2_zero rt_0 rfl) rt_1 rfl) rt_2 rfl) rt_3
      rfl) rt_4 rfl) rt_5 rfl) rt_6 rfl) rt_7 rfl) rt_8 rfl) rt_9 rfl) rt_10 rfl) rt_11 rfl) rt_12 rfl) rt_13 rfl)
      rt_14 rfl) rt_15 rfl)
    (Nat.le_of_ble_eq_true h.1) (Nat.le_of_ble_eq_true h.2)

theorem rel_facts {x : RTab} (hx : x ∈ pinnedSpec.relroSecs.zip lay0.relroAddrs) :
    relroOk elf0 imgTree imgSize B0 (lkT labels0) xt0 pinnedSpec.allowExt x.2 x.1.2 = true ∧
      alignedK (pinnedSpec.rodataAlign x.1.1) x.2 = true ∧ aliasK elf0.phdrs imgSize x.2 (sizeOf x.1.2) = true ∧
      0 < x.2 ∧ x.2 + sizeOf x.1.2 < 2 ^ 31 := by
  rw [rel_eq] at hx
  obtain ⟨l, h⟩ := all2_mem relAll x hx
  simp only [relP, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  rw [align_eq, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h3]
  refine ⟨?_, h5, h6, h7, h8⟩
  rw [← ae0_eq]
  have h4 := relro_of h4
  unfold relroOk at h4 ⊢
  split at h4
  · cases h4
  rename_i o f hp
  simp only [Bool.and_eq_true] at h4 ⊢
  exact ⟨h4.1, items_mono (fun o i => item_xt xt0_ok) h4.2⟩

theorem rel_lit : (pinnedSpec.relroSecs.zip lay0.relroAddrs).map (fun x => (labelKey x.1.1, x.2, sizeOf x.1.2)) = relLit := by
  rw [rel_eq]
  refine all2_eq (fun x l h => ?_) relAll
  simp only [relP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3))

#print axioms rel_facts

end

end Wave0.Cert
