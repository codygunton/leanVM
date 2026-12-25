module

public import Bridge.ProverAsm.StatementX64.BinaryX64
public import Bridge.ProverAsm.StatementX64.Image
public import Elf.X64.TableAlign

/-!
# `tableAlign`'s claims, from the placement

`ImageData` asks each read-only table's bytes at its label and the label's alignment (`tableAlign`). The
alignment is a fact about the placement, not about the run: on the host `mkX64Host` builds from a layout that
passes `proverX64ElfSpec`'s structural check and `X64ElfLayout.alignOk`, every table's label has it
(`tableAligned_of_layout`). So where the end statements are used on a linked binary, `ImageData` needs the bytes
only (`imageData_of_layout`).

`alignOk` is a decidable check of the layout alone. `verifyX64Elf` does not make it on this line, so a use takes
it beside the acceptance.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.TranscriptTier

public section

/-- `tableAlign` takes the values `32`, `16` and `1`. -/
theorem tableAlign_dvd_word (l : Label) : tableAlign l ∣ 2 ^ 64 := by
  unfold tableAlign
  split
  · decide
  · split <;> decide

-- `dsimp` reads the field off the spec: matching it by unfolding could evaluate `proverRodata`'s `eraseDups`.
private theorem spec_tables : proverX64ElfSpec.rodataSecs = proverRodata := by
  dsimp only [proverX64ElfSpec]

/-- **Every read-only table's label has its alignment** on a structurally checked layout that meets `alignOk`. -/
theorem tableAligned_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true)
    (hal : lay.alignOk tableAlign proverX64ElfSpec = true) :
    letI : Host := mkX64Host proverX64ElfSpec lay hst
    ∀ t ∈ proverRodata, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  letI : Host := mkX64Host proverX64ElfSpec lay hst
  intro t ht
  rw [← spec_tables] at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  exact X64ElfLayout.rodata_aligned tableAlign proverX64ElfSpec lay hst hal hj (tableAlign_dvd_word _)

/-- **`ImageData` from the bytes alone** on such a layout: the tables' bytes and the relocated tables' words. -/
theorem imageData_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true)
    (hal : lay.alignOk tableAlign proverX64ElfSpec = true) {m : MachineData} :
    letI : Host := mkX64Host proverX64ElfSpec lay hst
    (∀ t ∈ proverRodata, BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2) →
      (∀ t ∈ proverRelro, RelroAt m.dmem t) → ImageData m := by
  letI : Host := mkX64Host proverX64ElfSpec lay hst
  exact fun hb hr ↦ ⟨fun t ht ↦ ⟨hb t ht, tableAligned_of_layout lay hst hal t ht⟩, hr⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
