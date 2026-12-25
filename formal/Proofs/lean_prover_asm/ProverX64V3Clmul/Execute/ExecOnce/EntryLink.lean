module

public import Bridge.ProverAsm.StatementX64.BinaryX64
public import Elf.X64.Rel32
public import ProverX64V3Clmul.Execute.ExecOnce.EntryImage
public import ProverX64V3Clmul.Execute.ExecOnce.EntryRel32

/-!
# The relative words of the image near their tables, on a linked layout

`relroNear_of_layout`: on the host `mkX64Host` builds from a layout that passes the structural check of
`proverX64ElfSpec` and lies below `2^31` (`X64ElfLayout.lowOk`), every relative word of `proverRelro`,
sign-extended, is its target's whole offset (`RelroNear`): entry by entry, each target a label the layout
places (`rel32_defined`). `relroPlaced_of_layout`: and every relocated table is off the address `0` and aligned.

`lowOk` is a decidable check of the layout alone. `verifyX64Elf` does not make it, so a use takes it beside
the acceptance.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

public section

-- `dsimp` reads the fields off the spec: matching them by unfolding could evaluate `proverRodata`'s `eraseDups`.
private theorem spec_code : proverX64ElfSpec.codeFns = proverFunctions := by
  dsimp only [proverX64ElfSpec]

private theorem spec_rodata : proverX64ElfSpec.rodataSecs = proverRodata := by
  dsimp only [proverX64ElfSpec]

private theorem spec_relro : proverX64ElfSpec.relroSecs = proverRelro := by
  dsimp only [proverX64ElfSpec]

/-- **Every relative word is near its table** on a structurally checked layout below `2^31`. -/
theorem relroNear_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true)
    (hlow : lay.lowOk proverX64ElfSpec = true) :
    @RelroNear (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay hst)) := by
  intro t ht l hl
  have hd : (∃ f ∈ proverX64ElfSpec.codeFns, Kraken.Directive.label l ∈ f.2) ∨
      ∃ r ∈ proverX64ElfSpec.rodataSecs, r.1 = l := by
    rw [spec_code, spec_rodata]
    exact rel32_defined ht hl
  rw [← spec_relro] at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  exact X64ElfLayout.rel32_near proverX64ElfSpec lay hst hlow hj hd

/-- **Every relocated table is off the address `0` and aligned** on a structurally checked layout below `2^31` that
passes `relroPlaceOk`, a decidable check of the layout alone, as `lowOk` is. -/
theorem relroPlaced_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true)
    (hlow : lay.lowOk proverX64ElfSpec = true)
    (hpl : lay.relroPlaceOk proverX64ElfSpec ProverAsm.Statement.tableAlign = true) :
    @RelroPlaced (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay hst)) := by
  intro t ht
  rw [← spec_relro] at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  exact X64ElfLayout.relro_place proverX64ElfSpec ProverAsm.Statement.tableAlign lay hst hlow hpl hj

/-- **Every relative word is near its table** on the host of an accepted ELF whose layout is below `2^31`. -/
theorem relroNear_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hlow : lay.lowOk proverX64ElfSpec = true) :
    @RelroNear (@instLabelsOfHost
      (mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok))) :=
  relroNear_of_layout lay (verifyX64Elf_structuralOk hok) hlow

end

end ProverX64V3Clmul.Execute.ExecOnce
