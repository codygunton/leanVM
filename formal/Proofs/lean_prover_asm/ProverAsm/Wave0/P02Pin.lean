module

public import Bridge.ProverAsm.StatementX64.BinaryX64
import all ProverAsm.LinkedX64
import all ProverAsm.LinkedRelro
import ProverAsm.LinkedAlign
import Elf.X64.ExtLayout
import ProverX64V3Clmul.Execute.ExecOnce.EntryTables

/-!
# The pinned spec's facts of `ProverAsm.LinkedX64` and `ProverAsm.LinkedRelro`, for P.02

The two modules keep these lemmas to themselves. Each theorem here is one of them.
-/

namespace W0P02

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

public section

theorem pinned_code : proverX64ElfSpec.codeFns = proverFunctions := spec_code

theorem pinned_checkExt : proverX64ElfSpec.checkExtTargets = true := by simp only [proverX64ElfSpec]

/-- Each checked function begins with a label. -/
theorem pinned_head {f : String × Program} (hf : f ∈ proverFunctions) : ∃ l rest, f.2 = .label l :: rest := by
  obtain ⟨x, rest, h⟩ := head_of hf
  exact ⟨_, _, h⟩

variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem pinned_allPlaced (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    @AllPlaced (mkX64HostExt proverX64ElfSpec lay X hX) := allPlaced_ext hX

theorem pinned_linkedPlaces (hok : verifyX64Elf proverX64ElfSpec bs lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    @LinkedPlaces (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) := linkedPlaces_ext hok hX

/-- `place_value`'s 32-byte constant is one of the read-only tables. -/
theorem placeValue_mem : ∃ t ∈ proverRodata, t.1 = ".LCPI195_0" := by
  have h : ∃ t ∈ proverConstants, t.1 = ".LCPI195_0" :=
    ⟨_, List.mem_flatten.mpr ⟨proverConstants0, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? (i := 11) rfl⟩, rfl⟩
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ProverX64V3Clmul.Execute.ExecOnce.mem_constants ht, e⟩

/-- **`place_value`'s constant is at a multiple of `32`**: the checker compares each read-only table's address with
`tableAlign`. -/
theorem placeValue_aligned (hok : verifyX64Elf proverX64ElfSpec bs lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    (@Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) ".LCPI195_0").toBitVec.toNat
      % 32 = 0 := by
  let _ : Host := mkX64HostExt proverX64ElfSpec lay X hX
  have hlab : ∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0) := by
    have h := structuralOkExt_rodata hX
    rw [spec_rodata] at h
    intro j hj
    have h := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at h
  obtain ⟨t, ht, e⟩ := placeValue_mem
  have h := tableAligned_of_verify hok hlab t ht
  rwa [e, show ProverAsm.Statement.tableAlign ".LCPI195_0" = 32 by decide +kernel] at h

end

end W0P02
