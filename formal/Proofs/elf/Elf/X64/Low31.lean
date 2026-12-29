module

public import Elf.X64.Linear
public import Elf.X64.Rel32

/-!
# An accepted ELF with a relative word lies below `2^31`

`lowOk_of_verify`: the checker's `x64Low31Check` gives `X64ElfLayout.lowOk`, the bound `X64ElfLayout.rel32_near` takes.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.ElfWitness NativeRustcX64

public section

/-- An address of a list as long as `l` is one of the pairs of their `zip`. -/
private theorem mem_zip_of_mem {α : Type} {l : List α} {as : List Nat} (hlen : as.length = l.length) {a : Nat}
    (ha : a ∈ as) : ∃ x, (x, a) ∈ l.zip as := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < l.length := hlen ▸ hi
  exact ⟨l[i], List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
    ⟨List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi⟩)⟩

/-- **The layout of an accepted ELF is below `2^31`**, for a spec with a relative word. -/
theorem lowOk_of_verify {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true) : lay.lowOk spec = true := by
  have hall := fun t ↦ verifyX64Elf_low31 hok hs (t := t)
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  unfold x64Low31Sections at hall
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  refine ⟨⟨fun i hi ↦ ?_, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
  · have h := hall _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.mpr hi))))
    have hf : spec.codeFns.getD i ("", []) = spec.codeFns[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hf, X64ElfLayout.structuralOk_codeSize spec lay (verifyX64Elf_structuralOk hok) hi]
    exact h
  · obtain ⟨x, hx⟩ := mem_zip_of_mem (l := spec.rodataSecs) (by omega) ha
    have h := hall _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx)))
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  · obtain ⟨x, hx⟩ := mem_zip_of_mem (l := spec.relroSecs) (by omega) ha
    have h := hall _ (List.mem_append_right _ (List.mem_map_of_mem hx))
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

end

end NativeRustcX64.BinaryBridge
