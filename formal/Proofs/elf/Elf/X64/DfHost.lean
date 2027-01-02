module

public import Elf.X64.Frame
import all Elf.X64.Frame

/-!
# A host with no `cld` and no `std` keeps the direction flag

`dfKept_of_noDf`: if no directive of the whole program is `cld` or `std` (`noDf`), and there is no library beside it, each step keeps the direction flag.
The program can have AVX code.
-/

namespace NativeRustcX64

public section

/-- A strip that replaces nothing gives the same laid out program. -/
theorem stripHost_exe (K : Keep) (h : Host) (hno : (@Host.prog h).all K.ok = true) : @Host.exe (stripHost K h) = @Host.exe h := by
  rw [exe_strip]
  have hm : (@Host.exe h).program.map (stripSized K) = (@Host.exe h).program := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, @Host.exe_getElem? h]
    cases hd : (@Host.prog h)[i]? with
    | none => rfl
    | some d => simp [stripSized, stripWith_of_ok (List.all_eq_true.1 hno d (List.mem_of_getElem? hd))]
  rw [hm]

/-- **A program with no `cld` and no `std`, and no library beside it, keeps the direction flag**, at each step from each state. -/
theorem dfKept_of_noDf (h : Host) (hl : ∀ a, ¬ h.library.entry a) (hno : (@Host.prog h).all noDf = true) : @DfKept h := by
  intro s Q hs hb
  have hs' := hs hb
  rw [stepOn_empty hl] at hs' ⊢
  rw [← stripHost_exe dfKeep h hno] at hs'
  exact step1_lift_strip dfKeep keptDf instrKeeps_df hs' fun _ h1 h2 => ⟨h2, h1⟩

end

end NativeRustcX64
