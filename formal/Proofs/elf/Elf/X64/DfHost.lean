module

public import Elf.X64.Frame
import all Elf.X64.Frame

/-!
# A host with no `cld` and no `std` keeps the direction flag

`dfKept_of_noDf`: if no directive of the whole program is `cld` or `std` (`noDf`), each step keeps the direction flag.
The program can have AVX code.
-/

namespace NativeRustcX64

public section

/-- A strip that replaces nothing gives the same host. -/
theorem stripHost_eq (K : Keep) (h : Host) (hno : (@Host.prog h).all K.ok = true) : stripHost K h = h := by
  have hp : stripProg K h = @Host.prog h := by
    apply List.ext_getElem?
    intro i
    rw [stripProg_getElem?]
    cases hd : (@Host.prog h)[i]? with
    | none => rfl
    | some d => exact congrArg some (stripWith_of_ok (List.all_eq_true.1 hno d (List.mem_of_getElem? hd)))
  have key : ∀ (p : Program) (_ : p = @Host.prog h) (pf) (lb : HostLib p (stripLayout h p)), lb.entry = h.library.entry → lb.ans = h.library.ans →
      Host.mk p (stripLayout h p) pf lb = h := by
    rintro _ rfl _ ⟨e, st, _, _⟩ he hs
    subst he hs
    rfl
  exact key _ hp _ _ rfl rfl

/-- **A program with no `cld` and no `std` keeps the direction flag**, at each step from each state. -/
theorem dfKept_of_noDf (h : Host) (hno : (@Host.prog h).all noDf = true) : @DfKept h := by
  intro s Q hs
  have hs' : step1 (@Host.exe (stripHost dfKeep h)) s Q := by
    rw [stripHost_eq dfKeep h hno]
    exact hs
  exact step1_lift_strip dfKeep keptDf instrKeeps_df hs' fun _ h1 h2 => ⟨h2, h1⟩

end

end NativeRustcX64
