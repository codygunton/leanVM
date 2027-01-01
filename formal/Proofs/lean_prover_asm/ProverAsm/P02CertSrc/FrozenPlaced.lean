module

public import Elf.X64.HostExt
import all Elf.X64.HostExt
import all Elf.X64.Linear
import ProverAsm.Heavy

/-!
# The size of each directive of a placed section

`structuralOkExt_addrOf` (`Elf/X64/HostExt.lean`) gives each section a place `k` and the address of each directive. The frozen `CodePlacedAt` asks the size that the host's layout gives each directive too. The proof of the address already has it
(`hsize`, private there): this is that proof, with the size as a conclusion beside the addresses. Nothing else is new.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **`structuralOkExt_addrOf`, with the layout's size of each directive.** -/
theorem X64ElfLayout.structuralOkExt_addrOf_size (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, Placed s.prog k ∧ (∀ j ≤ s.prog.length, Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j)) ∧
      ∀ j (hj : j < s.prog.length) (hj' : j < s.dirSizes.length), Host.layout.size (k + j) = directiveBytes s.prog[j] s.dirSizes[j] := by
  letI host : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨-, -, -, -, hb, hflat, hnodup⟩ := parts hX
  have hmem : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  obtain ⟨m, hm, hsec⟩ := List.mem_iff_getElem.mp hmem
  have hinf : s.prog.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSectionsExt spec X) m hm
    rw [hsec] at h
    exact h
  have hget := List.isInfixAt_iff_getElem?.mp hinf
  have hlen : s.dirSizes.length = s.prog.length := dirSizes_ext hX s hmem
  have hsizeAll : ∀ j (hj : j < s.prog.length) (hj' : j < s.dirSizes.length), Host.layout.size (flatOffsetOf (lay.sortedSectionsExt spec X) m + j) =
      directiveBytes s.prog[j] s.dirSizes[j] := by
    intro j hjF hjd
    have hprog := hget j hjF
    have hent : (flattenDirSizes (lay.sortedSectionsExt spec X))[flatOffsetOf (lay.sortedSectionsExt spec X) m + j]? =
        some s.dirSizes[j] := by
      have h := flattenDirSizes_offset (lay.sortedSectionsExt spec X) (dirSizes_ext hX) m hm j
        (by rw [hsec]; exact hjd)
      simpa only [hsec] using h
    have hsz := flatLayoutExt_size hb hent
    change ((lay.flatLayoutExt spec X).toLayout (lay.flatProgExt spec X)).size _ = _
    rw [Sizes.toLayout_size _ _ hprog]
    generalize s.prog[j] = d
    cases d <;> first | rfl | exact hsz.1 | exact hsz.2
  refine ⟨flatOffsetOf (lay.sortedSectionsExt spec X) m, ⟨hinf, fun j hj => ?_⟩, ?_, hsizeAll⟩
  · cases hd : s.prog[j] with
    | label l =>
      obtain ⟨hkj, hg⟩ := List.getElem?_eq_some_iff.mp (hget j hj)
      exact findIdx?_label_of_nodup Host.prog hnodup hkj (hg.trans hd)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial
  have hbase : Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) m) = Int64.ofNat s.vaddr := by
    have h := flatSecsOk_addrOf (lay.flatLayoutExt spec X) (.int64 0) (lay.sortedSectionsExt spec X) rfl hflat hm
    rw [← Sizes.toLayout_apply, hsec] at h
    exact h
  intro j hj
  induction j with
  | zero => simpa [secOffset] using hbase
  | succ j ih =>
    have hjF : j < s.prog.length := by omega
    have hjd : j < s.dirSizes.length := by omega
    have hprog := hget j hjF
    have hstep : secOffset s (j + 1) = secOffset s j + directiveBytes s.prog[j] s.dirSizes[j] := by
      unfold secOffset
      rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hjF,
        List.getElem?_eq_getElem hjd]
      simp
    rw [← Nat.add_assoc, Host.addrOf_succ hprog, ih (by omega), hsizeAll j hjF hjd, ofNat_add_ofNat, hstep, Nat.add_assoc]

end

#guard_axioms X64ElfLayout.structuralOkExt_addrOf_size

end NativeRustcX64.BinaryBridge
