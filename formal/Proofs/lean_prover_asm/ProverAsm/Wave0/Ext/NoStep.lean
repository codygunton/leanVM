module

public import ProverAsm.Wave0.NoCode
import Elf.X64.Sym.Lemmas
import all Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.ElfWitness

/-! # The present step at a label with no code (a held proposal, untrusted) -/

namespace Wave0.External

open NativeRustc NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge Wave0.Instance

@[expose] public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The present step is stuck at a label with no code** (`spec_empty`'s proof). -/
theorem noStep_at (hX : lay.structuralOkExt spec X = true) {l : _root_.Label}
    (hc : noCodeAt (lay.rawSectionsExt spec X) l = true) :
    letI : _root_.Host := mkX64HostExt spec lay X hX
    ∀ d P, ¬ step1 _root_.Host.exe ⟨d, Kraken.label! l⟩ P := by
  let _ : _root_.Host := mkX64HostExt spec lay X hX
  unfold noCodeAt at hc
  match hv : headAddr (lay.rawSectionsExt spec X) l with
  | none =>
    rw [hv] at hc
    cases hc
  | some v =>
  rw [hv] at hc
  simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨h0, s', hs', hlt⟩ := hc
  obtain ⟨s, hs, hh, rfl⟩ := sec_of_headAddr hv
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs)
  obtain ⟨z, hz, e'⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs')
  have hi : i < (lay.sortedSectionsExt spec X).length := hi
  have hz : z < (lay.sortedSectionsExt spec X).length := hz
  have e : (lay.sortedSectionsExt spec X)[i] = s := e
  have e' : (lay.sortedSectionsExt spec X)[z] = s' := e'
  obtain ⟨rest, ep⟩ := headOf_eq hh
  have hl : Kraken.label! l = _root_.Host.addrOf (flatOffsetOf (lay.sortedSectionsExt spec X) i) := by
    have h := (sortedSec hX hi).1.label (j := 0) (l := l) (by rw [e, ep]; rfl)
    rwa [Nat.add_zero] at h
  have hstuck := no_step hX hi (fun j hj hv => (h0 _ ((mem_sortByVaddr _ _).mp (List.getElem_mem hj))).resolve_left
    (by rw [hv, e]; simp)) hz (by rw [e, e']; exact hlt)
  rw [hl]
  exact hstuck

end

end Wave0.External
