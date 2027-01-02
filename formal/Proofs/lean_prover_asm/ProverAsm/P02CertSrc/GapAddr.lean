module

public import ProverAsm.P02CertSrc.TreeOf
public import ProverAsm.Runtime.X64.StructGap
import all ProverAsm.Runtime.X64.LoadedLayout
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# The addresses of the sections in a gap

- `codeTab_entry`: an entry of the table of labels is a label of a section, inside the section's range.
- `raw_gap`: the sections of the layout with further sections `Y` behind it.
- `gap_addr`: in the host with `Y`, a label of `Y` has the address that `Y` gives it.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

public section

theorem codeTab_entry {ss : List (FlatSec Instr ConstExpr)} (ho : ∀ s ∈ ss, ownOk s = true) {e : Nat × Nat} (he : e ∈ codeTab ss) :
    (∃ l ∈ ss.flatMap fun s ↦ progLabels s.prog, e.1 = labelKey l) ∧ ∃ s ∈ ss, s.vaddr ≤ e.2 ∧ e.2 ≤ s.vaddr + s.byteLen := by
  obtain ⟨s, hs, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨j, l, h1, h2, h3⟩ := codeLabels_sound hv
  refine ⟨⟨l, List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h1, rfl⟩⟩, h2⟩, s, hs, ?_⟩
  have hb : (s.prog.zipWith directiveBytes s.dirSizes).sum = s.byteLen := by
    have := ho s hs
    simp only [ownOk, Bool.and_eq_true, Nat.beq_eq] at this
    exact this.1.2
  have e' : (s.prog.zipWith directiveBytes s.dirSizes).sum = ((s.prog.zipWith directiveBytes s.dirSizes).take j).sum +
      ((s.prog.zipWith directiveBytes s.dirSizes).drop j).sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

theorem raw_gap {fs : List FnAt} {ts : List TabAt} {X Y : List (FlatSec Instr ConstExpr)} :
    (layOf fs ts).rawSectionsExt (specOf fs ts) (X ++ Y) = (fs.map fnSec ++ (ts.map tabSec ++ X)) ++ Y := by
  rw [raw_eq, List.append_assoc, List.append_assoc]

/-- **A label of `Y` has `Y`'s address in the host.** `A` stands for the labels of the other sections `B`, and has none of `Y`'s. -/
theorem gap_addr {spec : X64ElfSpec} {lay : X64ElfLayout} {X B Y : List (FlatSec Instr ConstExpr)} {A : KTree}
    {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hr : lay.rawSectionsExt spec X = B ++ Y) (hA : passOk A 0 (codeTab B) = true)
    (hnew : ∀ e ∈ codeTab Y, A.get e.1 = none) (hn : ((codeTab Y).map (·.1)).Nodup) {l : _root_.Label} {a : Nat}
    (h : (labelKey l, a) ∈ codeTab Y) (ha : a < 2 ^ 64) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (ProverAsm.Runtime.addrOf l).toNat = a := by
  refine labelAt_addr hX (codeTab_at ?_) ha
  have hE : codeTab (B ++ Y) = codeTab B ++ codeTab Y := List.flatMap_append
  unfold addrIn
  rw [hr, hE, List.find?_append]
  have h1 : ((codeTab B).find? fun e ↦ Nat.beq (labelKey l) e.1) = none := List.find?_eq_none.mpr fun e he hk ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have := passOk_get hA j hj
    rw [← Nat.eq_of_beq_eq_true hk, hnew _ h] at this
    cases this
  rw [h1, Option.none_or]
  cases h2 : (codeTab Y).find? fun e ↦ Nat.beq (labelKey l) e.1 with
  | none => exact absurd (Nat.beq_refl _) (List.find?_eq_none.mp h2 _ h)
  | some e =>
    have hk := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) h2)
    obtain ⟨i, hi, e1⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some h2)
    obtain ⟨j, hj, e2⟩ := List.mem_iff_getElem.mp h
    have := (List.nodup_iff_injective_getElem.mp hn) (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩)
      (by simp [e1, e2, ← hk])
    obtain rfl : i = j := congrArg Fin.val this
    rw [e1] at e2
    rw [e2]
    rfl

end

#guard_axioms gap_addr

end ProverAsm.Runtime.X64
