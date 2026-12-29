import ProverAsm.Wave0.Exports
import ProverAsm.LinkedLoader
import Elf.X64.ExtLayout

/-!
# P.03: the linked addresses

What an accepted layout with any further sections `X` gives of addresses, as statements on labels only:

- `section_noWrap`, `sections_apart`: two labelled sections of the layout or of `X` do not wrap around and are apart.
  These cover the relocated tables, the statics, the GOT slots and what `X` places, not two read-only tables, which
  can share bytes.
- `table_placed`: each read-only table is at its alignment and does not wrap around; `placeValue_aligned` is the case
  of the constant that `isa::place_value` reads by an aligned 32-byte move.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64

variable {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- Each section of an accepted layout and of `X` ends below `2 ^ 64`. -/
theorem section_end (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) : s.vaddr + s.byteLen < 2 ^ 64 := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at h
  have hm : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  obtain ⟨m, hlt, rfl⟩ := List.mem_iff_getElem.mp hm
  exact (flatSecsOk_chain _ _ _ h.1.2 m hlt).2.1

/-- **A labelled section is at its label and does not wrap around.** -/
theorem section_noWrap (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    letI : Host := mkX64HostExt spec lay X hX
    (addrOf l).toNat = s.vaddr ∧ NoWrap (addrOf l) s.byteLen := by
  letI : Host := mkX64HostExt spec lay X hX
  have h := section_end hX hs
  have e : (addrOf l).toNat = s.vaddr := by
    unfold addrOf
    rw [label_of_headSecExt hX hs hp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨e, ?_⟩
  unfold NoWrap
  rw [e]
  omega

/-- **Two labelled sections of different labels are apart.** -/
theorem sections_apart (hX : lay.structuralOkExt spec X = true) {s s' : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) (hs' : s' ∈ lay.rawSectionsExt spec X) {l l' : Label} {rest rest' : Program}
    (hp : s.prog = .label l :: rest) (hp' : s'.prog = .label l' :: rest') (hne : l ≠ l') :
    letI : Host := mkX64HostExt spec lay X hX
    Apart (addrOf l) s.byteLen (addrOf l') s'.byteLen := by
  letI : Host := mkX64HostExt spec lay X hX
  unfold Apart
  rw [(section_noWrap hX hs hp).1, (section_noWrap hX hs' hp').1]
  have hpw := List.pairwise_iff_getElem.mp (X64ElfLayout.structuralOkExt_pairwise hX)
  obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.mp hs'
  rcases Nat.lt_trichotomy a b with h | h | h
  · have h := hpw a b ha hb h
    rw [ea, eb] at h
    exact h
  · subst h
    have e := ea.symm.trans eb
    subst e
    rw [hp] at hp'
    exact absurd (Kraken.Directive.label.inj (List.cons.inj hp').1) hne
  · have h := hpw b a hb ha h
    rw [ea, eb] at h
    exact h.symm

/-- Table `j` of a spec: its label's address, its alignment and its end. -/
theorem rodata_placed_at (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hX : lay.structuralOkExt spec X = true)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    letI : Host := mkX64HostExt spec lay X hX
    (addrOf spec.rodataSecs[j].1).toNat = lay.rodataAddrs.getD j 0 ∧
      (addrOf spec.rodataSecs[j].1).toNat % spec.rodataAlign spec.rodataSecs[j].1 = 0 ∧
      (addrOf spec.rodataSecs[j].1).toNat + spec.rodataSecs[j].2.length < 2 ^ 64 := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨_, _, hall⟩ := verifyX64Elf_rodata hok
  obtain ⟨-, -, hal, -, -, -, hlt, -⟩ := hall j hj
  have e : (addrOf spec.rodataSecs[j].1).toNat = lay.rodataAddrs.getD j 0 := by
    unfold addrOf
    rw [structuralOkExt_rodata hX j hj]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  rw [e]
  exact ⟨rfl, hal, hlt⟩

/-- **Each read-only table of the accepted file is at its alignment and does not wrap around.** -/
theorem table_placed (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ t ∈ proverRodata, (addrOf t.1).toNat % tableAlign t.1 = 0 ∧ NoWrap (addrOf t.1) t.2.length := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro t ht
  have hmem : t ∈ proverX64ElfSpec.rodataSecs := by
    rw [spec_rodataSecs]
    exact List.mem_append_left _ ht
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨h1, h2, h3⟩ := rodata_placed_at hok hX hj
  rw [e] at h1 h2 h3
  rw [spec_rodataAlign] at h2
  unfold NoWrap
  exact ⟨h2, Nat.le_of_lt h3⟩

theorem placeValue_mem : ∃ b, ((".LCPI195_0", b) : Label × List UInt8) ∈ proverRodata := by
  have h : ∃ b, ((".LCPI195_0", b) : Label × List UInt8) ∈ proverConstants0 :=
    ⟨_, List.mem_of_getElem? (i := 11) rfl⟩
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨proverConstants, List.mem_of_getElem? (i := 36) rfl, List.mem_flatten.mpr
    ⟨proverConstants0, List.mem_of_getElem? (i := 0) rfl, hb⟩⟩

/-- **`isa::place_value`'s constant is 32-byte aligned** on the accepted file. -/
theorem placeValue_aligned (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (addrOf ".LCPI195_0").toNat % 32 = 0 := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨b, hb⟩ := placeValue_mem
  have h := (table_placed hok hX _ hb).1
  rw [show tableAlign ".LCPI195_0" = 32 by decide +kernel] at h
  exact h

/-- **A static's alignment is the layout's.** The checker compares the alignment of one static only
(`proverDataAlign`, `8` for `dtorsKeyStatic` and `1` for the others), so for another static it is a fact of the
layout that must be evaluated. -/
theorem static_aligned (hX : lay.structuralOkExt proverX64ElfSpec X = true) {n : Nat} {l : Label}
    (hl : l ∈ proverData.map (·.1))
    (hv : (proverData.zip lay.dataAddrs).all (fun t => t.1.1 != l || (t.2 < 2 ^ 64 && t.2 % n == 0)) = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (addrOf l).toNat % n = 0 := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  have hlen : lay.dataAddrs.length = proverX64ElfSpec.dataSecs.length := by
    have h := hX
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h⟩, _⟩, _⟩, _⟩, _⟩ := h
    exact h
  rw [show proverX64ElfSpec.dataSecs = proverData by simp only [proverX64ElfSpec]] at hlen
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  have hlab := structuralOkExt_data hX
  rw [show proverX64ElfSpec.dataSecs = proverData by simp only [proverX64ElfSpec]] at hlab
  have hlab := hlab j hj
  have hz : (proverData[j], lay.dataAddrs.getD j 0) ∈ proverData.zip lay.dataAddrs := by
    have e : lay.dataAddrs.getD j 0 = lay.dataAddrs[j]'(by omega) := by
      simp [List.getD, show j < lay.dataAddrs.length by omega]
    rw [e]
    exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; omega, List.getElem_zip⟩
  have h := List.all_eq_true.mp hv _ hz
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold addrOf
  rw [hlab]
  exact (congrArg (· % n) (Nat.mod_eq_of_lt h.1)).trans h.2

/-- `bounded_dlog`'s `TABLE` is a static of the pinned file. -/
theorem dlogTable_mem : Build.X64.dlogTableLabel ∈ proverData.map (·.1) := by decide +kernel

/-- The checker asks no alignment of `TABLE`. -/
theorem dlogTable_align_one : proverX64ElfSpec.dataAlign Build.X64.dlogTableLabel = 1 := by decide +kernel

end Wave0.LoadBind
