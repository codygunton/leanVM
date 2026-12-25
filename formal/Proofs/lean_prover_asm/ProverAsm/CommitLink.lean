module

public import Bridge.ProverAsm.StatementX64.BinaryX64
public import ProverAsm.CommitImage

/-!
# Which tables of a checked layout are apart

`structuralOk` accepts a layout only if its sections, sorted by address, follow each other without sharing a byte
(`flatSecsOk`). So on the host of a layout checked against `proverX64ElfSpec`:

- two relocated tables of different labels are apart (`relroApart_of_layout`);
- the round constants are apart from `CommitPre`'s tables (`rcOffTables_of_layout`): this one only while
  `structuralOk` rejects two read-only tables that share bytes.

Neither reads the ELF's bytes: `verifyX64Elf` runs `structuralOk` on the real file's layout
(`verifyX64Elf_structuralOk`). The `tls_index`es are not sections of the layout, so it says nothing of them.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

public section

/-- **Checked sections follow each other**, each below `2 ^ 64`. -/
theorem flatSecsOk_pairwise {I C : Type} (l : Sizes) : ∀ (ss : List (FlatSec I C)) (k : Nat),
    flatSecsOk l ss k = true →
      (ss.Pairwise fun s t ↦ s.vaddr + s.byteLen ≤ t.vaddr) ∧ ∀ s ∈ ss, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _ => ⟨List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | [s], _, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact h.2⟩
  | s₁ :: s₂ :: rest, k, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb⟩ := flatSecsOk_pairwise l (s₂ :: rest) _ h.2
    have h12 := h.1.2
    have hb2 := hb s₂ List.mem_cons_self
    refine ⟨List.pairwise_cons.mpr ⟨fun t ht ↦ ?_, hp⟩, fun s hs ↦ ?_⟩
    · rcases List.mem_cons.mp ht with e | ht
      · rw [e]
        exact h12
      · have := List.rel_of_pairwise_cons hp ht
        omega
    · rcases List.mem_cons.mp hs with e | hs
      · rw [e]
        omega
      · exact hb s hs

/-- Two sections of a checked layout of different first labels do not overlap, and lie below `2 ^ 64`. -/
theorem X64ElfLayout.sections_apart (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {s t : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSections spec)
    (ht : t ∈ lay.rawSections spec) (hne : s ≠ t) :
    s.vaddr + s.byteLen < 2 ^ 64 ∧ t.vaddr + t.byteLen < 2 ^ 64 ∧
      (s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr) := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨_, hflat⟩, _⟩ := hst
  obtain ⟨hp, hb⟩ := flatSecsOk_pairwise _ _ _ hflat
  have hs' : s ∈ lay.sortedSections spec := (mem_sortByVaddr _ _).mpr hs
  have ht' : t ∈ lay.sortedSections spec := (mem_sortByVaddr _ _).mpr ht
  refine ⟨hb s hs', hb t ht', ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht'
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact .inl (List.pairwise_iff_getElem.mp hp i j hi hj h)
  · subst h
    exact absurd rfl hne
  · exact .inr (List.pairwise_iff_getElem.mp hp j i hj hi h)

/-- Table `j` of `spec.relroSecs` is a section of a layout as long as the list. -/
theorem X64ElfLayout.relroSec_mem (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlen : lay.relroAddrs.length = spec.relroSecs.length) {j : Nat} (hj : j < spec.relroSecs.length) :
    x64RelroFlatSec spec.relroSecs[j].1 spec.relroSecs[j].2 (lay.relroAddrs.getD j 0) ∈ lay.rawSections spec := by
  have hj2 : j < lay.relroAddrs.length := by omega
  rw [show lay.relroAddrs.getD j 0 = lay.relroAddrs[j] by simp [List.getD, hj2]]
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ ?_)))
  have hz : j < (spec.relroSecs.zip lay.relroAddrs).length := by rw [List.length_zip]; omega
  refine List.mem_map.mpr ⟨(spec.relroSecs.zip lay.relroAddrs)[j], List.getElem_mem hz, ?_⟩
  simp [List.getElem_zip]

/-- Table `j` of `spec.rodataSecs` is a section of a layout as long as the list. -/
theorem X64ElfLayout.rodataSec_mem (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlen : lay.rodataAddrs.length = spec.rodataSecs.length) {j : Nat} (hj : j < spec.rodataSecs.length) :
    x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 (lay.rodataAddrs.getD j 0) ∈
      lay.rawSections spec := by
  have hj2 : j < lay.rodataAddrs.length := by omega
  rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by simp [List.getD, hj2]]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  have hz : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by rw [List.length_zip]; omega
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hz, ?_⟩
  simp [List.getElem_zip]

/-- Address ranges below `2 ^ 64` that do not overlap, as `Apart`. -/
private theorem apart_ofNat {a b n k : Nat} (ha : a + n < 2 ^ 64) (hb : b + k < 2 ^ 64)
    (h : a + n ≤ b ∨ b + k ≤ a) : Apart (Int64.ofNat a).toBitVec n (Int64.ofNat b).toBitVec k := by
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  unfold Apart
  rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  exact h

/-- **Two relocated tables of a checked layout, of different labels, are apart** on its host. -/
theorem X64ElfLayout.relro_apart (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {i j : Nat} (hi : i < spec.relroSecs.length)
    (hj : j < spec.relroSecs.length) (hne : spec.relroSecs[i].1 ≠ spec.relroSecs[j].1) :
    letI : Host := mkX64Host spec lay hst
    Apart (label! spec.relroSecs[i].1).toBitVec (spec.relroSecs[i].2.map RelroItem.size).sum
      (label! spec.relroSecs[j].1).toBitVec (spec.relroSecs[j].2.map RelroItem.size).sum := by
  letI : Host := mkX64Host spec lay hst
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩ := hst'
  obtain ⟨h1, h2, h3⟩ := X64ElfLayout.sections_apart spec lay hst (X64ElfLayout.relroSec_mem spec lay hlen hi)
    (X64ElfLayout.relroSec_mem spec lay hlen hj) fun e ↦ hne (by
      have h := congrArg (fun s : FlatSec Instr ConstExpr ↦ s.prog.head?) e
      simpa [x64RelroFlatSec] using h)
  rw [X64ElfLayout.structuralOk_relro spec lay hst i hi, X64ElfLayout.structuralOk_relro spec lay hst j hj]
  exact apart_ofNat h1 h2 h3

/-- **Two read-only tables of a checked layout, of different labels, are apart** on its host. -/
theorem X64ElfLayout.rodata_apart (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) {i j : Nat} (hi : i < spec.rodataSecs.length)
    (hj : j < spec.rodataSecs.length) (hne : spec.rodataSecs[i].1 ≠ spec.rodataSecs[j].1) :
    letI : Host := mkX64Host spec lay hst
    Apart (label! spec.rodataSecs[i].1).toBitVec spec.rodataSecs[i].2.length
      (label! spec.rodataSecs[j].1).toBitVec spec.rodataSecs[j].2.length := by
  letI : Host := mkX64Host spec lay hst
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hst'
  obtain ⟨h1, h2, h3⟩ := X64ElfLayout.sections_apart spec lay hst (X64ElfLayout.rodataSec_mem spec lay hlen hi)
    (X64ElfLayout.rodataSec_mem spec lay hlen hj) fun e ↦ hne (by
      have h := congrArg (fun s : FlatSec Instr ConstExpr ↦ s.prog.head?) e
      simpa [x64RodataFlatSec] using h)
  have hro := (X64ElfLayout.structuralOk_layout spec lay hst).2.1
  rw [hro i hi, hro j hj]
  exact apart_ofNat h1 h2 h3

end

end NativeRustcX64.BinaryBridge

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement

public section

-- `dsimp` reads the fields off the spec: matching them by unfolding could evaluate `proverRodata`'s `eraseDups`.
private theorem spec_rodata : proverX64ElfSpec.rodataSecs = proverRodata := by
  dsimp only [proverX64ElfSpec]

private theorem spec_relro : proverX64ElfSpec.relroSecs = proverRelro := by
  dsimp only [proverX64ElfSpec]

private theorem tables_ne_rc : ∀ t ∈ Commit.X64.commitTables, labelKey t.1 ≠ labelKey Keccak.rcLabel := by
  decide +kernel

private theorem rc_length : Keccak.rcBytes.length = 192 := by
  decide +kernel

/-- **Two relocated tables of different labels are apart** on the host of a checked layout. -/
theorem relroApart_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true) :
    @RelroApart (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay hst)) := by
  intro t ht t' ht' hne
  rw [← spec_relro] at ht ht'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht'
  exact X64ElfLayout.relro_apart proverX64ElfSpec lay hst hi hj hne

/-- **The round constants are apart from `CommitPre`'s tables** on the host of a checked layout. -/
theorem rcOffTables_of_layout (lay : X64ElfLayout) (hst : lay.structuralOk proverX64ElfSpec = true) :
    @RcOffTables (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay hst)) := by
  intro t ht
  have hne : t.1 ≠ Keccak.rcLabel := fun e ↦ tables_ne_rc t ht (congrArg labelKey e)
  have hr := rcTable_mem
  have htR := commitTables_mem ht
  rw [← spec_rodata] at hr htR
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 htR
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hr
  have h := X64ElfLayout.rodata_apart proverX64ElfSpec lay hst hi hj (by rw [e]; exact hne)
  rw [e] at h
  simp only [rc_length] at h
  exact h

end

end ProverAsm.Statement.X64
