module

public import ProverAsm.P02CertSrc.OldGot
public import ProverAsm.P02CertSrc.FrozenPlaced
import all Elf.X64.HostExt
import all ProverAsm.Runtime.X64.LoadedLayout
import ProverAsm.Heavy

/-!
# The host of the old checker

The old `mkX64HostExt` is main's, on the same sections: main's for a specification that has the functions only, with all other sections as further ones (`oldHost_eq`). So main's lemmas give the
place, the addresses and the sizes of each section of the old host (`old_placed`), and the address of each label of the old label table (`old_label`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64

/-- Main's specification with the functions of the old one, and nothing else. -/
def codeSpec (spec : OldElf.X64ElfSpec) : X64ElfSpec := { codeFns := spec.codeFns, rodataSecs := [], gotSyms := [], hiddenSyms := [] }

def codeLay (lay : OldElf.X64ElfLayout) : X64ElfLayout := { codeAddrs := lay.codeAddrs, instrSizes := lay.instrSizes, rodataAddrs := [], gotAddrs := [] }

/-- The sections of the old layout that are not code, and the further ones. -/
def restSecs (spec : OldElf.X64ElfSpec) (lay : OldElf.X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : List (FlatSec Instr ConstExpr) :=
  lay.rodataSections spec ++ (lay.gotAddrs.map (fun (sym, va) ↦ x64GotFlatSec sym va) ++
    ((spec.relroSecs.zip lay.relroAddrs).map (fun (rt, va) ↦ OldElf.x64RelroFlatSec rt.1 rt.2 va) ++
      ((spec.dataSecs.zip lay.dataAddrs).map (fun (dt, va) ↦ OldElf.x64RelroFlatSec dt.1 dt.2 va) ++
        lay.dtpoffAddrs.map (fun (l, va) ↦ OldElf.x64DtpoffFlatSec l va)))) ++ X

variable {spec : OldElf.X64ElfSpec} {lay : OldElf.X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem raw_old : lay.rawSectionsExt spec X = (codeLay lay).rawSectionsExt (codeSpec spec) (restSecs spec lay X) := by
  unfold OldElf.X64ElfLayout.rawSectionsExt OldElf.X64ElfLayout.rawSections X64ElfLayout.rawSectionsExt X64ElfLayout.rawSections restSecs codeLay codeSpec
  simp only [List.zip_nil_left, List.map_nil, List.append_nil, List.append_assoc]

/-- The host of a list of sections. -/
private def secsSizes (R : List (FlatSec Instr ConstExpr)) : Sizes :=
  { start := flatStartAddr (sortByVaddr R)
    instrSize := fun i ↦ max 1 ((NatTree.ofList (flattenDirSizes (sortByVaddr R))).get i)
    instrSize_pos := fun _ ↦ by omega
    alignSize := fun i ↦ max 1 ((NatTree.ofList (flattenDirSizes (sortByVaddr R))).get i) }

private def secsOk (b : Bool) (R : List (FlatSec Instr ConstExpr)) : Bool :=
  b && decide ((flattenDirSizes (sortByVaddr R)).length ≤ 1048576) && flatSecsOk (secsSizes R) (sortByVaddr R) 0 &&
    allDistinct ((progLabels (flattenProg (.int64 0) (sortByVaddr R))).map labelKey)

private theorem host_congr {R R' : List (FlatSec Instr ConstExpr)} (e : R = R') (h) (h') (hl) (hl') :
    ({ prog := flattenProg (.int64 0) (sortByVaddr R), layout := (secsSizes R).toLayout _, addr_determines_offset := h, library := .none _ _, refuses := True, tp := 0,
        secs := flatSecRanges (sortByVaddr R), secs_law := hl } : Host) =
      { prog := flattenProg (.int64 0) (sortByVaddr R'), layout := (secsSizes R').toLayout _, addr_determines_offset := h', library := .none _ _, refuses := True, tp := 0,
        secs := flatSecRanges (sortByVaddr R'), secs_law := hl' } := by
  subst e
  rfl

theorem structural_code (hX : lay.structuralOkExt spec X = true) :
    (codeLay lay).structuralOkExt (codeSpec spec) (restSecs spec lay X) = true := by
  have hall : ∀ s ∈ lay.rawSectionsExt spec X, s.dirSizes.length = s.prog.length := fun s hs ↦ by
    rcases List.mem_append.mp hs with h | h
    · exact OldElf.X64ElfLayout.rawSections_dirSizes spec lay s h
    · exact OldElf.X64ElfLayout.structuralOkExt_dirSizes hX s h
  rw [raw_old] at hall
  have h : secsOk (decide (lay.codeAddrs.length = spec.codeFns.length) && decide (lay.instrSizes.length = spec.codeFns.length) &&
      decide (lay.rodataAddrs.length = spec.rodataSecs.length) && decide (lay.relroAddrs.length = spec.relroSecs.length) &&
      decide (lay.dataAddrs.length = spec.dataSecs.length) && X.all (fun s ↦ s.dirSizes.length == s.prog.length)) (lay.rawSectionsExt spec X) = true := hX
  rw [raw_old] at h
  unfold secsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h7⟩, h8⟩, h9⟩ := h
  have h : secsOk (decide (lay.codeAddrs.length = spec.codeFns.length) && decide (lay.instrSizes.length = spec.codeFns.length) && decide (0 = 0) &&
      (restSecs spec lay X).all (fun s ↦ s.dirSizes.length == s.prog.length)) ((codeLay lay).rawSectionsExt (codeSpec spec) (restSecs spec lay X)) = true := by
    unfold secsOk
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨h0.1.1.1.1, rfl⟩, List.all_eq_true.mpr fun s hs ↦ beq_iff_eq.mpr (hall s (List.mem_append_right _ hs))⟩, h7⟩, h8⟩, h9⟩
  exact h

/-- **The old host is main's**, with the sections of the old layout that are not code as further ones. -/
theorem oldHost_eq (hX : lay.structuralOkExt spec X = true) :
    OldElf.mkX64HostExt spec lay X hX = mkX64HostExt (codeSpec spec) (codeLay lay) (restSecs spec lay X) (structural_code hX) (.none _ _) True 0 :=
  host_congr raw_old _ _ _ _

public section

/-- **Each section of the old host is placed, with the address and the size of each directive.** -/
theorem old_placed (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X) :
    letI : Host := OldElf.mkX64HostExt spec lay X hX
    ∃ k, Placed s.prog k ∧ (∀ j ≤ s.prog.length, Host.addrOf (k + j) = Int64.ofNat (s.vaddr + secOffset s j)) ∧
      ∀ j (hj : j < s.prog.length) (hj' : j < s.dirSizes.length), Host.layout.size (k + j) = directiveBytes s.prog[j] s.dirSizes[j] := by
  rw [oldHost_eq]
  rw [raw_old] at hs
  exact X64ElfLayout.structuralOkExt_addrOf_size (structural_code hX) hs

/-- **A label of a section of the old host is at its place.** -/
theorem old_label (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X) {j : Nat} {l : Label}
    (hj : s.prog[j]? = some (.label l)) :
    letI : Host := OldElf.mkX64HostExt spec lay X hX
    Kraken.Labels.label? l = some (Int64.ofNat (s.vaddr + secOffset s j)) := by
  let host : Host := OldElf.mkX64HostExt spec lay X hX
  obtain ⟨k, hP, ha, -⟩ := old_placed hX hs
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hj
  have h := hP.2 j hlt
  rw [e] at h
  have hk : Host.prog.findIdx? (·.isLabel l) = some (k + j) := by
    rw [← show Host.prog.findIdx? (· = .label l) = some (k + j) from h]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  exact (Kraken.label?_eq_some_addrOf hk).trans (congrArg some (ha j (Nat.le_of_lt hlt)))

theorem secOffset_zero (s : FlatSec Instr ConstExpr) : secOffset s 0 = 0 := by simp [secOffset]

theorem programLabels_mem : ∀ (p : _root_.Program) (szs : List Nat) (a : Nat), ∀ e ∈ x64ProgramLabels a p szs, ∃ j : Nat, p[j]? = some (.label e.1)
  | [], _, _, _, h => by simp [x64ProgramLabels] at h
  | d :: ds, szs, a, e, h => by
    have next : ∀ {b ns}, e ∈ x64ProgramLabels b ds ns → ∃ j : Nat, (d :: ds)[j]? = some (.label e.1) := fun h ↦ by
      obtain ⟨j, hj⟩ := programLabels_mem ds _ _ e h
      exact ⟨j + 1, hj⟩
    cases d with
    | label l =>
      rcases List.mem_cons.mp (by simpa only [x64ProgramLabels] using h) with rfl | h
      · exact ⟨0, rfl⟩
      · exact next h
    | _ => cases szs <;> exact next (by simpa only [x64ProgramLabels] using h)

/-- **Each entry of the old label table** is a label of a function, or the label at the head of another section, which the old host has at its address. -/
theorem old_table (hX : lay.structuralOkExt spec X = true) {l : Label} {v : Nat} (h : (l, v) ∈ lay.labelTable spec) :
    (∃ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, (l, v) ∈ x64ProgramLabels x.1.2 x.1.1.2 x.2) ∨
      @Kraken.Labels.label? (@instLabelsOfHost (OldElf.mkX64HostExt spec lay X hX)) l = some (Int64.ofNat v) := by
  have head : ∀ s ∈ lay.rawSections spec, s.prog[0]? = some (.label l) → s.vaddr = v →
      @Kraken.Labels.label? (@instLabelsOfHost (OldElf.mkX64HostExt spec lay X hX)) l = some (Int64.ofNat v) := by
    intro s hs hp e
    have := old_label hX (List.mem_append_left X hs) hp
    rw [secOffset_zero, e] at this
    exact this
  unfold OldElf.X64ElfLayout.rawSections at head
  unfold OldElf.X64ElfLayout.labelTable at h
  simp only [List.mem_append] at h head
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact .inl (List.mem_flatMap.mp h)
  · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    unfold OldElf.X64ElfLayout.rodataSections at head
    split at head
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ht
      refine .inr (head _ (.inr (.inl (List.mem_mapIdx.mpr ⟨i, hi, rfl⟩))) ?_ ?_) <;> rw [e] <;> rfl
    · exact .inr (head _ (.inr (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩))) rfl rfl)
  · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr (head _ (.inr (.inr (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩)))) rfl rfl)
  · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr (head _ (.inr (.inr (.inr (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩))))) rfl rfl)
  · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact .inr (head _ (.inr (.inr (.inr (.inr (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩)))))) rfl rfl)
  · exact .inr (head _ (.inr (.inr (.inr (.inr (.inr (List.mem_map.mpr ⟨(l, v), h, rfl⟩)))))) rfl rfl)

theorem code_table {l : Label} {v : Nat} {x : ((String × _root_.Program) × Nat) × List Nat} (hx : x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes)
    (h : (l, v) ∈ x64ProgramLabels x.1.2 x.1.1.2 x.2) : (l, v) ∈ lay.labelTable spec := by
  unfold OldElf.X64ElfLayout.labelTable
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨x, hx, h⟩)))))

theorem rodata_table {t : (Label × List UInt8) × Nat} (h : t ∈ spec.rodataSecs.zip lay.rodataAddrs) : (t.1.1, t.2) ∈ lay.labelTable spec := by
  unfold OldElf.X64ElfLayout.labelTable
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨t, h, rfl⟩)))))

theorem data_table {t : (Label × List OldElf.RelroItem) × Nat} (h : t ∈ spec.dataSecs.zip lay.dataAddrs) : (t.1.1, t.2) ∈ lay.labelTable spec := by
  unfold OldElf.X64ElfLayout.labelTable
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨t, h, rfl⟩))

end

#guard_axioms old_table
#guard_axioms old_placed
#guard_axioms old_label

end ProverAsm.P02CertSrc
