module

public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge
import Elf.X64.Linear

/-!
# The labels of the checked sections on the host with further sections

On the `Host` that `mkX64HostExt` builds from an accepted layout and further sections `X`:

- `label_of_headSecExt`: a section's first label is at the section's address;
- `structuralOkExt_rodata`, `structuralOkExt_relro`, `structuralOkExt_data`: each table's and static's label at its
  address in the layout, as `verifyX64Elf_layout`, `verifyX64Elf_relro` and `verifyX64Elf_data` have it without `X`;
- `structuralOkExt_codeHeads_ne`: two checked functions that begin with different labels, each with an instruction, are
  at different addresses.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

public section

private theorem sumIdx_ge {α : Type _} (g : Nat → α → Nat) :
    ∀ (as : List α) (i acc : Nat), acc ≤ sumIdx g as i acc
  | [], _, _ => Nat.le_refl _
  | a :: as, i, acc => Nat.le_trans (Nat.le_add_right _ _) (sumIdx_ge g as (i + 1) (acc + g i a))

private theorem sumIdx_pos_of_instr {I C : Type} (l : Sizes) :
    ∀ (p : Kraken.Program I C) (i acc : Nat) {x : I}, Kraken.Directive.instr x ∈ p →
      0 < sumIdx (fun j d => l.size d j) p i acc
  | [], _, _, _, h => by simp at h
  | d :: ds, i, acc, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · have h1 := l.instrSize_pos i
      have h2 := sumIdx_ge (fun j (d : Kraken.Directive I C) => l.size d j) ds (i + 1)
        (acc + l.size (.instr x : Kraken.Directive I C) i)
      simp only [Sizes.size] at h2
      simp only [sumIdx, Sizes.size]
      omega
    · exact sumIdx_pos_of_instr l ds (i + 1) _ h

/-- A section that holds an instruction takes at least a byte. -/
theorem progByteSize_pos {I C : Type} (l : Sizes) {p : Kraken.Program I C} (k : Nat)
    {x : I} (h : Kraken.Directive.instr x ∈ p) : 0 < progByteSize l p k :=
  sumIdx_pos_of_instr l p k 0 h

/-- **The sections `flatSecsOk` accepts, in order**: each takes the bytes `progByteSize` gives its program at some
directive index, ends below `2 ^ 64`, and ends at or before every later section's start. -/
theorem flatSecsOk_chain {I C : Type} (l : Sizes) :
    ∀ (secs : List (FlatSec I C)) (k : Nat), flatSecsOk l secs k = true →
      ∀ m (hm : m < secs.length), (∃ k', progByteSize l secs[m].prog k' = secs[m].byteLen) ∧
        secs[m].vaddr + secs[m].byteLen < 2 ^ 64 ∧
        ∀ m' (hm' : m' < secs.length), m < m' → secs[m].vaddr + secs[m].byteLen ≤ secs[m'].vaddr
  | [], _, _, m, hm => by simp at hm
  | [s], k, hok, m, hm => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    exact ⟨⟨k, hok.1⟩, hok.2, fun m' hm' h => by simp at hm'; omega⟩
  | s₁ :: s₂ :: rest, k, hok, m, hm => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hsz1, hle⟩, hrest⟩ := hok
    have ih := flatSecsOk_chain l (s₂ :: rest) (k + s₁.prog.length + 1) hrest
    cases m with
    | zero =>
      obtain ⟨-, hlt2, hb2⟩ := ih 0 (by simp)
      simp only [List.getElem_cons_zero] at hlt2 hb2 ⊢
      refine ⟨⟨k, hsz1⟩, by omega, fun m' hm' h => ?_⟩
      cases m' with
      | zero => omega
      | succ m' =>
        simp only [List.getElem_cons_succ]
        cases m' with
        | zero => simpa using hle
        | succ m'' =>
          have := hb2 (m'' + 1) (by simp at hm' ⊢; omega) (by omega)
          simp only [List.getElem_cons_succ] at this ⊢
          omega
    | succ m =>
      have hm1 : m < (s₂ :: rest).length := by simp at hm ⊢; omega
      obtain ⟨hk, hlt, hb⟩ := ih m hm1
      refine ⟨hk, hlt, fun m' hm' h => ?_⟩
      cases m' with
      | zero => omega
      | succ m' => exact hb m' (by simp at hm' ⊢; omega) (by omega)

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- A section `[.label l, …]`, checked or of `X`, puts `l` at the section's address. -/
theorem label_of_headSecExt (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {l : _root_.Label} {rest : _root_.Program} (hp : s.prog = .label l :: rest) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) l = Int64.ofNat s.vaddr := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨k, hP, ha⟩ := X64ElfLayout.structuralOkExt_placed spec lay X hX hs
  have h := hP.label (j := 0) (l := l) (by rw [hp]; rfl)
  rw [Nat.add_zero, ha] at h
  exact h

/-- **The read-only tables' labels** on the host with `X`: each at its address in the layout. -/
theorem structuralOkExt_rodata (hX : lay.structuralOkExt spec X = true) :
    ∀ j (hj : j < spec.rodataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0) := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro j hj
  have hj' : j < lay.rodataAddrs.length := by omega
  rw [show lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] by simp [List.getD, hj']]
  obtain ⟨bs, hmem⟩ := mem_rawSections_rodata spec lay hlen hj
  exact label_of_headSecExt hX (List.mem_append_left X hmem) (rest := [_]) rfl

/-- **The relocated tables' labels** on the host with `X`. -/
theorem structuralOkExt_relro (hX : lay.structuralOkExt spec X = true) :
    ∀ j (hj : j < spec.relroSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) spec.relroSecs[j].1 =
        Int64.ofNat (lay.relroAddrs.getD j 0) := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro j hj
  have hj' : j < lay.relroAddrs.length := by omega
  rw [show lay.relroAddrs.getD j 0 = lay.relroAddrs[j] by simp [List.getD, hj']]
  exact label_of_headSecExt hX (List.mem_append_left X (mem_rawSections_relro spec lay hlen hj)) (rest := _) rfl

/-- **The statics' labels** on the host with `X`. -/
theorem structuralOkExt_data (hX : lay.structuralOkExt spec X = true) :
    ∀ j (hj : j < spec.dataSecs.length),
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) spec.dataSecs[j].1 =
        Int64.ofNat (lay.dataAddrs.getD j 0) := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlen⟩, _⟩, _⟩, _⟩, _⟩ := h
  intro j hj
  have hj' : j < lay.dataAddrs.length := by omega
  rw [show lay.dataAddrs.getD j 0 = lay.dataAddrs[j] by simp [List.getD, hj']]
  exact label_of_headSecExt hX (List.mem_append_left X (mem_rawSections_data spec lay hlen hj)) (rest := _) rfl

/-- A checked function's section, among the sorted sections with `X`. -/
theorem exists_codeSec (hX : lay.structuralOkExt spec X = true) {i : Nat} (hi : i < spec.codeFns.length) :
    ∃ s, s ∈ lay.rawSectionsExt spec X ∧ s.prog = spec.codeFns[i].2 := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨_, List.mem_append_left X (mem_rawSections_code spec lay hlenC hlenS hi), rfl⟩

/-- **Two checked functions are apart** on the host with `X`: functions `i` and `j` that begin with labels `l ≠ l'` and
each hold an instruction are at different addresses. The sections do not overlap, and each takes a byte. -/
theorem structuralOkExt_codeHeads_ne (hX : lay.structuralOkExt spec X = true) {i j : Nat}
    (hi : i < spec.codeFns.length) (hj : j < spec.codeFns.length) {l l' : _root_.Label} {rest rest' : _root_.Program}
    (hp : spec.codeFns[i].2 = .label l :: rest) (hp' : spec.codeFns[j].2 = .label l' :: rest') {x x' : Instr}
    (hx : (.instr x : _root_.Directive) ∈ spec.codeFns[i].2) (hx' : (.instr x' : _root_.Directive) ∈ spec.codeFns[j].2)
    (hne : l ≠ l') :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) l ≠
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt spec lay X hX)) l' := by
  obtain ⟨s, hs, es⟩ := exists_codeSec hX hi
  obtain ⟨s', hs', es'⟩ := exists_codeSec hX hj
  rw [← es] at hp hx
  rw [← es'] at hp' hx'
  rw [label_of_headSecExt hX hs hp, label_of_headSecExt hX hs' hp']
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  have hch := flatSecsOk_chain _ _ 0 h.1.2
  have hpos : ∀ n (hn : n < (lay.sortedSectionsExt spec X).length) {y : Instr},
      (.instr y : _root_.Directive) ∈ (lay.sortedSectionsExt spec X)[n].prog →
        0 < (lay.sortedSectionsExt spec X)[n].byteLen := fun n hn y hy ↦ by
    obtain ⟨k, hk⟩ := (hch n hn).1
    rw [← hk]
    exact progByteSize_pos _ k hy
  have hofNat : ∀ {a b : Nat}, a < b → b < 2 ^ 64 → Int64.ofNat a ≠ Int64.ofNat b := fun hab hb h ↦ by
    have h' := congrArg (fun v : Int64 ↦ v.toBitVec.toNat) h
    have e (n : Nat) : (Int64.ofNat n).toBitVec.toNat = n % 2 ^ 64 := rfl
    simp only [e, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_trans hab hb)] at h'
    omega
  have hmem : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  have hmem' : s' ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs'
  obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨m', hm', e'⟩ := List.mem_iff_getElem.mp hmem'
  rcases Nat.lt_trichotomy m m' with h | rfl | h
  · have h1 := (hch m hm).2.2 m' hm' h
    have h2 := (hch m' hm').2.1
    have h3 := hpos m hm (e ▸ hx)
    rw [e, e'] at h1
    rw [e'] at h2
    rw [e] at h3
    exact hofNat (by omega) (by omega)
  · obtain rfl : s = s' := e.symm.trans e'
    exact absurd (Kraken.Directive.label.inj (List.cons.inj (hp.symm.trans hp')).1) hne
  · have h1 := (hch m' hm').2.2 m hm h
    have h2 := (hch m hm).2.1
    have h3 := hpos m' hm' (e' ▸ hx')
    rw [e, e'] at h1
    rw [e] at h2
    rw [e'] at h3
    exact fun heq ↦ hofNat (by omega) (by omega) heq.symm

/-- **A section's place in the sorted sections with `X`**: its index `m`, and the section placed at that index's
offset. -/
theorem structuralOkExt_placedAt (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ m, (lay.sortedSectionsExt spec X)[m]? = some s ∧
      Placed s.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
  letI host : Host := mkX64HostExt spec lay X hX
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at h
  have hnodup : (progLabels (lay.flatProgExt spec X)).Nodup := nodup_of_labelKeys (allDistinct_sound h.2)
  have hmem : s ∈ lay.sortedSectionsExt spec X := (mem_sortByVaddr _ _).mpr hs
  obtain ⟨m, hm, hsec⟩ := List.mem_iff_getElem.mp hmem
  have hinf : s.prog.IsInfixAt Host.prog (flatOffsetOf (lay.sortedSectionsExt spec X) m) := by
    have h := flat_isInfixAt (.int64 0) (lay.sortedSectionsExt spec X) m hm
    rw [hsec] at h
    exact h
  refine ⟨m, (List.getElem?_eq_getElem hm).trans (congrArg some hsec), hinf, fun j hj => ?_⟩
  cases hd : s.prog[j] with
  | label l =>
    obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
    exact findIdx?_label_of_nodup Host.prog hnodup hkj (hget.trans hd)
  | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => trivial

private theorem mem_flattenProg_label {z : ConstExpr} {l : _root_.Label} :
    ∀ {secs : List (FlatSec Instr ConstExpr)}, (.label l : _root_.Directive) ∈ flattenProg z secs →
      ∃ s ∈ secs, (.label l : _root_.Directive) ∈ s.prog
  | [], h => by simp [flattenProg] at h
  | [s], h => ⟨s, by simp, by simpa [flattenProg] using h⟩
  | s₁ :: s₂ :: rest, h => by
    simp only [flattenProg, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    rcases h with h | h
    · exact ⟨s₁, by simp, h⟩
    · obtain ⟨s, hs, hl⟩ := mem_flattenProg_label h
      exact ⟨s, List.mem_cons_of_mem _ hs, hl⟩

private theorem mem_of_progLabels {l : _root_.Label} {p : _root_.Program} (h : l ∈ progLabels p) :
    (.label l : _root_.Directive) ∈ p := by
  obtain ⟨d, hd, e⟩ := List.mem_filterMap.mp h
  cases d <;> simp only [labelOf, Option.some.injEq, reduceCtorEq] at e
  exact e ▸ hd

/-- A label that a checked section or one of `X` defines is in a section's program. -/
theorem exists_labelSec {l : _root_.Label}
    (h : l ∈ progLabels (lay.flatProg spec) ∨ l ∈ progLabels (X.flatMap (·.prog))) :
    ∃ s ∈ lay.rawSectionsExt spec X, (.label l : _root_.Directive) ∈ s.prog := by
  rcases h with h | h
  · obtain ⟨s, hs, hl⟩ := mem_flattenProg_label (mem_of_progLabels h)
    exact ⟨s, List.mem_append_left X ((mem_sortByVaddr _ _).mp hs), hl⟩
  · obtain ⟨s, hs, hl⟩ := List.mem_flatMap.mp (mem_of_progLabels h)
    exact ⟨s, List.mem_append_right _ hs, hl⟩

end

end NativeRustcX64.BinaryBridge
