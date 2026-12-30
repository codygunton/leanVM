module

public import ProverAsm.Runtime.X64.LayoutShards
public import ProverAsm.Runtime.X64.KeyName
import all ProverAsm.Runtime.X64.StructFast
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# The checker's table of labels

`verifyX64Elf` and the end statement look labels up in `labelTable`. `labelTable_ok`: in a layout that is certified by parts, each entry of it has the
address that `layoutAddr` gives; `layoutAddr_of_parts`: that is a look-up in the tree. The one new test is that no size of an instruction is 0.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

public section

/-- A label is not after the end of its section. -/
private theorem label_le : ∀ (p : Program) (ns : List Nat) (a : Nat), ∀ e ∈ codeLabels p ns a, e.2 ≤ a + (p.zipWith directiveBytes ns).sum
  | [], _, _, _, h => by simp [codeLabels] at h
  | d :: ds, [], _, _, h => by cases d <;> simp [codeLabels] at h
  | d :: ds, n :: ns, a, e, h => by
    have ih := label_le ds ns
    rw [List.zipWith_cons_cons, List.sum_cons]
    cases d with
    | label l =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · have := ih a e h
        omega
    | _ =>
      have := ih _ e h
      omega

/-- The labels of the table are the section's, when each size is that of an instruction. -/
private theorem labels_sub : ∀ (p : Program) (szs : List Nat) (a : Nat), (∀ s ∈ szs, 0 < s) →
    (p.zipWith directiveBytes (instrSizeList p szs)).sum ≤ szs.sum →
    ∀ e ∈ x64ProgramLabels a p szs, (labelKey e.1, e.2) ∈ codeLabels p (instrSizeList p szs) a
  | [], _, _, _, _, _, h => by simp [x64ProgramLabels] at h
  | d :: ds, [], a, hp, hs, e, h => by
    have ih := labels_sub ds []
    simp only [instrSizeList, List.zipWith_cons_cons, List.sum_cons, List.sum_nil] at hs ⊢
    cases d with
    | label l =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih a hp (by simp only [List.sum_nil]; omega) e h)
    | instr _ => simp [directiveBytes] at hs
    | align _ _ => simp [directiveBytes] at hs
    | nop _ => simp [directiveBytes] at hs
    | _ => exact ih _ hp (by simp only [List.sum_nil]; omega) e h
  | d :: ds, s :: ss, a, hp, hs, e, h => by
    have h0 := hp s List.mem_cons_self
    have hm : max 1 s = s := by omega
    have ih := labels_sub ds
    have keep := fun b ↦ ih (s :: ss) b hp
    have next := fun b ↦ ih ss b fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
    cases d with
    | label l =>
      simp only [instrSizeList, sizedByLayout, Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons, List.sum_cons, directiveBytes] at hs keep ⊢
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keep a (by omega) e h)
    | instr _ | align _ _ | nop _ =>
      simp only [instrSizeList, sizedByLayout, ↓reduceIte, List.zipWith_cons_cons, List.sum_cons, directiveBytes, hm] at hs
      simp only [instrSizeList, sizedByLayout, ↓reduceIte, codeLabels, directiveBytes, hm]
      exact next _ (by omega) e h
    | _ =>
      simp only [instrSizeList, sizedByLayout, Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons, List.sum_cons, directiveBytes] at hs keep
      simp only [instrSizeList, sizedByLayout, Bool.false_eq_true, ↓reduceIte, codeLabels, directiveBytes]
      exact keep _ (by omega) e h

private theorem foldl_sum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum
  | [], _ => rfl
  | x :: l, a => by rw [List.foldl_cons, foldl_sum l, List.sum_cons, Nat.add_assoc]

variable {S A : KTree} {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {i j n : Nat}

private theorem table_eq : (layOf fs ts).labelTable (specOf fs ts) =
    (fs.flatMap fun f ↦ x64ProgramLabels f.2.1 f.1.2 f.2.2) ++ ts.map fun t ↦ (t.1.1, t.2) := by
  have h1 : ∀ l : List FnAt, ((l.map (·.1)).zip (l.map (·.2.1))).zip (l.map (·.2.2)) = l.map fun f ↦ ((f.1, f.2.1), f.2.2) :=
    fun l ↦ by induction l <;> simp_all
  have h2 : ∀ l : List TabAt, (l.map (·.1)).zip (l.map (·.2)) = l.map fun t ↦ (t.1, t.2) := fun l ↦ by
    induction l <;> simp_all
  unfold X64ElfLayout.labelTable specOf layOf
  dsimp only
  rw [h1, h2, List.flatMap_map, List.map_map, List.map_nil, List.append_nil]
  rfl

/-- **`layoutAddr` of a certified layout is a look-up in its tree of labels.** -/
theorem layoutAddr_of_parts (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true) (l : Label) :
    layoutAddr (specOf fs ts) (layOf fs ts) X l = look A A.count (labelKey l) := by
  simp only [lastOk, Bool.and_eq_true, Nat.beq_eq] at hl
  have hj := h.label
  rw [Nat.zero_add] at hj
  exact layoutAddr_look (A := A) (L := [])
    (by rw [raw_eq, List.append_nil]; exact Bool.and_eq_true_iff.mpr ⟨h.labels, by rw [hl.1.1.2, hj]; exact Nat.beq_refl _⟩) (Nat.beq_refl _) l

/-- **The checker's table has the layout's addresses.** -/
theorem labelTable_ok (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true)
    (hs : (fs.all fun f ↦ f.2.2.all (Nat.blt 0)) = true) :
    ((layOf fs ts).labelTable (specOf fs ts)).all (fun e ↦ layoutAddr (specOf fs ts) (layOf fs ts) X e.1 == some e.2) = true := by
  have hj := h.label
  rw [Nat.zero_add] at hj
  have hc : A.count = j := by
    simp only [lastOk, Bool.and_eq_true, Nat.beq_eq] at hl
    exact hl.1.1.2
  have key : ∀ (l : Label) (v : Nat), (labelKey l, v) ∈ codeTab (fs.map fnSec ++ (ts.map tabSec ++ X)) →
      layoutAddr (specOf fs ts) (layOf fs ts) X l = some v := fun l v hm ↦ by
    have hv : v < 2 ^ 64 := by
      obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨-, h1, h2⟩ := ownOk_iff (h.own s hs)
      have := label_le _ _ _ _ hm
      dsimp only at this
      omega
    rw [layoutAddr_of_parts h hl, hc]
    obtain ⟨m, hm', e⟩ := List.mem_iff_getElem.mp hm
    have := passOk_get h.labels m hm'
    rw [e] at this
    unfold look
    dsimp only at this
    rw [this]
    dsimp only
    rw [show Nat.blt (0 + m) j = true from Nat.blt_eq.mpr (by omega), Nat.blt_eq.mpr hv]
    rfl
  refine List.all_eq_true.mpr fun e he ↦ beq_iff_eq.mpr (key e.1 e.2 ?_)
  rw [table_eq] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp he
    have hm : fnSec f ∈ fs.map fnSec ++ (ts.map tabSec ++ X) := List.mem_append_left _ (List.mem_map_of_mem hf)
    refine List.mem_flatMap.mpr ⟨_, hm, labels_sub _ _ _ (fun s hx ↦ Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hs f hf) s hx)) ?_ e he⟩
    have := (ownOk_iff (h.own _ hm)).2.1
    simp only [fnSec, x64CodeFlatSec, foldl_sum, Nat.zero_add] at this
    exact Nat.le_of_eq this
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact List.mem_flatMap.mpr ⟨tabSec t, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ht)), List.mem_cons_self⟩

end

#guard_axioms layoutAddr_of_parts
#guard_axioms labelTable_ok

end ProverAsm.Runtime.X64
