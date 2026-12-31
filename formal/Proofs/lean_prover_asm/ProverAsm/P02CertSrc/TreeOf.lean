module

public import ProverAsm.P02CertSrc.NamesFast
import all ProverAsm.Runtime.X64.StructFast
import ProverAsm.Heavy

/-!
# A tree for each list, and `structFast` for each list of apart sections

The certificate gets its trees from a program. Where the sections are not known, as for a library at the addresses of a process, the
trees must exist by proof.

- `isTab_exists`: each list with distinct keys has a tree that stands for it.
- `structFast_exists`: sections that are right by themselves, not empty, apart, and with distinct labels, pass `structFast` with some trees.
- `allT_imp`: a test of all entries from two others.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

public section

private abbrev Ent := Nat × Nat × Nat

/-- The tree with the entries of `L` on its right side. -/
private def spine : List Ent → KTree
  | [] => .tip
  | e :: L => .node e.1 e.2.1 e.2.2 .tip (spine L)

private theorem spine_get : ∀ {L : List Ent}, L.Pairwise (·.1 < ·.1) → ∀ e ∈ L, (spine L).get e.1 = some e.2
  | [], _, _, h => by cases h
  | x :: L, hp, e, he => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    unfold spine KTree.get
    rcases List.mem_cons.mp he with rfl | he
    · rw [show Nat.beq e.1 e.1 = true from Nat.beq_refl _]
      rfl
    · have := h1 e he
      rw [show Nat.beq e.1 x.1 = false from Bool.eq_false_iff.mpr fun h ↦ by
          have := Nat.eq_of_beq_eq_true h
          omega,
        show Nat.blt e.1 x.1 = false from Bool.eq_false_iff.mpr fun h ↦ by
          have := Nat.blt_eq.mp h
          omega]
      exact spine_get h2 e he

private theorem spine_count : ∀ L : List Ent, (spine L).count = L.length
  | [] => rfl
  | _ :: L => by simp only [spine, KTree.count, spine_count L, List.length_cons]; omega

private theorem spine_chain {D : Nat} : ∀ {L : List Ent} {k e : Nat}, L.Pairwise (fun x y ↦ x.1 < y.1 ∧ x.2.2 ≤ y.1 / D) →
    (∀ x ∈ L, k ≤ x.1 ∧ e ≤ x.1 / D ∧ x.1 / D ≤ x.2.2) → ((spine L).chain D k e).isSome = true
  | [], _, _, _, _ => rfl
  | x :: L, k, e, hp, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    obtain ⟨a1, a2, a3⟩ := h x List.mem_cons_self
    unfold spine KTree.chain
    simp only [KTree.chain, Nat.ble_eq.mpr a1, Nat.ble_eq.mpr a2, Nat.ble_eq.mpr a3, Bool.and_self, Bool.cond_true]
    exact spine_chain h2 fun y hy ↦ ⟨(h1 y hy).1, (h1 y hy).2, (h y (List.mem_cons_of_mem _ hy)).2.2⟩

private theorem passOk_of_get {T : KTree} : ∀ {es : List (Nat × Nat)} {i : Nat},
    (∀ j (hj : j < es.length), T.get es[j].1 = some (i + j, es[j].2)) → passOk T i es = true
  | [], _, _ => rfl
  | e :: es, i, h => by
    refine Bool.and_eq_true_iff.mpr ⟨?_, passOk_of_get fun j hj ↦ ?_⟩
    · have := h 0 (Nat.succ_pos _)
      rw [List.getElem_cons_zero] at this
      rw [this]
      exact Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _, Nat.beq_refl _⟩
    · have := h (j + 1) (Nat.succ_lt_succ hj)
      rw [List.getElem_cons_succ] at this
      rw [this]
      exact congrArg (fun n ↦ some (n, _)) (by omega)

/-- The entries of a list in the order of their keys. -/
private theorem sorted_exists {es : List (Nat × Nat)} (hn : (es.map (·.1)).Nodup) :
    ∃ L : List Ent, L.Pairwise (·.1 < ·.1) ∧ L.Perm (es.mapIdx fun i e ↦ (e.1, i, e.2)) := by
  let I : List Ent := es.mapIdx fun i e ↦ (e.1, i, e.2)
  let le : Ent → Ent → Bool := fun x y ↦ decide (x.1 ≤ y.1)
  have hp : (I.mergeSort le).Perm I := List.mergeSort_perm _ _
  have hs : (I.mergeSort le).Pairwise fun x y ↦ le x y = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 ↦ by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) I
  have hk : (I.map (·.1)).Nodup := by
    have e : I.map (·.1) = es.map (·.1) := List.ext_getElem (by simp [I]) fun i h1 h2 ↦ by simp [I]
    rw [e]
    exact hn
  have hd : (I.mergeSort le).Pairwise fun x y ↦ x.1 ≠ y.1 := List.pairwise_map.mp
    (show ((I.mergeSort le).map (·.1)).Nodup from (hp.map (·.1)).symm.nodup hk)
  refine ⟨I.mergeSort le, (hs.and hd).imp fun {x y} h ↦ ?_, hp⟩
  have := of_decide_eq_true h.1
  have := h.2
  omega

private theorem isTab_spine {es : List (Nat × Nat)} {L : List Ent} (h1 : L.Pairwise (·.1 < ·.1))
    (h2 : L.Perm (es.mapIdx fun i e ↦ (e.1, i, e.2))) : isTab (spine L) es = true := by
  refine Bool.and_eq_true_iff.mpr ⟨passOk_of_get fun j hj ↦ ?_, ?_⟩
  · have hm : (es[j].1, j, es[j].2) ∈ L := h2.mem_iff.mpr (List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩)
    rw [Nat.zero_add]
    exact spine_get h1 _ hm
  · rw [spine_count, h2.length_eq, List.length_mapIdx]
    exact Nat.beq_refl _

/-- **Each list with distinct keys has a tree.** -/
theorem isTab_exists {es : List (Nat × Nat)} (hn : (es.map (·.1)).Nodup) : ∃ T, isTab T es = true := by
  obtain ⟨L, h1, h2⟩ := sorted_exists hn
  exact ⟨spine L, isTab_spine h1 h2⟩

/-- **Apart sections with distinct labels pass `structFast`.** -/
theorem structFast_exists {ss : List (FlatSec Instr ConstExpr)} (ho : ∀ s ∈ ss, ownOk s = true) (hd : dirCount ss ≤ shift)
    (hl : (ss.flatMap fun s ↦ progLabels s.prog).Nodup) (hpos : ∀ s ∈ ss, 0 < s.byteLen)
    (hap : ss.Pairwise fun s t ↦ s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr) :
    ∃ S A, structFast S A ss = true := by
  have hlen := Nat.le_trans (length_le_dirCount ss) hd
  have hdiv : ∀ j < ss.length, ∀ a, (a * shift + j) / shift = a := fun j hj a ↦ by
    unfold shift at hlen ⊢
    omega
  -- the sections' keys
  have hk : ((secKeys 0 ss).map (·.1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ e
    rw [List.length_map, length_secKeys] at hi hj
    simp only [List.getElem_map, getElem_secKeys ss 0 _ hi, getElem_secKeys ss 0 _ hj, Nat.zero_add] at e
    refine Fin.ext ?_
    unfold shift at e hlen
    show i = j
    omega
  obtain ⟨L, h1, h2⟩ := sorted_exists hk
  have at_ : ∀ x ∈ L, ∃ j, ∃ hj : j < ss.length, x = (ss[j].vaddr * shift + j, j, ss[j].vaddr + ss[j].byteLen) := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (h2.mem_iff.mp hx)
    rw [List.length_mapIdx, length_secKeys] at hj
    refine ⟨j, hj, ?_⟩
    simp only [List.getElem_mapIdx, getElem_secKeys ss 0 j hj, Nat.zero_add]
  have hc : ((spine L).chain shift 0 0).isSome = true := by
    refine spine_chain (h1.imp_of_mem fun {x y} hx hy hlt ↦ ⟨hlt, ?_⟩) fun x hx ↦ ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := at_ x hx
      obtain ⟨j, hj, rfl⟩ := at_ y hy
      dsimp only at hlt ⊢
      rw [hdiv j hj]
      have p1 := hpos _ (List.getElem_mem hi)
      have p2 := hpos _ (List.getElem_mem hj)
      have hle : ss[i].vaddr ≤ ss[j].vaddr := by
        unfold shift at hlt hlen
        omega
      rcases Nat.lt_trichotomy i j with h | h | h
      · have := List.pairwise_iff_getElem.mp hap i j hi hj h
        omega
      · subst h
        exact absurd hlt (Nat.lt_irrefl _)
      · have := List.pairwise_iff_getElem.mp hap j i hj hi h
        omega
    · obtain ⟨i, hi, rfl⟩ := at_ x hx
      dsimp only
      rw [hdiv i hi]
      exact Nat.le_add_right _ _
  -- the labels
  obtain ⟨A, hA⟩ := isTab_exists (es := codeTab ss) (by
    rw [codeTab_fst ss ho]
    exact List.Pairwise.map _ (fun _ _ h e ↦ h (labelKey_inj e)) hl)
  refine ⟨spine L, A, ?_⟩
  unfold structFast
  rw [List.all_eq_true.mpr ho, Nat.ble_eq.mpr hd, isTab_spine h1 h2, hc, hA]
  rfl

/-- **A test of all entries from two others.** -/
theorem allT_imp {p q r : Nat → Nat → Bool} {n : Nat} (h : ∀ k a, p k a = true → q k a = true → r k a = true) :
    ∀ {T : KTree}, allT p n T = true → allT q n T = true → allT r n T = true
  | .tip, _, _ => rfl
  | .node k i a l t, h1, h2 => by
    unfold allT at h1 h2 ⊢
    simp only [Bool.and_eq_true] at h1 h2 ⊢
    refine ⟨⟨?_, allT_imp h h1.1.2 h2.1.2⟩, allT_imp h h1.2 h2.2⟩
    have a1 := h1.1.1
    have a2 := h2.1.1
    cases hb : Nat.blt i n with
    | false => rfl
    | true =>
      rw [hb] at a1 a2
      exact h k a a1 a2

/-- A test of all entries from a test of the list. -/
theorem allT_of_tab {T : KTree} {es : List (Nat × Nat)} (hT : isTab T es = true) {p : Nat → Nat → Bool} {n : Nat}
    (h : ∀ e ∈ es, p e.1 e.2 = true) : allT p n T = true := by
  have key : ∀ {T' : KTree}, (∀ x ∈ T'.entries, p x.1 x.2.2 = true) → allT p n T' = true := fun {T'} ↦ by
    induction T' with
    | tip => exact fun _ ↦ rfl
    | node k i a l r hl hr =>
      intro h
      unfold KTree.entries at h
      refine allT_node ?_ (hl fun x hx ↦ h x (List.mem_append_left _ hx))
        (hr fun x hx ↦ h x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
      rw [h (k, i, a) (List.mem_append_right _ List.mem_cons_self)]
      cases Nat.blt i n <;> rfl
  exact key fun x hx ↦ h _ (isTab_entry hT hx)

end

#guard_axioms isTab_exists
#guard_axioms structFast_exists

end ProverAsm.Runtime.X64
