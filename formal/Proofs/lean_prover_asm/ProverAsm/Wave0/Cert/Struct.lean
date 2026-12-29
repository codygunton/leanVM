import ProverAsm.Wave0.Cert.Fn

/-!
# The structural check without its two quadratic tests

`structural_of`: `structuralOk` from the lengths, each code function's size sum (`FnOk.sum`), the sorted addresses
(`chainK`, on numbers alone) and the distinct keys of the label table, which one pass over a search tree gives
(`keys_nodup`). No section is sorted or flattened, and no two labels are compared.
-/

namespace Wave0.Cert

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

abbrev Sec := FlatSec Instr ConstExpr

/-! ## Sorting by address, on numbers -/

def keyOf (s : Sec) : Nat × Nat := (s.vaddr, s.byteLen)

def insertK (k : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [k]
  | x :: xs => bif Nat.ble k.1 x.1 then k :: x :: xs else x :: insertK k xs

def sortK : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | k :: ks => insertK k (sortK ks)

theorem sortK_append (a b : List (Nat × Nat)) : sortK (a ++ b) = a.foldr insertK (sortK b) := by
  induction a with
  | nil => rfl
  | cons k a ih => rw [List.cons_append, sortK, ih, List.foldr_cons]

theorem insert_key (s : Sec) : ∀ xs : List Sec, (insertByVaddr s xs).map keyOf = insertK (keyOf s) (xs.map keyOf)
  | [] => rfl
  | x :: xs => by
    unfold insertByVaddr
    rw [List.map_cons, insertK]
    by_cases h : s.vaddr ≤ x.vaddr
    · rw [ite_eq_left h, show Nat.ble (keyOf s).1 (keyOf x).1 = true from Nat.ble_eq.mpr h]
      rfl
    · rw [ite_eq_right h, show Nat.ble (keyOf s).1 (keyOf x).1 = false from
        Bool.eq_false_iff.mpr fun e => h (Nat.ble_eq.mp e), List.map_cons, insert_key s xs]
      rfl

theorem sort_key : ∀ xs : List Sec, (sortByVaddr xs).map keyOf = sortK (xs.map keyOf)
  | [] => rfl
  | x :: xs => by rw [sortByVaddr, insert_key, sort_key xs]; rfl

theorem insert_perm (s : Sec) : ∀ xs : List Sec, (insertByVaddr s xs).Perm (s :: xs)
  | [] => .refl _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact .refl _
    · exact ((insert_perm s xs).cons x).trans (.swap s x xs)

theorem sort_perm : ∀ xs : List Sec, (sortByVaddr xs).Perm xs
  | [] => .refl _
  | x :: xs => (insert_perm x _).trans ((sort_perm xs).cons x)

/-- Each section ends at or before the next one's start, the last below `2 ^ 64`. -/
def chainK : List (Nat × Nat) → Bool
  | [] => true
  | [a] => Nat.blt (a.1 + a.2) (2 ^ 64)
  | a :: b :: r => Nat.ble (a.1 + a.2) b.1 && chainK (b :: r)

theorem linear_of_chain : ∀ secs : List Sec, (∀ s ∈ secs, linearSecsOk.linearSecOk s = true) →
    chainK (secs.map keyOf) = true → linearSecsOk secs = true
  | [], _, _ => rfl
  | [s], h, hk => by
    simp only [List.map_cons, List.map_nil, chainK, Nat.blt_eq] at hk
    simp only [linearSecsOk, h s List.mem_cons_self, Bool.true_and, decide_eq_true_eq]
    exact hk
  | s :: t :: ss, h, hk => by
    simp only [List.map_cons, chainK, Bool.and_eq_true, Nat.ble_eq] at hk
    have ih := linear_of_chain (t :: ss) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (by simpa only [List.map_cons] using hk.2)
    simp only [linearSecsOk, h s List.mem_cons_self, ih, Bool.true_and, Bool.and_true, decide_eq_true_eq]
    exact hk.1

/-! ## The number of directives -/

def dirsOf (secs : List Sec) : Nat := (secs.map fun s => s.dirSizes.length + 1).sum

theorem flatten_le : ∀ secs : List Sec, (flattenDirSizes secs).length ≤ dirsOf secs
  | [] => Nat.zero_le _
  | [s] => by simp [flattenDirSizes, dirsOf]
  | s :: t :: ss => by
    have ih := flatten_le (t :: ss)
    simp only [flattenDirSizes, dirsOf, List.length_append, List.length_cons, List.length_nil, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-! ## The labels -/

theorem labels_fst : ∀ (ds : Program) (szs : List Nat) (va : Nat),
    (x64ProgramLabels va ds szs).map (·.1) = progLabels ds
  | [], _, _ => by simp [x64ProgramLabels, progLabels]
  | d :: ds, szs, va => by
    have ih := labels_fst ds
    unfold progLabels at ih ⊢
    cases d <;> cases szs <;> simp [x64ProgramLabels, List.filterMap_cons, labelOf, ih]

theorem flatten_labels (z : ConstExpr) : ∀ secs : List Sec,
    progLabels (flattenProg z secs) = secs.flatMap fun s => progLabels s.prog
  | [] => rfl
  | [s] => by simp [flattenProg]
  | s :: t :: ss => by
    have ih := flatten_labels z (t :: ss)
    unfold progLabels at ih ⊢
    rw [flattenProg, List.filterMap_append, List.filterMap_append, ih]
    simp [labelOf]

theorem items_labels (l : Label) (items : List RelroItem) :
    progLabels (items.map (RelroItem.directive l)) = [] := by
  unfold progLabels
  rw [List.filterMap_eq_nil_iff]
  intro d hd
  obtain ⟨it, -, rfl⟩ := List.mem_map.mp hd
  cases it <;> rfl

/-- Sections of one label each. -/
theorem one_label {α : Type} {f : α → Sec} {g : α → Label} (h : ∀ x, progLabels (f x).prog = [g x]) : ∀ xs : List α,
    (xs.map f).flatMap (fun s => progLabels s.prog) = xs.map g
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.flatMap_cons, h, one_label h xs]; rfl

theorem raw_labels {spec : X64ElfSpec} {lay : X64ElfLayout} :
    (lay.rawSections spec).flatMap (fun s => progLabels s.prog) = (lay.labelTable spec).map (·.1) := by
  have hro : (lay.rodataSections spec).flatMap (fun s => progLabels s.prog) =
      (spec.rodataSecs.zip lay.rodataAddrs).map fun t => t.1.1 := by
    unfold X64ElfLayout.rodataSections
    split
    · generalize spec.rodataSecs.zip lay.rodataAddrs = ts
      unfold x64RodataFoldSecs
      apply List.ext_getElem?
      intro i
      have h1 : ∀ (f : Nat → (Label × List UInt8) × Nat → Sec), (∀ j t, progLabels (f j t).prog = [t.1.1]) →
          ∀ us : List ((Label × List UInt8) × Nat), (us.mapIdx f).flatMap (fun s => progLabels s.prog) =
            us.map fun t => t.1.1 := by
        intro f hf us
        induction us generalizing f with
        | nil => rfl
        | cons u us ih =>
          rw [List.mapIdx_cons, List.flatMap_cons, hf, ih _ fun j t => hf (j + 1) t]
          rfl
      rw [h1 _ (fun _ _ => rfl)]
    · exact one_label (fun _ => rfl) _
  have hrel : ∀ (ts : List ((Label × List RelroItem) × Nat)),
      (ts.map fun t => x64RelroFlatSec t.1.1 t.1.2 t.2).flatMap (fun s => progLabels s.prog) = ts.map fun t => t.1.1 := by
    refine one_label fun t => ?_
    have := items_labels t.1.1 t.1.2
    unfold progLabels at this ⊢
    simp only [x64RelroFlatSec, List.filterMap_cons, labelOf, this]
  unfold X64ElfLayout.rawSections X64ElfLayout.labelTable
  simp only [List.flatMap_append, List.map_append, hro, hrel, List.append_assoc, List.map_map]
  congr 1
  · rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext x
    exact (labels_fst _ _ _).symm
  · congr 1
    · congr 1
      · exact one_label (fun _ => rfl) _
      · congr 1
        congr 1
        exact one_label (fun _ => rfl) _

theorem allDistinct_of : ∀ {l : List Nat}, l.Nodup → allDistinct l = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', allDistinct_of h.2, and_true]
    simpa using h.1

/-! ## Each section's size -/

theorem foldl_sum (l : List Nat) : l.foldl (· + ·) 0 = l.sum := List.sum_eq_foldl_nat.symm

theorem relro_linear (l : Label) (items : List RelroItem) (a : Nat) :
    linearSecsOk.linearSecOk (x64RelroFlatSec l items a) = true := by
  have key : ∀ is : List RelroItem, ((is.map (RelroItem.directive l)).zipWith directiveBytes (is.map fun _ => 1)).sum =
      (is.map RelroItem.size).sum := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
      cases i <;> simp [RelroItem.directive, directiveBytes, RelroItem.size, ByteArray.size]
  simp only [linearSecsOk.linearSecOk, x64RelroFlatSec, List.length_cons, List.length_map, List.zipWith_cons_cons,
    List.sum_cons, directiveBytes, key, Nat.zero_add, decide_true, Bool.and_self]

theorem raw_linear {spec : X64ElfSpec} {lay : X64ElfLayout}
    (hcode : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, codeSum x.1.1.2 x.2 = x.2.sum) :
    ∀ s ∈ lay.rawSections spec, linearSecsOk.linearSecOk s = true := by
  have hro : ∀ (l : Label) (bs : List UInt8) (a : Nat), linearSecsOk.linearSecOk (x64RodataFlatSec l bs a) = true := by
    intro l bs a
    simp [linearSecsOk.linearSecOk, x64RodataFlatSec, directiveBytes, ByteArray.size]
  intro s hs
  simp only [X64ElfLayout.rawSections, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨x, hm, rfl⟩ | hs | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
  · have := hcode x hm
    unfold codeSum at this
    simp only [linearSecsOk.linearSecOk, x64CodeFlatSec, instrSizeList_length, this, foldl_sum, decide_true, Bool.and_self]
  · unfold X64ElfLayout.rodataSections at hs
    split at hs
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hs
      exact hro _ _ _
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact hro _ _ _
  · simp [linearSecsOk.linearSecOk, x64GotFlatSec, directiveBytes]
  · exact relro_linear _ _ _
  · exact relro_linear _ _ _
  · simp [linearSecsOk.linearSecOk, x64DtpoffFlatSec, directiveBytes]

/-- **`structuralOk` from linear facts.** -/
theorem structural_of {spec : X64ElfSpec} {lay : X64ElfLayout} (h1 : lay.codeAddrs.length = spec.codeFns.length)
    (h2 : lay.instrSizes.length = spec.codeFns.length) (h3 : lay.rodataAddrs.length = spec.rodataSecs.length)
    (h4 : lay.relroAddrs.length = spec.relroSecs.length) (h5 : lay.dataAddrs.length = spec.dataSecs.length)
    (hb : dirsOf (lay.rawSections spec) ≤ 1048576)
    (hcode : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, codeSum x.1.1.2 x.2 = x.2.sum)
    (hk : chainK (sortK ((lay.rawSections spec).map keyOf)) = true)
    (hn : ((lay.labelTable spec).map fun p => labelKey p.1).Nodup) : lay.structuralOk spec = true := by
  have hp := sort_perm (lay.rawSections spec)
  refine structuralOk_of_linear spec lay h1 h2 h3 h4 h5 ?_ ?_ ?_
  · refine Nat.le_trans (flatten_le _) (Nat.le_trans (Nat.le_of_eq ?_) hb)
    exact (hp.map _).sum_nat
  · refine linear_of_chain _ (fun s hs => raw_linear hcode s ((mem_sortByVaddr _ _).mp hs)) ?_
    unfold X64ElfLayout.sortedSections
    rw [sort_key]
    exact hk
  · apply allDistinct_of
    unfold X64ElfLayout.flatProg
    rw [flatten_labels]
    have hq := (hp.flatMap_right fun s => progLabels s.prog).map labelKey
    rw [raw_labels, List.map_map] at hq
    exact hq.symm.nodup hn

end Wave0.Cert
