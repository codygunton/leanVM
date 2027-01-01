module

public import ProverAsm.Runtime.X64.KeyTree
public import ProverAsm.Runtime.X64.LoadedLayout
import all Elf.X64.HostExt
import ProverAsm.Heavy

/-!
# `structuralOkExt` without its two quadratic tests

`structuralOkExt` sorts the sections by insertion and compares each label with all others. `structuralOkExt_of_fast` has
two witness trees in their place: `S`, the sections by address, and `A`, all labels with their addresses. `A` is then the
look-up of `layoutAddr` too (`layoutAddr_fast`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

@[expose] public section

/-- The shift that puts a section's index behind its address in one key. -/
def shift : Nat := 1048576

/-- The sections as keys: address and index, with the end. -/
def secKeys : Nat → List (FlatSec Instr ConstExpr) → List (Nat × Nat)
  | _, [] => []
  | i, s :: ss => (s.vaddr * shift + i, s.vaddr + s.byteLen) :: secKeys (i + 1) ss

/-- The section's own numbers agree, and it ends below `2 ^ 64`. -/
def ownOk (s : FlatSec Instr ConstExpr) : Bool :=
  Nat.beq s.prog.length s.dirSizes.length && Nat.beq (s.prog.zipWith directiveBytes s.dirSizes).sum s.byteLen &&
    Nat.blt (s.vaddr + s.byteLen) (2 ^ 64)

/-- The directives of the sections, and one filler after each. -/
def dirCount : List (FlatSec Instr ConstExpr) → Nat
  | [] => 0
  | s :: ss => s.dirSizes.length + 1 + dirCount ss

/-- **The two tests, on the sections `secs`, with the trees `S` and `A`.** -/
def structFast (S A : KTree) (secs : List (FlatSec Instr ConstExpr)) : Bool :=
  secs.all ownOk && Nat.ble (dirCount secs) shift && isTab S (secKeys 0 secs) && (S.chain shift 0 0).isSome &&
    isTab A (codeTab secs)

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X secs : List (FlatSec Instr ConstExpr)} {S A : KTree}

private abbrev Sec := FlatSec Instr ConstExpr

private theorem ownOk_iff {s : Sec} (h : ownOk s = true) : s.prog.length = s.dirSizes.length ∧
    (s.prog.zipWith directiveBytes s.dirSizes).sum = s.byteLen ∧ s.vaddr + s.byteLen < 2 ^ 64 := by
  simp only [ownOk, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The order -/

private theorem length_secKeys : ∀ (ss : List Sec) (i : Nat), (secKeys i ss).length = ss.length
  | [], _ => rfl
  | _ :: ss, i => congrArg (· + 1) (length_secKeys ss (i + 1))

private theorem getElem_secKeys : ∀ (ss : List Sec) (i j : Nat) (hj : j < ss.length),
    (secKeys i ss)[j]'(by rw [length_secKeys]; exact hj) = (ss[j].vaddr * shift + (i + j), ss[j].vaddr + ss[j].byteLen)
  | _ :: _, _, 0, _ => rfl
  | _ :: ss, i, j + 1, hj => by
    simp only [secKeys, List.getElem_cons_succ]
    rw [getElem_secKeys ss (i + 1) j (Nat.lt_of_succ_lt_succ hj)]
    exact congrArg (fun n ↦ (_ * shift + n, _)) (by omega)

private theorem length_le_dirCount : ∀ ss : List Sec, ss.length ≤ dirCount ss
  | [] => Nat.le_refl _
  | s :: ss => by
    have := length_le_dirCount ss
    simp only [List.length_cons, dirCount]
    omega

/-- The two sections are apart in the order that the sort gives them. -/
private def Ord (s x : Sec) : Prop :=
  if x.vaddr < s.vaddr then x.vaddr + x.byteLen ≤ s.vaddr else s.vaddr + s.byteLen ≤ x.vaddr

private theorem ord_of_tree (hn : secs.length ≤ shift) (hS : isTab S (secKeys 0 secs) = true)
    (hc : (S.chain shift 0 0).isSome = true) : secs.Pairwise Ord := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have mem : ∀ k (hk : k < secs.length),
      (secs[k].vaddr * shift + k, k, secs[k].vaddr + secs[k].byteLen) ∈ S.entries := fun k hk ↦ by
    have := isTab_mem hS (j := k) (by rw [length_secKeys]; exact hk)
    rwa [getElem_secKeys secs 0 k hk, Nat.zero_add] at this
  have hs : ∀ k (hk : k < secs.length), (secs[k].vaddr * shift + k) / shift = secs[k].vaddr := fun k hk ↦ by
    unfold shift at hn ⊢
    omega
  have key : ∀ a b (ha : a < secs.length) (hb : b < secs.length),
      secs[a].vaddr * shift + a < secs[b].vaddr * shift + b → secs[a].vaddr + secs[a].byteLen ≤ secs[b].vaddr :=
    fun a b ha hb h ↦ by
      have := KTree.chain_apart hc (mem a ha) (mem b hb) h
      rwa [hs b hb] at this
  unfold Ord
  split
  · next h => exact key j i hj hi (by unfold shift at hn ⊢; omega)
  · next h => exact key i j hi hj (by unfold shift at hn ⊢; omega)

private abbrev Le (a b : Sec) : Prop := a.vaddr + a.byteLen ≤ b.vaddr

private theorem insert_pairwise (s : Sec) : ∀ xs : List Sec, xs.Pairwise Le → (∀ x ∈ xs, Ord s x) →
    (insertByVaddr s xs).Pairwise Le
  | [], _, _ => List.pairwise_singleton _ _
  | x :: xs, hp, ho => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    have hx := ho x List.mem_cons_self
    unfold Ord at hx
    unfold insertByVaddr
    split
    · next hle =>
      rw [ite_eq_right (by omega)] at hx
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hp⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · have := h1 y hy
        unfold Le at this ⊢
        omega
    · next hle =>
      rw [ite_eq_left (by omega)] at hx
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, insert_pairwise s xs h2 fun y hy ↦ ho y (List.mem_cons_of_mem _ hy)⟩
      rcases (mem_insertByVaddr s xs y).mp hy with rfl | hy
      · exact hx
      · exact h1 y hy

private theorem sort_pairwise : ∀ ss : List Sec, ss.Pairwise Ord → (sortByVaddr ss).Pairwise Le
  | [], _ => List.Pairwise.nil
  | s :: ss, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    exact insert_pairwise s _ (sort_pairwise ss h2) fun x hx ↦ h1 x ((mem_sortByVaddr ss x).mp hx)

private theorem linear_of_pairwise : ∀ ss : List Sec, (∀ s ∈ ss, ownOk s = true) → ss.Pairwise Le → linearSecsOk ss = true
  | [], _, _ => rfl
  | [s], h, _ => by
    obtain ⟨h1, h2, h3⟩ := ownOk_iff (h s List.mem_cons_self)
    simp only [linearSecsOk, linearSecsOk.linearSecOk, h1, h2, h3, decide_true, Bool.and_self]
  | s :: t :: ss, h, hp => by
    obtain ⟨h1, h2, h3⟩ := ownOk_iff (h s List.mem_cons_self)
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp hp
    have hle := p1 t List.mem_cons_self
    unfold Le at hle
    simp only [linearSecsOk, linearSecsOk.linearSecOk, h1, h2, hle, decide_true, Bool.and_self, Bool.true_and]
    exact linear_of_pairwise (t :: ss) (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) p2

/-! ## The directives and the labels -/

private theorem insert_perm (s : Sec) : ∀ xs : List Sec, (insertByVaddr s xs).Perm (s :: xs)
  | [] => .refl _
  | x :: xs => by
    unfold insertByVaddr
    split
    · exact .refl _
    · exact ((insert_perm s xs).cons x).trans (.swap s x xs)

private theorem sort_perm : ∀ xs : List Sec, (sortByVaddr xs).Perm xs
  | [] => .refl _
  | x :: xs => (insert_perm x _).trans ((sort_perm xs).cons x)

private theorem dirCount_eq : ∀ ss : List Sec, dirCount ss = (ss.map fun s ↦ s.dirSizes.length + 1).sum
  | [] => rfl
  | s :: ss => by rw [dirCount, dirCount_eq ss, List.map_cons, List.sum_cons]

private theorem flatten_le : ∀ ss : List Sec, (flattenDirSizes ss).length ≤ (ss.map fun s ↦ s.dirSizes.length + 1).sum
  | [] => Nat.zero_le _
  | [s] => by simp [flattenDirSizes]
  | s :: t :: ss => by
    have ih := flatten_le (t :: ss)
    simp only [flattenDirSizes, List.length_append, List.length_cons, List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem flatten_labels (z : ConstExpr) : ∀ ss : List Sec,
    progLabels (flattenProg z ss) = ss.flatMap fun s ↦ progLabels s.prog
  | [] => rfl
  | [s] => by simp [flattenProg]
  | s :: t :: ss => by
    have ih := flatten_labels z (t :: ss)
    unfold progLabels at ih ⊢
    rw [flattenProg, List.filterMap_append, List.filterMap_append, ih]
    simp [labelOf]

private theorem codeLabels_fst : ∀ (ds : Program) (ns : List Nat) (a : Nat), ds.length = ns.length →
    (codeLabels ds ns a).map (·.1) = (progLabels ds).map labelKey
  | [], _, _, _ => by simp [codeLabels, progLabels]
  | _ :: _, [], _, h => by simp at h
  | d :: ds, n :: ns, a, h => by
    have ih := codeLabels_fst ds ns
    unfold progLabels at ih ⊢
    have hl : ds.length = ns.length := by simpa using h
    cases d <;> simp [codeLabels, List.filterMap_cons, labelOf, ih _ hl]

private theorem codeTab_fst : ∀ ss : List Sec, (∀ s ∈ ss, ownOk s = true) →
    (codeTab ss).map (·.1) = (ss.flatMap fun s ↦ progLabels s.prog).map labelKey
  | [], _ => rfl
  | s :: ss, h => by
    have ih := codeTab_fst ss fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    unfold codeTab at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, ih,
      codeLabels_fst _ _ _ (ownOk_iff (h s List.mem_cons_self)).1]

private theorem allDistinct_of : ∀ {l : List Nat}, l.Nodup → allDistinct l = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', allDistinct_of h.2, and_true]
    simpa using h.1

/-- **`structuralOkExt` from the two trees.** -/
theorem structuralOkExt_of_fast (h1 : lay.codeAddrs.length = spec.codeFns.length)
    (h2 : lay.instrSizes.length = spec.codeFns.length) (h3 : lay.rodataAddrs.length = spec.rodataSecs.length)
    (h : structFast S A (lay.rawSectionsExt spec X) = true) : lay.structuralOkExt spec X = true := by
  simp only [structFast, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨ho, hd⟩, hS⟩, hc⟩, hA⟩ := h
  have ho := List.all_eq_true.mp ho
  have hperm := sort_perm (lay.rawSectionsExt spec X)
  have hb : (flattenDirSizes (lay.sortedSectionsExt spec X)).length ≤ 1048576 := by
    refine Nat.le_trans (flatten_le _) ?_
    unfold X64ElfLayout.sortedSectionsExt
    rw [(hperm.map _).sum_nat, ← dirCount_eq]
    exact hd
  have hlin : linearSecsOk (lay.sortedSectionsExt spec X) = true :=
    linear_of_pairwise _ (fun s hs ↦ ho s ((mem_sortByVaddr _ s).mp hs))
      (sort_pairwise _ (ord_of_tree (Nat.le_trans (length_le_dirCount _) hd) hS hc))
  have hf : flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true :=
    flatSecsOk_of_linear _ _ 0 hlin
      (fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).1)
      fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).2
  have hn : allDistinct ((progLabels (lay.flatProgExt spec X)).map labelKey) = true := by
    refine allDistinct_of ?_
    unfold X64ElfLayout.flatProgExt X64ElfLayout.sortedSectionsExt
    rw [flatten_labels]
    refine ((hperm.flatMap_right fun s ↦ progLabels s.prog).map labelKey).symm.nodup ?_
    rw [← codeTab_fst _ ho]
    exact isTab_nodup hA
  have hl : X.all (fun s ↦ s.dirSizes.length == s.prog.length) = true := List.all_eq_true.mpr fun s hs ↦
    beq_iff_eq.mpr (ownOk_iff (ho s (List.mem_append_right _ hs))).1.symm
  simp only [X64ElfLayout.structuralOkExt, h1, h2, h3, hl, hb, hf, hn, decide_true, Bool.and_self]

/-- **The tree of all labels gives the host's addresses**: the look-up for each check on the file. -/
theorem addr_fast {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (hA : isTab A (codeTab (lay.rawSectionsExt spec X)) = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ l a, (match A.get (labelKey l) with
      | some e => bif Nat.blt e.2 (2 ^ 64) then some e.2 else none
      | none => none) = some a → (ProverAsm.Runtime.addrOf l).toNat = a := by
  intro l a h
  split at h
  · next e he =>
    cases hb : Nat.blt e.2 (2 ^ 64) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      obtain rfl := Option.some.inj h
      refine labelAt_addr hX (codeTab_at ?_) (Nat.blt_eq.mp hb)
      unfold addrIn
      rw [isTab_find hA, he]
      rfl
  · cases h

end

#guard_axioms structuralOkExt_of_fast
#guard_axioms addr_fast

end ProverAsm.Runtime.X64
