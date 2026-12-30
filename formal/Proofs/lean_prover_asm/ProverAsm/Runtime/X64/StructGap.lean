module

public import ProverAsm.Runtime.X64.LayoutShards
import all ProverAsm.Runtime.X64.StructFast
import all ProverAsm.Runtime.X64.LayoutShards
import all Elf.X64.HostExt
import ProverAsm.Heavy

/-!
# A layout with more sections in a gap

`structural_gap`: a layout that is certified by parts stays structurally right with further sections `Y`, for example a C library, that lie in a gap
`[lo, hi)` of it and have none of its labels. The offsets of the thread-locals are empty sections just below `2 ^ 64`, so a library is never above
all sections of the prover.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

@[expose] public section

/-- **The tests on the further sections `Y`**: they are right by themselves (trees `S'`, `A'`), lie in the gap from `lo` to `hi`, have no label of
the tree `A`, and all directives together are few enough. Each certified section (tree `S`, `n` directives) ends at `lo` or below, or starts at
`hi` or above. -/
def gapOk (S A S' A' : KTree) (Y : List (FlatSec Instr ConstExpr)) (n lo hi : Nat) : Bool :=
  structFast S' A' Y && Nat.ble (n + dirCount Y) shift &&
    (Y.all fun s ↦ Nat.ble lo s.vaddr && Nat.blt s.vaddr hi && Nat.ble (s.vaddr + s.byteLen) hi) &&
    (S.entries.all fun e ↦ Nat.ble e.2.2 lo || Nat.ble hi (e.1 / shift)) && (codeTab Y).all fun e ↦ (A.get e.1).isNone

end

public section

/-- `structuralOkExt` from facts on the sections as they are listed, before any sort. -/
private theorem structural_of_facts {spec : X64ElfSpec} {lay : X64ElfLayout} {X secs : List (FlatSec Instr ConstExpr)}
    (h1 : lay.codeAddrs.length = spec.codeFns.length) (h2 : lay.instrSizes.length = spec.codeFns.length)
    (h3 : lay.rodataAddrs.length = spec.rodataSecs.length) (hs : lay.rawSectionsExt spec X = secs) (ho : ∀ s ∈ secs, ownOk s = true)
    (hd : dirCount secs ≤ shift) (hp : secs.Pairwise Ord) (hn : ((codeTab secs).map (·.1)).Nodup) : lay.structuralOkExt spec X = true := by
  subst hs
  have hperm := sort_perm (lay.rawSectionsExt spec X)
  have hb : (flattenDirSizes (lay.sortedSectionsExt spec X)).length ≤ 1048576 := by
    refine Nat.le_trans (flatten_le _) ?_
    unfold X64ElfLayout.sortedSectionsExt
    rw [(hperm.map _).sum_nat, ← dirCount_eq]
    exact hd
  have hlin : linearSecsOk (lay.sortedSectionsExt spec X) = true :=
    linear_of_pairwise _ (fun s hs ↦ ho s ((mem_sortByVaddr _ s).mp hs)) (sort_pairwise _ hp)
  have hf : flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true :=
    flatSecsOk_of_linear _ _ 0 hlin
      (fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).1)
      fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).2
  have hn' : allDistinct ((progLabels (lay.flatProgExt spec X)).map labelKey) = true := by
    refine allDistinct_of ?_
    unfold X64ElfLayout.flatProgExt X64ElfLayout.sortedSectionsExt
    rw [flatten_labels]
    refine ((hperm.flatMap_right fun s ↦ progLabels s.prog).map labelKey).symm.nodup ?_
    rw [← codeTab_fst _ ho]
    exact hn
  have hl : X.all (fun s ↦ s.dirSizes.length == s.prog.length) = true := List.all_eq_true.mpr fun s hs ↦
    beq_iff_eq.mpr (ownOk_iff (ho s (List.mem_append_right _ hs))).1.symm
  simp only [X64ElfLayout.structuralOkExt, h1, h2, h3, hl, hb, hf, hn', decide_true, Bool.and_self]

/-- **`structuralOkExt` with further sections in a gap.** -/
theorem structural_gap {S A S' A' : KTree} {fs : List FnAt} {ts : List TabAt} {X Y : List (FlatSec Instr ConstExpr)} {i j n lo hi : Nat}
    (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true) (hY : gapOk S A S' A' Y n lo hi = true) :
    (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ Y) = true := by
  have hdn := h.dirs
  have hB := struct_of_part h hl
  revert hB hdn
  generalize hsecs : fs.map fnSec ++ (ts.map tabSec ++ X) = B
  intro hdn hB
  simp only [gapOk, Bool.and_eq_true, Nat.ble_eq] at hY
  obtain ⟨⟨⟨⟨hY, hd⟩, hin⟩, hout⟩, hnew⟩ := hY
  simp only [structFast, Bool.and_eq_true, Nat.ble_eq] at hB hY
  obtain ⟨⟨⟨⟨o1, d1⟩, s1⟩, c1⟩, a1⟩ := hB
  obtain ⟨⟨⟨⟨o2, d2⟩, s2⟩, c2⟩, a2⟩ := hY
  have o1 := List.all_eq_true.mp o1
  have o2 := List.all_eq_true.mp o2
  have inside : ∀ s ∈ Y, lo ≤ s.vaddr ∧ s.vaddr < hi ∧ s.vaddr + s.byteLen ≤ hi := fun s hs ↦ by
    have := List.all_eq_true.mp hin s hs
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have outside : ∀ s ∈ B, s.vaddr + s.byteLen ≤ lo ∨ hi ≤ s.vaddr := fun s hs ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    have hm := isTab_mem s1 (j := k) (by rw [length_secKeys]; exact hk)
    rw [getElem_secKeys B 0 k hk] at hm
    have := List.all_eq_true.mp hout _ hm
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.zero_add] at this
    have hlen := Nat.le_trans (length_le_dirCount B) d1
    have e : (B[k].vaddr * shift + k) / shift = B[k].vaddr := by
      unfold shift at hlen ⊢
      omega
    rwa [e] at this
  refine structural_of_facts (secs := B ++ Y) (by simp [layOf, specOf]) (by simp [layOf, specOf]) (by simp [layOf, specOf]) ?_ ?_ ?_ ?_ ?_
  · rw [raw_eq, ← hsecs, ← List.append_assoc (ts.map tabSec), ← List.append_assoc]
  · exact fun s hs ↦ (List.mem_append.mp hs).elim (o1 s) (o2 s)
  · rw [dirCount_append, hdn]
    exact hd
  · refine List.pairwise_append.mpr ⟨ord_of_tree (Nat.le_trans (length_le_dirCount _) d1) s1 c1,
      ord_of_tree (Nat.le_trans (length_le_dirCount _) d2) s2 c2, fun s hs x hx ↦ ?_⟩
    have h1 := outside s hs
    have h2 := inside x hx
    unfold Ord
    split <;> omega
  · rw [codeTab_append, List.map_append]
    refine List.nodup_append.mpr ⟨isTab_nodup a1, isTab_nodup a2, fun a ha b hb e ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 := passOk_get (Bool.and_eq_true_iff.mp a1).1 k hk
    have h2 := List.all_eq_true.mp hnew y hy
    rw [e] at h1
    rw [h1] at h2
    cases h2

end

#guard_axioms structural_gap

end ProverAsm.Runtime.X64
