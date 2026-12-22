module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Inv

/-!
# `drop_glue::<Form>`: the blocks along the loop

The blocks of a list that, with others, is a permutation of the tree's are the tree's, none freed,
pairwise apart (`part_facts`). A step of the iterator in the state `frAt t h k` frees blocks that,
with the next state's live nodes, are this state's (`step_perm`); with an entry left it hands out
entry `k`, the node of a live block (`step_some`), else none and the front taken (`step_none`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 ProverAsm.Statement.Commit
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt FrontAt count kvAt climbed restBlocks
  pathBlocks rest_perm rest_end PwApart nodup_of_apart)

/-- **A part of a permutation of the blocks `bs`**: its blocks are in `bs` and apart from the other
parts'. -/
theorem part_facts {bs F X Y : List (BitVec 64 × Nat)} (hp : (F ++ X ++ Y).Perm bs) (hnd : bs.Nodup) :
    (∀ x ∈ X, x ∈ bs ∧ x ∉ F ∧ x ∉ Y) ∧ X.Subperm bs := by
  have hnd' := hp.nodup_iff.mpr hnd
  refine ⟨fun x hx => ⟨hp.subset (by simp [hx]), fun hF => ?_, fun hY => ?_⟩, ?_⟩
  · rw [List.append_assoc, List.nodup_append] at hnd'
    exact hnd'.2.2 x hF x (by simp [hx]) rfl
  · rw [List.nodup_append] at hnd'
    exact hnd'.2.2 x (by simp [hx]) x hY rfl
  · exact (List.sublist_append_right F X |>.trans (List.sublist_append_left _ Y)).subperm.trans hp.subperm

/-- The front of the iterator after `k` entries of a tree. -/
theorem front_of {d : DataMem} {it : BitVec 64} {n : Node} {h k : Nat}
    (hi : IterAt d it (frAt (some n) h k)) : FrontAt d h none n k ∧ (frAt (some n) h k).blocks = restBlocks n k := by
  simp only [frAt] at hi ⊢
  split at hi
  · subst_vars; exact ⟨hi.2.2.2.2.2, rfl⟩
  · rename_i hk; simp only [hk, ↓reduceIte]; exact ⟨hi.2.2.2.2.2.2, rfl⟩

/-- **The step's blocks**: the ones it frees and the next state's live nodes are this state's. -/
theorem step_perm {d : DataMem} {it : BitVec 64} {t : Option Node} {h k : Nat} (hk : k ≤ cnt t)
    (hi : IterAt d it (frAt t h k)) :
    ((frAt t h k).step.2.2 ++ (frAt t h k).step.1.blocks).Perm (frAt t h k).blocks := by
  cases t with
  | none => simp [frAt, Front.step, Front.blocks]
  | some n =>
    obtain ⟨hF, hb⟩ := front_of hi
    rw [hb]
    have hs : (frAt (some n) h k).step = if k < count n then (.edge n h (k + 1), some (kvAt n h k), climbed n k)
        else (.taken, none, pathBlocks n k) := by
      simp only [frAt]; split
      · subst_vars; simp [Front.step]
      · simp [Front.step]
    rw [hs]
    split
    · rename_i hlt
      exact (rest_perm n h k none hF hlt).symm
    · rename_i hge
      simp only [Front.blocks, List.append_nil]
      exact (rest_end n h k none hF (by omega)).symm

/-- **A step with an entry left** hands out entry `k`. -/
theorem step_some {t : Option Node} {h k : Nat} (hk : k < cnt t) :
    ∃ n, t = some n ∧ (frAt t h k).step = (.edge n h (k + 1), some (kvAt n h k), climbed n k) := by
  cases t with
  | none => simp [cnt] at hk
  | some n =>
    refine ⟨n, rfl, ?_⟩
    simp only [cnt] at hk
    simp only [frAt]; split
    · subst_vars; simp [Front.step, hk]
    · simp [Front.step, hk]

/-- **A step with none left** hands out none and takes the front. -/
theorem step_none {t : Option Node} {h k : Nat} (hk : cnt t ≤ k) :
    (frAt t h k).step.1 = .taken ∧ (frAt t h k).step.2.1 = none := by
  cases t with
  | none => simp [frAt, Front.step]
  | some n =>
    simp only [cnt] at hk
    simp only [frAt]; split
    · subst_vars; simp [Front.step, Nat.not_lt.mpr hk]
    · simp [Front.step, Nat.not_lt.mpr hk]

/-- With no entry left, no key is left. -/
theorem keysOf_end {t : Option Node} {k : Nat} (hk : k ≤ cnt t) (hk' : cnt t ≤ k) : keysOf t k = [] := by
  cases t with
  | none => rfl
  | some n =>
    simp only [cnt] at hk hk'
    rw [show k = count n by omega]
    exact keysFrom_count n

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
