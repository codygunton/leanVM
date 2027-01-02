module

public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Heavy

/-!
# A step of two levels: a level is taken, and padded with ones

- `takeLevel`: the buffers after the level `N` of the tree `t` was taken; its place has an empty `Vec`. `treesOf_take`: the blocks.
- `pad`: the ones that are missing to a multiple of four.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Roots ProverAsm.Statement.Bus.X64

public section

/-- **The level `N` of the tree `t` is taken.** -/
@[expose] def takeLevel (B : Bufs) (t : Fin 3) (N : Nat) : Bufs := { B with level := fun u i ↦ if u = t ∧ i = N then ⟨8, 0⟩ else B.level u i }

theorem level_take {B : Bufs} {t u : Fin 3} {N i : Nat} : (takeLevel B t N).level u i = if u = t ∧ i = N then ⟨8, 0⟩ else B.level u i := rfl

/-- The number of ones that a list of `n` scalars needs to have a multiple of four, which is not zero. -/
@[expose] def pad (n : Nat) : Nat := 4 * ((max n 1 + 3) / 4) - n

/-- One element's part of a concatenation goes to the front. -/
theorem flatMap_take {α β : Type} [DecidableEq α] {f : α → List β} {a : α} : ∀ {l : List α}, l.Nodup → a ∈ l → (l.flatMap f).Perm (f a ++ l.flatMap fun x ↦ if x = a then [] else f x)
  | b :: l, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_left rfl, List.nil_append]
      refine List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun x hx ↦ ?_))
      exact (ite_eq_right fun e ↦ h1 (by rwa [← e])).symm
    · rw [ite_eq_right hb]
      refine ((flatMap_take h2 ((List.mem_cons.mp h).resolve_left fun e ↦ hb e.symm)).append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

theorem treeBlocks_take {B : Bufs} {g : ProductsArgs} {t : Fin 3} {N : Nat} (hN : N ≤ g.D) : (B.treeBlocks g t).Perm ((B.level t N).block 24 ++ (takeLevel B t N).treeBlocks g t) := by
  unfold Bufs.treeBlocks
  refine ((flatMap_take (List.nodup_range) (List.mem_range.mpr (Nat.lt_succ_of_le hN))).append_left _).trans ?_
  rw [← List.append_assoc]
  refine (List.perm_append_comm.append_right _).trans ?_
  rw [List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun i _ ↦ ?_)))
  by_cases h : i = N
  · rw [ite_eq_left h, level_take, ite_eq_left ⟨rfl, h⟩]; rfl
  · rw [ite_eq_right h, level_take, ite_eq_right fun e ↦ h e.2]

theorem treeBlocks_other {B : Bufs} {g : ProductsArgs} {t u : Fin 3} {N : Nat} (h : u ≠ t) : (takeLevel B t N).treeBlocks g u = B.treeBlocks g u := by
  unfold Bufs.treeBlocks
  exact congrArg _ (List.flatMap_congr fun i _ ↦ by rw [level_take, ite_eq_right fun e ↦ h e.1])

/-- The padding is at most three ones where there is a scalar. -/
theorem pad_le {n : Nat} (h : 0 < n) : pad n ≤ 3 ∧ n + pad n = 4 * ((n + 3) / 4) := by
  unfold pad
  rw [Nat.max_eq_left h]
  omega

end

/-- **The trees' blocks without the level that was taken.** -/
theorem treesOf_take {B : Bufs} {g : ProductsArgs} {t : Fin 3} {N : Nat} (hN : N ≤ g.D) : (treesOf B g).Perm ((B.level t N).block 24 ++ treesOf (takeLevel B t N) g) := by
  have h1 : ((List.finRange 3).flatMap (B.treeBlocks g)).Perm ((B.level t N).block 24 ++ (List.finRange 3).flatMap ((takeLevel B t N).treeBlocks g)) := by
    refine (flatMap_take (List.nodup_finRange 3) (List.mem_finRange t)).trans ?_
    refine ((treeBlocks_take hN).append_right _).trans ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ((flatMap_take (List.nodup_finRange 3) (List.mem_finRange t)).trans (List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun u _ ↦ ?_)))).symm
    by_cases h : u = t
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, treeBlocks_other h]
  refine (h1.append_left _).trans ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

end ProverAsm.Bus.X64.Products.Two
