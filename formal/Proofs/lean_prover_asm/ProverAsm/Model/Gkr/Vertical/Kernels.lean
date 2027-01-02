module

public import ProverAsm.Model.Gkr.Vertical.Fold
public import ProverAsm.Model.Gkr.Products.Prove

/-!
# The vertical kernels meet the products model's contract

The vertical kernels as the products model calls them (`kernels`), a group written or not
(`Option Group`), and their contract `VerticalKernels.Sound` (`kernels_sound`), from `message_eq`,
`fold_eq`, `productsInto_sound` and `toRows_empty`; so the products prover with these kernels makes
the moves of `gkrA` (`proveProducts_vertical_eq`). The contract's `3 ≤ |vars|` is discharged inside
the products model, where the vertical path runs only from `VERTICAL_ROWS = 2^10` logical rows.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- An input of the products model: a row table or groups, with its identity runs. -/
def toInput (d : (Array E ⊕ Array (Option Group)) × List (Nat × Nat)) : Input :=
  ⟨match d.1 with
    | .inl v => .rows v
    | .inr g => .groups g, d.2⟩

/-- **The vertical kernels**, as the products model calls them. -/
def kernels : VerticalKernels where
  Grp := Option Group
  productsInto := productsInto
  message := message
  fold := fun inputs r eq ↦ let res := fold (fun t ↦ toInput (inputs t)) r eq; (res.2, res.1)
  toRows := toRows

theorem rowsOf_toInput (d : (Array E ⊕ Array (Option Group)) × List (Nat × Nat)) :
    rowsOf (toInput d) = kernels.rowsOf d.1 d.2 := by
  obtain ⟨d, ones⟩ := d
  cases d <;> rfl

/-- **The vertical kernels meet the products model's contract.** -/
theorem kernels_sound : kernels.Sound where
  productsInto := productsInto_sound
  message := fun v ones vars x hrep _ h3 ↦ message_eq v ones vars x hrep h3
  toRows_empty := toRows_empty
  fold := by
    intro inputs r vars x hin h3 t
    have key : kernels.rowsOf (inputs t).1 (inputs t).2 = rowsOf (toInput (inputs t)) :=
      (rowsOf_toInput _).symm
    have h := (hin t).1
    rw [key] at h
    have := fold_eq (fun t ↦ toInput (inputs t)) r vars x t h h3
    intro T R
    simp only [T, R, key]
    exact this

/-- **`prove_products_with`, with the vertical kernels, makes the moves of `gkrA`**:
`proveProducts_eq` with no hypothesis on the kernels. -/
theorem proveProducts_vertical_eq (threads D : Nat) (leaves : Fin 3 → Leaves) (P : Fin 3 → Array E)
    (hD : log2Ceil (leaves 0).values.size = D) (hok : ∀ t, LeavesOk (P t) D (leaves t))
    (hroot : (treeLevel (P 1) D).getD 0 0 = (treeLevel (P 0) D).getD 0 0) :
    (proveProducts kernels threads leaves).bind
        (fun p ↦ .ret (p.point, [p.values 0, p.values 1, p.values 2])) =
      (gkrA D (treeLayers D (P 0)) (treeLayers D (P 1)) (treeLayers D (P 2))).bind
        (fun g ↦ .ret g.2) :=
  proveProducts_eq kernels_sound threads D leaves P hD hok hroot

/-! ## What `leave_groups`' contract asks of a layer -/

/-- `fold`'s outputs: `nOutOf` groups a tree. -/
theorem fold_outs_size (inputs : Fin 3 → Input) (r : E) (eq : SplitEq) (t : Fin 3) :
    ((fold inputs r eq).1 t).size = nOutOf inputs t :=
  (foldOuts_inv inputs (splat r) eq (fun u ↦ coarsen (inputs u).ones 1) (nOutOf inputs)
    (foldTasks (nOutOf inputs)) t).1

/-- **A fused round keeps a tree's runs sorted.** -/
theorem sorted_ones (trees : Fin 3 → LayerState kernels) (r : E) (eq : SplitEq) (t : Fin 3)
    (hs : Sorted (trees t).ones) : Sorted ((foldAndMessage kernels trees r eq).1 t).ones := by
  unfold foldAndMessage
  split
  · exact sorted_coarsen hs 1
  · show Sorted ((trees t).leaveGroups.foldAndMessageScalar r eq).1.ones
    rw [(foldAndMessageScalar_fields r eq _).2.2, leaveGroups_eq]
    exact sorted_coarsen hs 1

/-- **Every group a fused round leaves unwritten is covered by the tree's runs**, which `leave_groups`
reads as the identity. -/
theorem none_covered (trees : Fin 3 → LayerState kernels) (r : E) (eq : SplitEq) (t : Fin 3) (i : Nat)
    (h : i < ((foldAndMessage kernels trees r eq).1 t).groups.size)
    (hn : ((foldAndMessage kernels trees r eq).1 t).groups[i] = none) :
    covered ((foldAndMessage kernels trees r eq).1 t).ones (16 * i) (16 * i + 16) = true := by
  revert h hn
  unfold foldAndMessage
  split
  · intro h hn
    let inputs := fun u ↦ toInput (verticalInputs trees u)
    change i < ((fold inputs r eq).1 t).size at h
    change ((fold inputs r eq).1 t)[i] = none at hn
    change covered (coarsen (inputs t).ones 1) (16 * i) (16 * i + 16) = true
    have ho := fold_outs inputs r eq t (by rwa [fold_outs_size] at h)
    rw [Array.getElem?_eq_getElem h, hn, Option.some.injEq] at ho
    by_contra hc
    simp [hc] at ho
  · intro h
    have : ((trees t).leaveGroups.foldAndMessageScalar r eq).1.groups = #[] := by
      rw [(foldAndMessageScalar_fields r eq _).2.1, leaveGroups_eq]
    exact absurd h (by simp only [this, Array.size_empty]; omega)

end ProverAsm.Model.Gkr.Vertical

end
