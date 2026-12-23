module

public import ProverAsm.Layout.X64.Build.Link4
public import ProverAsm.Model.Witness.Columns.BuildWindows
public import ProverAsm.Model.Witness.Columns.Facts
public import ProverAsm.Layout.FillJob.Model

/-!
# The memory's four windows pairwise apart

`split_stack`'s loop (`carve`) hands each placed column the next slots of the stack, so its nonempty windows lie
below the slots taken and are pairwise apart (`carve_inv`). The windows of `build` (`Link4`) below `q_keccak`'s column
are `carve`'s (`virtualWindows` and `spareWindows` set columns from `q_keccak`'s on): the memory's four windows are
pairwise apart (`link4_memApart`).
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Model.Witness.Columns
open ProverAsm.Contract.Layout
open LeanVM.Protocol.Verifier (qkeccak Placement)

@[expose] public section

/-- `carve`'s invariant at `t` slots taken: each nonempty window below `t`, the windows pairwise apart. -/
def CarveInv (wins : Array Win) (t : Nat) : Prop :=
  (∀ c, (wins.getD c Win.empty).len ≠ 0 → (wins.getD c Win.empty).off + (wins.getD c Win.empty).len ≤ t) ∧
    WinsApart wins

theorem getD_set!_win (a : Array Win) (i c : Nat) (v : Win) :
    (a.set! i v).getD c Win.empty = if c = i ∧ i < a.size then v else a.getD c Win.empty := by
  rw [Array.set!_eq_setIfInBounds, ProverAsm.Contract.Layout.getD_setIfInBounds]

/-- **`carve` keeps its invariant**: each step's window is the next slots, above every window before it. -/
theorem carve_inv (qLen : Nat) : ∀ (l : List (Nat × Placement)) (wins : Array Win) (t : Nat)
    {wins' : Array Win} {t' : Nat}, carve qLen l wins t = some (wins', t') → CarveInv wins t →
    CarveInv wins' t' ∧ wins'.size = wins.size
  | [], wins, t, wins', t', h, hi => by
    simp only [carve, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hi, rfl⟩
  | (i, p) :: rest, wins, t, wins', t', h, hi => by
    simp only [carve] at h
    split at h
    · rename_i hc
      have hstep : CarveInv (wins.set! i ⟨.stack, t, 2 ^ p.variableCount⟩) (t + 2 ^ p.variableCount) := by
        obtain ⟨hlt, hap⟩ := hi
        refine ⟨fun c hl => ?_, fun c c' hne hl hl' => ?_⟩
        · rw [getD_set!_win] at hl ⊢
          split_ifs at hl ⊢ with hci
          · exact Nat.le_refl _
          · have := hlt c hl
            have := Nat.zero_le (2 ^ p.variableCount)
            omega
        · rw [getD_set!_win] at hl hl' ⊢
          rw [getD_set!_win]
          split_ifs at hl hl' ⊢ with h1 h2 h2
          · exact absurd (h1.1.trans h2.1.symm) hne
          · exact .inr (.inr (hlt c' hl'))
          · exact .inr (.inl (hlt c hl))
          · exact hap c c' hne hl hl'
      obtain ⟨hinv, hsz⟩ := carve_inv qLen rest _ _ h hstep
      exact ⟨hinv, by rw [hsz, Array.size_set!]⟩
    · cases h

/-- No window at all is a `carve` invariant at `0`. -/
theorem carveInv_empty (n : Nat) : CarveInv (Array.replicate n Win.empty) 0 := by
  have h0 : ∀ c, ((Array.replicate n Win.empty).getD c Win.empty).len = 0 := fun c => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  exact ⟨fun c hl => absurd (h0 c) hl, fun c _ _ hl => absurd (h0 c) hl⟩

/-- **A fold of `set!`s at indices from `B` on** keeps the windows below `B`. -/
theorem getD_fold_set_ge {α : Type} (n B : Nat) (idx : Nat → Nat) (hidx : ∀ k, B ≤ idx k) (val : Nat → α)
    (xs : Array α) {c : Nat} (hc : c < B) (d : α) :
    (Nat.fold n (fun k _ w ↦ w.set! (idx k) (val k)) xs).getD c d = xs.getD c d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Array.set!_eq_setIfInBounds, ProverAsm.Contract.Layout.getD_setIfInBounds]
    split_ifs with h
    · exact absurd hc (by have := hidx n; omega)
    · exact ih

/-- `build`'s windows below the `KECCAK` table's columns and `q_keccak`'s are `split_stack`'s. -/
theorem spare_virtual_low (wins : Array Win) (qk : Win) (steps : Nat) (hs : 179 ≤ wins.size) {c : Nat}
    (hc : c < qkeccak) :
    (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty) qk steps).getD c Win.empty =
      wins.getD c Win.empty := by
  have hq : qkeccak = 5 := rfl
  unfold spareWindows
  rw [getD_fold_set_ge _ 73 _ (fun k => by rw [← keccakBase_eq]; omega) _ _ (by omega), getD_set!_win]
  split_ifs with h
  · omega
  · exact virtualWindows_getD_low wins steps hs (by omega)

/-- **`split_stack`'s windows are pairwise apart** when it succeeds, and one per placement. -/
theorem splitStack_apart {b0 b : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack b0 pl = some (b, wins)) : WinsApart wins ∧ wins.size = pl.length := by
  unfold splitStack at h
  split at h
  · rename_i wins' placed hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨hi, hsz⟩ := carve_inv _ _ _ _ hc (carveInv_empty _)
    exact ⟨hi.2, by rw [hsz, Array.size_replicate]⟩
  · cases h

/-- **`build`'s windows below `q_keccak`'s column are pairwise apart** (`Link4`, `N_COLUMNS` placements). -/
theorem link4_lowApart {a : BuildArgs} {M : Model4} (hL : Link4 a M) (hpl : 179 ≤ a.stackLayout.placements.length)
    {c c' : Nat} (hc : c < qkeccak) (hc' : c' < qkeccak) (hne : c ≠ c')
    (hl : (M.wins.getD c Win.empty).len ≠ 0) (hl' : (M.wins.getD c' Win.empty).len ≠ 0) :
    (M.wins.getD c Win.empty).Apart (M.wins.getD c' Win.empty) := by
  obtain ⟨-, qLen, b, wins, -, hs, -, hW, -⟩ := hL
  obtain ⟨hap, hsz⟩ := splitStack_apart hs
  rw [hW] at hl hl' ⊢
  rw [spare_virtual_low wins _ _ (by omega) hc, spare_virtual_low wins _ _ (by omega) hc'] at *
  exact hap c c' hne hl hl'

end

end ProverAsm.Layout.X64.Build
