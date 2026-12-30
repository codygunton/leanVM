module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanSrc
public import ProverX64V3Clmul.Execute.ExecOnce.CallModel
import ProverX64V3Clmul.Execute.ExecOnce.Loop2
import ProverAsm.Heavy

/-!
# `Plan::new`'s lists as the loops' folds (x86-64)

`planLists_new`: the lists of `planNew cp wit` are `cp`'s hints by the index table that the hint map's loop left
(`hmFold`), each hint with its number of `planIds` (the parts' loop's `hint_streams`), each list with the mark
`planMark`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open LeanVM.Parameters (E)

@[expose] public section

/-- The hints' stream numbers. -/
abbrev planIds (cp : Compiled) (wit : List (String × List (List E))) : List Nat := (planFold cp wit).2.2.2.1

/-- List `j`'s first hint's index. -/
abbrev planFirst (cp : Compiled) (j : Nat) : Nat := (hmFold cp.prog.size cp.hints j).2.2

/-- Whether stream `s` marks a list: one hint pops it, and it may be a loop's. -/
def planLoop (cp : Compiled) (wit : List (String × List (List E))) (s : Nat) : Bool :=
  s != noMark && (planFold cp wit).2.2.1.getD s 0 == 1 &&
    ProverAsm.Model.Execute.mayBeLoop (((planFold cp wit).2.1.getD s ⟨none, 0⟩).len)

/-- List `j`'s mark. -/
def planMark (cp : Compiled) (wit : List (String × List (List E))) (j : Nat) : Option Nat :=
  (((planIds cp wit).drop (planFirst cp j)).take (cp.hints.getD j (0, [])).2.length).find? (planLoop cp wit)

end

public section

variable {cp : Compiled} {wit : List (String × List (List E))} {nc : Nat} {hs : List (Nat × List RHint)}

/-- The index table's entries are at most the lists' count. -/
theorem hmFold_at_le : ∀ {t : Nat}, t ≤ hs.length → ∀ {pc v : Nat}, (hmFold nc hs t).1[pc]? = some v → v ≤ t
  | 0, _, pc, v, h => by
    have h' : (List.replicate nc 0)[pc]? = some v := h
    rw [List.getElem?_replicate] at h'
    split at h'
    · cases h'
      exact Nat.le_refl _
    · cases h'
  | t + 1, ht, pc, v, h => by
    rw [hmFold_at_succ (Nat.lt_of_succ_le ht), List.getElem?_set] at h
    split at h
    · split at h
      · cases h
        exact Nat.le_refl _
      · cases h
    · exact Nat.le_succ_of_le (hmFold_at_le (Nat.le_of_succ_le ht) h)

/-- **The plan's lists.** -/
theorem planLists_new : PlanLists cp (planIds cp wit) (planMark cp wit) (hmFold cp.prog.size cp.hints cp.hints.length).1
    (planFirst cp) (planNew cp wit).1 := by
  have hdef : ∀ pc, (planNew cp wit).1.lists pc = match (hmFold cp.prog.size cp.hints cp.hints.length).1[pc]? with
      | some (j + 1) => (hmFold cp.prog.size cp.hints cp.hints.length).2.1[j]?.map fun l ↦
          (⟨l.1.zip (((planIds cp wit).drop l.2).take l.1.length),
            (((planIds cp wit).drop l.2).take l.1.length).find? (planLoop cp wit)⟩ : HintList)
      | _ => none := fun pc ↦ by
    rw [hmFold_full]
    rfl
  have hget : ∀ j (hj : j < cp.hints.length), (hmFold cp.prog.size cp.hints cp.hints.length).2.1[j]? =
      some (cp.hints[j].2, planFirst cp j) := fun j hj ↦ hmFold_get (Nat.le_refl _) hj
  refine ⟨rfl, fun pc _ h ↦ ?_, fun pc l h ↦ ?_⟩
  · rw [hdef] at h
    rw [List.getD_eq_getElem?_getD]
    split at h
    · next j hj =>
      have hle := hmFold_at_le (Nat.le_refl _) hj
      rw [hget j (by omega)] at h
      cases h
    · next hne =>
      cases hv : (hmFold cp.prog.size cp.hints cp.hints.length).1[pc]? with
      | none => rfl
      | some v =>
        cases v with
        | zero => rfl
        | succ j => exact (hne j hv).elim
  · rw [hdef] at h
    split at h
    · next j hj =>
      have hle := hmFold_at_le (Nat.le_refl _) hj
      have hlt : j < cp.hints.length := by omega
      rw [hget j hlt] at h
      refine ⟨j, hlt, by rw [List.getD_eq_getElem?_getD, hj]; rfl, ?_⟩
      have hm : planMark cp wit j = (((planIds cp wit).drop (planFirst cp j)).take cp.hints[j].2.length).find?
          (planLoop cp wit) := by
        unfold planMark
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hm]
      exact (Option.some.inj h).symm
    · cases h

/-- A mark is one of the list's stream numbers, and no `u32::MAX`. -/
theorem planMark_ne {j m : Nat} (h : planMark cp wit j = some m) : m ≠ noMark := fun e ↦ by
  have hp := List.find?_some h
  unfold planLoop at hp
  rw [e] at hp
  simp at hp

#guard_axioms planLists_new
#guard_axioms planMark_ne

end

end ProverX64V3Clmul.Execute.ExecOnce
