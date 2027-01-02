module

public import ProverAsm.Runtime.Sites.BusGkr
import ProverAsm.Heavy

/-!
# The vertical fold: the list of the tasks, in numbers

`tasks_get`: the task `i` of the tree `t` in `vfoldTasks`. `tasks_len`: how many there are.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open ProverAsm.Runtime

@[expose] public section

/-- The number of the tasks of the tree `t`, of `n t` groups. -/
def cnt (n : Nat → Nat) (t : Nat) : Nat := (n t + 31) / 32

/-- The number of the tasks of the trees before `t`. -/
def pre (n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => pre n t + cnt n t

end

public section

theorem tasks_split (n : Nat → Nat) : vfoldTasks n = (List.range (cnt n 0)).map (fun k ↦ (0, 32 * k)) ++ ((List.range (cnt n 1)).map (fun k ↦ (1, 32 * k)) ++ (List.range (cnt n 2)).map fun k ↦ (2, 32 * k)) := by
  rw [vfoldTasks, show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cnt]

theorem tasks_len (n : Nat → Nat) : (vfoldTasks n).length = pre n 3 := by
  rw [tasks_split]
  simp only [List.length_append, List.length_map, List.length_range, pre]
  omega

/-- **The task `i` of the tree `t`.** -/
theorem tasks_get (n : Nat → Nat) {t i : Nat} (ht : t < 3) (hi : i < cnt n t) : (vfoldTasks n)[pre n t + i]? = some (t, 32 * i) := by
  rw [tasks_split]
  match t, ht with
  | 0, _ => rw [List.getElem?_append_left (by simpa [pre] using hi)]; simp [pre, hi]
  | 1, _ =>
    rw [List.getElem?_append_right (by simp [pre]), List.getElem?_append_left (by simp [pre]; omega)]
    simp [pre, hi]
  | 2, _ =>
    rw [List.getElem?_append_right (by simp [pre]; omega), List.getElem?_append_right (by simp [pre]; omega)]
    have e : pre n 2 + i - cnt n 0 - cnt n 1 = i := by simp only [pre]; omega
    simp [e, hi]

theorem pre_le (n : Nat → Nat) {t i : Nat} (ht : t < 3) (hi : i < cnt n t) : pre n t + i < pre n 3 := by
  match t, ht with
  | 0, _ | 1, _ | 2, _ => simp only [pre] at hi ⊢; omega

end

end ProverAsm.Bus.X64.Products.Vert
