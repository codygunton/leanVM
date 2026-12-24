module

public import ProverAsm.Model.KeccakGkr.Stage.Adapter

/-!
# `Witness::from_committed`'s caller facts, from `keccak::shape`

G6 calls `Witness::from_committed(shape, instances, committed)` (directive 6326) with the `KECCAK` reduction's data,
`⟨keccak::shape steps, steps⟩` (`KeccakBuildEnds.reduction`), and `q_keccak`'s window of the stacked witness,
`2^(nLog + 6)` words (`writeCommittedCol`). `FromCommittedPre` asks of them what this file derives (rule 38, kind
(b): facts of the model's `shape`, not of the compiler):

* `shape_valid`: `Shape::new`'s checks hold (`9 ≤ nLog`, the depth `12` dividing `24`);
* `steps_le_n`: `instances ≤ 2^nLog`, `shape` rounding the steps up to a power of two;
* `slots_le_window`: `25 · 2^nLog ≤ 2^(nLog + 6)`, the committed window holds `25 n` words;
* `written_lt`: the extent's bytes, `2560000 · ⌈steps / 512⌉ < 2^63`, from `steps ≤ 2^30`. This one does not
  follow from `shape` alone (`shape` bounds nothing above): its bound is the row bound of `layout_of`'s
  precondition (`LayoutOfFragPre`: each table at most `2^30` rows, `MAX_STEPS`), the `KECCAK` table's rows being
  the steps (`KeccakBuildEnds.steps_eq`).

`(steps + 511) / 512` is `FromCommitted.writtenOf steps`.
-/

namespace ProverAsm.Prove.Exec.G6

open ProverAsm.Model.Orch (shape)
open ProverAsm.Model.KeccakGkr.Stage (toGkrShape)

@[expose] public section

/-- `n ≤ 2 ^ log2Ceil n`. -/
theorem le_two_pow_log2Ceil (n : Nat) : n ≤ 2 ^ LeanVM.log2Ceil n := by
  unfold LeanVM.log2Ceil LeanVM.bitLength
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- **`Shape::new`'s checks** hold of `keccak::shape`. -/
theorem shape_valid (steps : Nat) : (toGkrShape (shape steps)).Valid where
  nLog_ge := Nat.le_max_right _ _
  depth_pos := by show 0 < 12; decide
  depth_dvd := by show 12 ∣ 24; decide

/-- **The instances fit the shape**: `steps ≤ 2^nLog`. -/
theorem steps_le_n (steps : Nat) : steps ≤ (toGkrShape (shape steps)).n :=
  Nat.le_trans (le_two_pow_log2Ceil steps) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))

/-- **The window holds the committed slots**: `25 · 2^nLog ≤ 2^(nLog + 6)`. -/
theorem slots_le_window (steps : Nat) :
    25 * (toGkrShape (shape steps)).n ≤ 2 ^ ((shape steps).nLog + 6) := by
  show 25 * 2 ^ (shape steps).nLog ≤ 2 ^ ((shape steps).nLog + 6)
  rw [Nat.pow_add]
  have h : (2 : Nat) ^ 6 = 64 := rfl
  rw [h]
  omega

/-- **The extent's bytes below `2^63`**, at most `2^30` steps. -/
theorem written_lt {steps : Nat} (h : steps ≤ 2 ^ 30) : 2560000 * ((steps + 511) / 512) < 2 ^ 63 := by
  have hq : (steps + 511) / 512 ≤ (2 ^ 30 + 511) / 512 :=
    Nat.div_le_div_right (Nat.add_le_add_right h 511)
  calc 2560000 * ((steps + 511) / 512) ≤ 2560000 * ((2 ^ 30 + 511) / 512) := Nat.mul_le_mul_left _ hq
    _ < 2 ^ 63 := by decide

end

end ProverAsm.Prove.Exec.G6
