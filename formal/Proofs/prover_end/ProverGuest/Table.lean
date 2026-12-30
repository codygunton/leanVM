module

public import Bridge.ProverAsm.Statement.Prove
public import Spec.Data.AdviceHints
import all Spec.Data.AdviceHints

/-!
# The aggregation guest's hint table is of a valid input

`Spec.Data.adviceHints` is the table that `guest-export` writes from the Rust compiler. Here is what the prover's statement asks of an input's hints (`ValidInput`), for this table:

- `guestHints_shaped`: each hint has a shape that the deployed executor handles (`Hint.Shaped`): among them each `WindowsExp`'s width is at most `64` and its windows end by bit `192`, and each `BitDecompose` and
  `DigitDecomposeExp` has few enough bits;
- `guestHints_pc`: each `pc` is below `2 ^ 19`, the guest's length; `guestHints_asc`: they ascend, so no `pc` has two lists (`guestHints_nodup`).

The kernel reads the table once, function by function (`ups`): `ups lo fs` holds if the `pc`s ascend from `lo` on through all functions, end by `2 ^ 19`, and each hint passes `shapedB`.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM.Prover.Exec ProverAsm.Statement

/-- `Hint.Shaped`, as a Boolean. -/
def shapedB : Hint → Bool
  | .log2Ceil _ _ nbits _ => Nat.ble nbits 64
  | .bitDecompose _ _ nbits => Nat.ble nbits 192
  | .bitDecomposeExp _ _ nbits => Nat.ble nbits 64
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => Nat.ble nbits 64 && Nat.ble digitBits 64
  | .windowsExp _ _ _ start width count => Nat.ble width 64 && Nat.ble (start + width * count) 192
  | .fieldLimbs _ _ len => Nat.ble 1 len && Nat.ble len 3
  | _ => true

theorem shaped_of_shapedB : ∀ {h : Hint}, shapedB h = true → Hint.Shaped h := by
  intro h hs
  cases h <;> simp_all [shapedB, Hint.Shaped]

/-- A function's hints from `lo` on: the `pc` after the last, or `none` if a `pc` is out of order or a hint has another shape. -/
def up : Nat → List (Nat × List Hint) → Option Nat
  | lo, [] => some lo
  | lo, (pc, hs) :: r => bif Nat.ble lo pc && hs.all shapedB then up (pc + 1) r else none

/-- `up` through all functions, up to `2 ^ 19`. -/
def ups : Nat → List (Nat × Nat × List (Nat × List Hint)) → Bool
  | lo, [] => Nat.ble lo (2 ^ 19)
  | lo, (_, _, l) :: fs => match up lo l with
    | some m => ups m fs
    | none => false

/-- What `up` says of a list `l` that ends before `m`. -/
structure Ok (lo m : Nat) (l : List (Nat × List Hint)) : Prop where
  le : lo ≤ m
  asc : (l.map (·.1)).Pairwise (· < ·)
  mem : ∀ e ∈ l, lo ≤ e.1 ∧ e.1 < m ∧ ∀ h ∈ e.2, Hint.Shaped h

theorem up_ok : ∀ {l : List (Nat × List Hint)} {lo m : Nat}, up lo l = some m → Ok lo m l
  | [], lo, m, h => by
    obtain rfl : lo = m := Option.some.inj h
    exact ⟨Nat.le_refl _, .nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | (pc, hs) :: r, lo, m, h => by
    rw [up] at h
    cases hc : (Nat.ble lo pc && hs.all shapedB) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
      have h1 := Nat.le_of_ble_eq_true h1
      have o := up_ok (show up (pc + 1) r = some m from h)
      refine ⟨by have := o.le; omega, List.pairwise_cons.2 ⟨fun q hq ↦ ?_, o.asc⟩, fun e he ↦ ?_⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact (o.mem e he).1
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨h1, o.le, fun k hk ↦ shaped_of_shapedB (List.all_eq_true.1 h2 k hk)⟩
        · obtain ⟨a1, a2, a3⟩ := o.mem e he
          exact ⟨by omega, a2, a3⟩

theorem ups_ok : ∀ {fs : List (Nat × Nat × List (Nat × List Hint))} {lo : Nat}, ups lo fs = true → Ok lo (max lo (2 ^ 19)) (fs.map (·.2.2)).flatten ∧ lo ≤ 2 ^ 19
  | [], lo, h => ⟨⟨Nat.le_max_left _ _, .nil, fun _ h ↦ absurd h List.not_mem_nil⟩, Nat.le_of_ble_eq_true h⟩
  | (_, _, l) :: fs, lo, h => by
    rw [ups] at h
    cases hu : up lo l with
    | none => rw [hu] at h; cases h
    | some m =>
      rw [hu] at h
      have o := up_ok hu
      obtain ⟨p, hm⟩ := ups_ok (show ups m fs = true from h)
      have hle := o.le
      refine ⟨⟨Nat.le_max_left _ _, ?_, fun e he ↦ ?_⟩, by omega⟩
      · rw [List.map_cons, List.flatten_cons, List.map_append]
        refine List.pairwise_append.2 ⟨o.asc, p.asc, fun a ha b hb ↦ ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
        exact Nat.lt_of_lt_of_le (o.mem e he).2.1 (p.mem k hk).1
      · rw [List.map_cons, List.flatten_cons] at he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨a1, a2, a3⟩ := o.mem e he
          exact ⟨a1, by omega, a3⟩
        · obtain ⟨a1, a2, a3⟩ := p.mem e he
          exact ⟨by omega, by omega, a3⟩

/-- The whole table, read once. -/
theorem table_ok : ups 0 LeanVM.Guest.Data.adviceFns = true := by decide +kernel

theorem hints_ok : Ok 0 (2 ^ 19) LeanVM.Guest.Data.adviceHints := (ups_ok table_ok).1

public section

/-- **Each hint of the guest has a shape that the deployed executor handles.** -/
theorem guestHints_shaped : ∀ e ∈ LeanVM.Guest.Data.adviceHints, ∀ h ∈ e.2, Hint.Shaped h := fun e he ↦ (hints_ok.mem e he).2.2

/-- **The guest's hints sit inside its program.** -/
theorem guestHints_pc : ∀ e ∈ LeanVM.Guest.Data.adviceHints, e.1 < 2 ^ 19 := fun e he ↦ (hints_ok.mem e he).2.1

/-- **The guest's hints come with ascending `pc`s.** -/
theorem guestHints_asc : (LeanVM.Guest.Data.adviceHints.map (·.1)).Pairwise (· < ·) := hints_ok.asc

/-- **No `pc` of the guest has two lists of hints.** -/
theorem guestHints_nodup : (LeanVM.Guest.Data.adviceHints.map (·.1)).Nodup := hints_ok.asc.imp Nat.ne_of_lt

end

end ProverGuest
