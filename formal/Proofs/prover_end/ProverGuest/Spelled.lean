module

public import ProverGuest.Input
public import ProverX64V3Clmul.Shim.SpelledOf
import all Spec.Data.AdviceHints
import ProverAsm.Heavy

/-!
# Areas can spell the aggregation guest's input

**`spelled_guest`**: areas can spell `guestInput s w ρ`, if its witness streams are within the counts of the C input (`StreamsCount`: streams, their names' bytes, entries, values). What `spelled_of_program` asks of the hints, the kernel reads from the
table, function by function (`table_small`): each field is below `2 ^ 32`, and so are the counts.

**Open**: `StreamsCount` for each node in scope. It is a bound on the pushes of an honest node, the openings of its children among them.

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM LeanVM.Prover LeanVM.Prover.Exec LeanVM.Node LeanVM.Guest ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM.Protocol.Compile

/-- The sum of `f` over the hints of a table. -/
def total (f : Hint → Nat) (l : List (Nat × List Hint)) : Nat := (l.map fun e ↦ (e.2.map f).sum).sum

theorem total_flatten (f : Hint → Nat) : ∀ ls : List (List (Nat × List Hint)), total f ls.flatten = (ls.map (total f)).sum
  | [] => rfl
  | l :: ls => by rw [List.flatten_cons, List.map_cons, List.sum_cons, ← total_flatten f ls, total, total, total, List.map_append, List.sum_append]

theorem length_hints {α : Type} (g : Hint → List α) : ∀ l : List (Nat × List Hint), ((hintList l).flatMap (g ·.2)).length = total (fun h ↦ (g h).length) l
  | [] => rfl
  | e :: l => by
    have h : ∀ hs : List Hint, ((hs.map (e.1, ·)).flatMap fun q : Nat × Hint ↦ g q.2).length = (hs.map fun h ↦ (g h).length).sum := fun hs ↦ by
      induction hs with
      | nil => rfl
      | cons h hs ih => rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    have hc : hintList (e :: l) = e.2.map (e.1, ·) ++ hintList l := rfl
    rw [hc, List.flatMap_append, List.length_append, h, length_hints g l]
    rfl

/-- The bytes of the names of a hint. -/
def nameSize (h : Hint) : Nat := ((hintNames h).map (·.utf8ByteSize)).sum

/-- One function's hints: small fields, and at most `2 ^ 16` hints, sizes, names and names' bytes. -/
def smallFn (l : List (Nat × List Hint)) : Bool :=
  l.all (·.2.all smallHint) && Nat.ble (total (fun _ ↦ 1) l) (2 ^ 16) && Nat.ble (total (fun h ↦ (hintArmSizes h).length) l) (2 ^ 16) && Nat.ble (total (fun h ↦ (hintNames h).length) l) (2 ^ 16) &&
    Nat.ble (total nameSize l) (2 ^ 16)

/-- The whole table, function by function. -/
theorem table_small : LeanVM.Guest.Data.adviceFns.all (smallFn ·.2.2) = true := by decide +kernel

theorem table_len : LeanVM.Guest.Data.adviceFns.length ≤ 2 ^ 14 := by decide +kernel

theorem sum_le (b : Nat) : ∀ l : List Nat, (∀ n ∈ l, n ≤ b) → l.sum ≤ l.length * b
  | [], _ => by simp
  | n :: l, h => by
    have := h n (by simp)
    have := sum_le b l fun m hm ↦ h m (by simp [hm])
    rw [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem many_le {f : Hint → Nat} {fs : List (Nat × Nat × List (Nat × List Hint))} (h : ∀ l, smallFn l = true → total f l ≤ 2 ^ 16) (h1 : fs.all (smallFn ·.2.2) = true) (h2 : fs.length ≤ 2 ^ 14) :
    total f (fs.map (·.2.2)).flatten ≤ 2 ^ 30 := by
  rw [total_flatten, List.map_map]
  refine Nat.le_trans (sum_le (2 ^ 16) _ fun n hn ↦ ?_) (by rw [List.length_map]; omega)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
  exact h _ (List.all_eq_true.1 h1 g hg)

/-- A count that is at most `2 ^ 16` in each function is at most `2 ^ 30` in the table. -/
theorem total_le {f : Hint → Nat} (h : ∀ l, smallFn l = true → total f l ≤ 2 ^ 16) : total f LeanVM.Guest.Data.adviceHints ≤ 2 ^ 30 := by
  rw [LeanVM.Guest.Data.adviceHints]
  exact many_le (fs := LeanVM.Guest.Data.adviceFns) h table_small table_len

theorem names_bytes : ∀ ns : List String, (nameBytes ns).length = (ns.map (·.utf8ByteSize)).sum
  | [] => rfl
  | n :: ns => by
    have h : nameBytes (n :: ns) = n.toUTF8.toList ++ nameBytes ns := rfl
    rw [h, List.length_append, names_bytes ns, ProverAsm.Model.Shim.length_toUTF8_toList]
    rfl

theorem names_total (l : List (Nat × List Hint)) : (nameBytes ((hintList l).flatMap (hintNames ·.2))).length = total nameSize l := by
  have h := length_hints (fun h ↦ nameBytes (hintNames h)) l
  have e : (fun h ↦ (nameBytes (hintNames h)).length) = nameSize := funext fun h ↦ names_bytes _
  rw [e] at h
  rw [← h, nameBytes, List.flatMap_assoc]
  rfl

/-- **The guest's table is within the counts of a C input.** -/
theorem guestHints_count : HintsCount LeanVM.Guest.Data.adviceHints := by
  have key : ∀ l, smallFn l = true → total (fun _ ↦ 1) l ≤ 2 ^ 16 ∧ total (fun h ↦ (hintArmSizes h).length) l ≤ 2 ^ 16 ∧ total (fun h ↦ (hintNames h).length) l ≤ 2 ^ 16 ∧ total nameSize l ≤ 2 ^ 16 := fun l h ↦ by
    simp only [smallFn, Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1.1.1.2, Nat.le_of_ble_eq_true h.1.1.2, Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩
  have h1 : (hintList LeanVM.Guest.Data.adviceHints).length = total (fun _ ↦ 1) LeanVM.Guest.Data.adviceHints := by
    have h := length_hints (fun _ ↦ [()]) LeanVM.Guest.Data.adviceHints
    rw [List.length_flatMap] at h
    simpa using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact Nat.lt_of_le_of_lt (total_le fun l h ↦ (key l h).1) (by decide)
  · rw [length_hints]
    exact Nat.lt_of_le_of_lt (total_le fun l h ↦ (key l h).2.1) (by decide)
  · rw [length_hints]
    exact Nat.le_trans (total_le fun l h ↦ (key l h).2.2.1) (by decide)
  · rw [names_total]
    exact Nat.le_trans (total_le fun l h ↦ (key l h).2.2.2) (by decide)

theorem guestHints_small : ∀ e ∈ LeanVM.Guest.Data.adviceHints, ∀ h ∈ e.2, smallHint h = true := fun e he h hh ↦ by
  rw [LeanVM.Guest.Data.adviceHints] at he
  obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  have h1 := List.all_eq_true.1 table_small g hg
  simp only [smallFn, Bool.and_eq_true] at h1
  exact List.all_eq_true.1 (List.all_eq_true.1 h1.1.1.1.1 e he) h hh

theorem frame_small : LeanVM.Guest.Data.adviceMainFrame < 2 ^ 32 := by decide +kernel

public section

/-- **Areas can spell an input with the guest's hints**, within the counts of its witness streams. -/
theorem spelled_guest_of {x : Input} {p : ProverAsm.Model.Shim.Program} (hh : x.adv.hints = LeanVM.Guest.Data.adviceHints) (hf : x.adv.mainFrame = LeanVM.Guest.Data.adviceMainFrame) (hv : ValidInput x) (hP : ProgramOf x p)
    (hs : StreamsCount x.adv.streams) : Spelled x :=
  spelled_of_program hv hP (hf ▸ frame_small) (hh ▸ guestHints_asc) (hh ▸ guestHints_small) (hh ▸ guestHints_count) hs

/-- **Areas can spell the guest's input**, within the counts of its witness streams. -/
theorem spelled_guest {s : NodeStatement} {w : NodeWitness} {ρ : Nat} {p : ProverAsm.Model.Shim.Program} (hv : ValidInput (guestInput s w ρ)) (hP : ProgramOf (guestInput s w ρ) p)
    (hs : StreamsCount (guestInput s w ρ).adv.streams) : Spelled (guestInput s w ρ) :=
  spelled_guest_of rfl rfl hv hP hs

end

end ProverGuest

#guard_axioms ProverGuest.spelled_guest
