module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt

/-!
# The merge's links in `segments::run` (x86-64): the model

From `Mid` the merge takes the segment's links' table and, bucket by bucket, appends each own cell's links
to memory's (`segments.rs:403-407`). After the full buckets `L` memory's links are `linksTo own t L f`, `f`
memory's before:

- `linksTo_nil`, `linksTo_concat`: no bucket yet, and one more;
- `linksTo_all`: every full bucket moved, the model's `linked` (`linked_eq`);
- `linksTo_lt`: every link leads below memory's `used` on the way.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverAsm.Runtime

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Segments (Segment inRange RawTable)

@[expose] public section

/-- The segment's own cells (`Segment::own`). -/
def ownOf (seg : Segment) (k : Nat) : Bool := inRange seg.own.1 k || inRange seg.own.2 k

/-- **Memory's links after the buckets `L`** of the segment's table `t`, `f` before. -/
def linksTo (own : Nat → Bool) (t : RawTable (List Nat)) (L : List Nat) (f : Nat → List Nat)
    (k : Nat) : List Nat :=
  if own k then f k ++ ((L.find? fun i ↦ t.key i == k).map t.val).getD [] else f k

end

public section

variable {own : Nat → Bool} {t : RawTable (List Nat)} {L : List Nat} {f : Nat → List Nat}

theorem linksTo_nil : linksTo own t [] f = f := by
  funext k
  simp [linksTo]

/-- **One more bucket**, its key none of the buckets' before: its list appended to its cell's if the cell is
the segment's own. -/
theorem linksTo_concat {i : Nat} (h : ∀ x ∈ L, t.key x ≠ t.key i) :
    linksTo own t (L ++ [i]) f = fun k ↦ if own (t.key i) = true ∧ k = t.key i then
      linksTo own t L f k ++ t.val i else linksTo own t L f k := by
  funext k
  by_cases hk : k = t.key i
  · subst hk
    have hn : L.find? (fun x ↦ t.key x == t.key i) = none :=
      List.find?_eq_none.mpr fun x hx he ↦ h x hx (beq_iff_eq.mp he)
    unfold linksTo
    rw [List.find?_append, hn]
    cases own (t.key i) <;> simp
  · have hn : [i].find? (fun x ↦ t.key x == k) = none :=
      List.find?_eq_none.mpr fun x hx he ↦ by
        rw [List.mem_singleton] at hx
        subst hx
        exact hk (beq_iff_eq.mp he).symm
    unfold linksTo
    rw [List.find?_append, hn, Option.or_none]
    simp [hk]

/-- **`t`'s full buckets are the entries of `links`**: a map `mp` that holds exactly them, an absent entry read
as empty (`Links.rep_some`, for a table hashbrown holds). -/
@[expose] def EntriesOf (t : RawTable (List Nat)) (links : Nat → List Nat) : Prop :=
  ∃ mp : Nat → Option (List Nat), (∀ k v, mp k = some v ↔
    ∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ t.key i = k ∧ t.val i = v) ∧ ∀ k, (mp k).getD [] = links k

/-- **Every full bucket moved**: each own cell's links appended. -/
theorem linksTo_all {links : Nat → List Nat} (hr : EntriesOf t links)
    (hL : ∀ i, i ∈ L ↔ i ≤ t.mask ∧ (t.ctrl i).toNat < 0x80) :
    linksTo own t L f = fun k ↦ if own k then f k ++ links k else f k := by
  obtain ⟨mp, hrep, hmp⟩ := hr
  funext k
  have e : ((L.find? fun i ↦ t.key i == k).map t.val).getD [] = links k := by
    rw [← hmp k]
    cases hf : L.find? fun i ↦ t.key i == k with
    | some i =>
      obtain ⟨hi, hfull⟩ := (hL i).mp (List.mem_of_find?_eq_some hf)
      have hk : t.key i = k := beq_iff_eq.mp
        (List.find?_some (p := fun i ↦ t.key i == k) hf)
      rw [(hrep k (t.val i)).mpr ⟨i, hi, hfull, hk, rfl⟩]
      rfl
    | none =>
      cases hm : mp k with
      | none => rfl
      | some v =>
        obtain ⟨i, hi, hfull, hk, -⟩ := (hrep k v).mp hm
        exact absurd (beq_iff_eq.mpr hk) (List.find?_eq_none.mp hf i ((hL i).mpr ⟨hi, hfull⟩))
  unfold linksTo
  rw [e]

/-- **The model's memory with the links moved.** -/
theorem linked_eq {T : Type} {m : Mem T} {seg : Segment} (hr : EntriesOf t seg.links)
    (hL : ∀ i, i ∈ L ↔ i ≤ t.mask ∧ (t.ctrl i).toNat < 0x80) :
    linked m seg = { m with links := linksTo (ownOf seg) t L m.links } := by
  rw [linksTo_all hr hL]
  rfl

/-- **Every link leads below `u`** on the way, if memory's and the table's do. -/
theorem linksTo_lt {u : Nat} (hf : ∀ k, ∀ q ∈ f k, q < u) (ht : ∀ i ∈ L, ∀ q ∈ t.val i, q < u) :
    ∀ k, ∀ q ∈ linksTo own t L f k, q < u := fun k q hq ↦ by
  unfold linksTo at hq
  split at hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact hf k q hq
    · cases hx : L.find? fun i ↦ t.key i == k with
      | none =>
        rw [hx] at hq
        simp at hq
      | some i =>
        rw [hx] at hq
        exact ht i (List.mem_of_find?_eq_some hx) q hq
  · exact hf k q hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
