module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.ValuesDef
public import ProverX64V3Clmul.Execute.SegWalk.Agree

/-!
# Part of `PopEmpty` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmpty`:
`rep_exists_empty`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverAsm.Runtime

public section

/-- **A table holding a map has an `EMPTY` bucket**: the full and `DELETED` ones are at most the
capacity, below the buckets' count. -/
theorem rep_exists_empty {K V : Type} [DecidableEq K] {hash : K → Nat}
    {g : HashTable.RawTable K V} {mp : K → Option V} (hr : g.Rep hash mp) :
    ∃ e ≤ g.mask, g.ctrl e = HashTable.ctrlEmpty := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hcap := HashTable.RawTable.capOf_lt g.mask
  have hg := hr.growth
  have hit := hr.items
  have e1 : g.count none = ((List.range (g.mask + 1)).filter fun i ↦ decide (g.Full i)).length :=
    rfl
  have e2 : g.count (some HashTable.ctrlDeleted) =
      ((List.range (g.mask + 1)).filter fun i ↦ !decide (g.Full i)).length := by
    show ((List.range (g.mask + 1)).filter fun i ↦ g.ctrl i == HashTable.ctrlDeleted).length = _
    congr 1
    refine List.filter_congr fun i hi ↦ ?_
    have hi' := List.mem_range.1 hi
    simp only [HashTable.RawTable.Full]
    rcases hr.ctrlOk i (by omega) with h | h | h
    · exact absurd h (hno i (by omega))
    · rw [h]; decide
    · have hne : g.ctrl i ≠ HashTable.ctrlDeleted := fun he ↦ by
        have h' : (g.ctrl i).toNat < 0x80 := h
        rw [he] at h'; exact absurd h' (by decide)
      simp [h, hne]
  have hsplit := List.length_eq_length_filter_add (l := List.range (g.mask + 1))
    (fun i ↦ decide (g.Full i))
  rw [List.length_range] at hsplit
  omega

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
