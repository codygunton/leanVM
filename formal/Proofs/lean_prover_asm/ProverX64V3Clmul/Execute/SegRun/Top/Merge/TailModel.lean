module

public import ProverAsm.Model.Segments.Model

/-!
# `merge`'s end in `segments::run`: the model's merges, one more

`mergeAll` over the first `j` outputs, then output `j`'s merge: the merges of the first `j + 1`
(`mergeAll_take_succ`), or, if output `j`'s merge failed, the dispatch's (`mergeAll_none`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverAsm.Model.Segments (SegMachine Prediction mergeAll)

public section

variable {S E A G : Type} {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {segs : Nat}

/-- **`mergeAll` of two lists in turn.** -/
theorem mergeAll_append : ∀ (c : Nat) (s : S) (l1 l2 : List G),
    mergeAll M p bs segs c s (l1 ++ l2) =
      (mergeAll M p bs segs c s l1).bind fun w ↦ mergeAll M p bs segs (c + l1.length) w l2
  | c, s, [], l2 => by simp [mergeAll]
  | c, s, g :: l1, l2 => by
    simp only [List.cons_append, mergeAll, Option.bind_assoc, List.length_cons]
    congr 1
    funext s'
    rw [mergeAll_append (c + 1) s' l1 l2, Nat.add_assoc, Nat.add_comm 1 l1.length]

/-- **The first `j + 1` merged**: the first `j` to `w`, then output `j`'s merge. -/
theorem mergeAll_take_succ {s w w' : S} {gs : List G} {j : Nat} {g : G}
    (hw : mergeAll M p bs segs 0 s (gs.take j) = some w) (hg : gs[j]? = some g)
    (hm : M.merge w g p (bs.getD (j + 1) 0) (Nat.beq (j + 1) segs) = some w') :
    mergeAll M p bs segs 0 s (gs.take (j + 1)) = some w' := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hg).1
  have hlen : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  rw [List.take_add_one, hg, Option.toList_some, mergeAll_append, hw, Option.bind_some, hlen,
    Nat.zero_add]
  simp only [mergeAll, hm, Option.bind_some]

/-- **The dispatch's merges failed** when output `j`'s did, the first `j` merged to `w`. -/
theorem mergeAll_none {s w : S} {gs : List G} {j : Nat} {g : G}
    (hw : mergeAll M p bs segs 0 s (gs.take j) = some w) (hg : gs[j]? = some g)
    (hm : M.merge w g p (bs.getD (j + 1) 0) (Nat.beq (j + 1) segs) = none) :
    mergeAll M p bs segs 0 s gs = none := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hg).1
  have hlen : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  rw [← List.take_append_drop j gs, mergeAll_append, hw, Option.bind_some, hlen, Nat.zero_add,
    List.drop_eq_getElem_cons hj, (List.getElem?_eq_some_iff.mp hg).2]
  simp only [mergeAll, hm, Option.bind_none]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
