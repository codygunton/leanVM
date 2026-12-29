module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAtPart
public import ProverAsm.Model.Segments.E3
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailModel

/-!
# `merge`'s counts in `segments::run` (x86-64): the model in any order

The code makes the counts serial bucket by bucket (`segments.rs:429-436`), the model cell by cell in the
order the segment first touched them (`Segment.overlayKeys`). `putCount` on two cells commutes and on one
cell twice is once, so a cell put ahead changes nothing of the merge's end (`mergeEnd_put`), and once every
cell is put the fold does nothing (`mergeEnd_done`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Mem Cell Run)
open ProverAsm.Model.Segments (Over Segment Prediction Arg putCount putCountN putCount_of_none
  putCount_of_some)

@[expose] public section

/-- Cell `c` covered, its count and the counts' maximum set to `x`. -/
def bumpTo {G : Type} (m : Mem G) (c x : Nat) : Mem G where
  cells i := if i = c then { m.cells c with count := x } else m.cells i
  pages := if m.used ≤ c then max m.pages (c / ProverAsm.Model.Execute.page + 1) else m.pages
  used := max m.used (c + 1)
  counts := max m.counts x
  links := m.links
  unwrittenReads := m.unwrittenReads
  g := m.g

end

public section

section
variable {G : Type} {skip : Nat → Bool} {ov : Nat → Option Over} {m : Mem G}

/-- **A count put**: the cell covered, its count and the maximum raised. -/
theorem putCount_some {c n : Nat} (h : putCountN skip ov c = some n) (m : Mem G) :
    putCount skip ov m c = bumpTo m c n := by
  rw [putCount_of_some skip ov h]
  unfold Mem.ensure bumpTo
  by_cases hu : m.used ≤ c
  · simp only [hu, ↓reduceIte, Mem.grow, Mem.reserve, Mem.setCell, Mem.mk.injEq, true_and, and_true]
    omega
  · simp only [hu, ↓reduceIte, Mem.setCell, Mem.mk.injEq, true_and, and_true]
    omega

theorem bumpTo_comm (m : Mem G) {a b : Nat} (hab : a ≠ b) (x y : Nat) :
    bumpTo (bumpTo m a x) b y = bumpTo (bumpTo m b y) a x := by
  have h1 : a ≤ b → a / ProverAsm.Model.Execute.page ≤ b / ProverAsm.Model.Execute.page := fun h ↦
    Nat.div_le_div_right h
  have h2 : b ≤ a → b / ProverAsm.Model.Execute.page ≤ a / ProverAsm.Model.Execute.page := fun h ↦
    Nat.div_le_div_right h
  generalize hA : a / ProverAsm.Model.Execute.page = A at h1 h2
  generalize hB : b / ProverAsm.Model.Execute.page = B at h1 h2
  unfold bumpTo
  simp only [hA, hB, Mem.mk.injEq, and_true]
  refine ⟨funext fun i ↦ ?_, ?_, by omega, by omega⟩
  · by_cases hia : i = a
    · subst hia
      simp [hab]
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib]
  · split <;> split <;> split <;> split <;> omega

theorem bumpTo_idem (m : Mem G) (a x : Nat) : bumpTo (bumpTo m a x) a x = bumpTo m a x := by
  unfold bumpTo
  have h : ¬ max m.used (a + 1) ≤ a := by omega
  simp only [h, ↓reduceIte, Mem.mk.injEq, true_and, and_true]
  refine ⟨funext fun i ↦ ?_, by omega, by omega⟩
  by_cases hi : i = a <;> simp [hi]

theorem putCount_comm (m : Mem G) (a b : Nat) :
    putCount skip ov (putCount skip ov m a) b = putCount skip ov (putCount skip ov m b) a := by
  by_cases hab : a = b
  · rw [hab]
  rcases ha : putCountN skip ov a with _ | x
  · rw [putCount_of_none skip ov ha, putCount_of_none skip ov ha]
  rcases hb : putCountN skip ov b with _ | y
  · rw [putCount_of_none skip ov hb, putCount_of_none skip ov hb]
  rw [putCount_some ha, putCount_some hb, putCount_some hb, putCount_some ha]
  exact bumpTo_comm m hab x y

theorem putCount_idem (m : Mem G) (a : Nat) :
    putCount skip ov (putCount skip ov m a) a = putCount skip ov m a := by
  rcases ha : putCountN skip ov a with _ | x
  · rw [putCount_of_none skip ov ha, putCount_of_none skip ov ha]
  · rw [putCount_some ha, putCount_some ha]
    exact bumpTo_idem m a x

/-- `Mem::grow` to the cell before its count is put changes nothing after. -/
theorem putCount_grow {k n : Nat} (h : putCountN skip ov k = some n) (hu : m.used ≤ k) :
    putCount skip ov (m.grow k) k = putCount skip ov m k := by
  rw [putCount_some h, putCount_some h]
  have h1 : (m.grow k).used = k + 1 := rfl
  have h2 : (if (m.grow k).used ≤ k then max (m.grow k).pages (k / ProverAsm.Model.Execute.page + 1)
      else (m.grow k).pages) =
        if m.used ≤ k then max m.pages (k / ProverAsm.Model.Execute.page + 1) else m.pages := by
    rw [ite_eq_right (by rw [h1]; omega), ite_eq_left hu]
    rfl
  have h3 : max (m.grow k).used (k + 1) = max m.used (k + 1) := by
    rw [h1]
    omega
  unfold bumpTo
  rw [h2, h3]
  rfl

/-- A cell already put stays so when another is. -/
theorem putCount_keep {a : Nat} (h : putCount skip ov m a = m) (b : Nat) :
    putCount skip ov (putCount skip ov m b) a = putCount skip ov m b := by
  rw [putCount_comm, h]

/-- A cell of the list put ahead of the fold changes nothing. -/
theorem foldl_put {a : Nat} : ∀ {K : List Nat} (m : Mem G), a ∈ K →
    K.foldl (putCount skip ov) (putCount skip ov m a) = K.foldl (putCount skip ov) m
  | [], _, h => absurd h List.not_mem_nil
  | b :: K, m, h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hab : a = b
    · rw [hab, putCount_idem]
    · rw [putCount_comm]
      exact foldl_put _ ((List.mem_cons.mp h).resolve_left hab)

/-- Every cell of the list put: the fold does nothing. -/
theorem foldl_done : ∀ {K : List Nat}, (∀ a ∈ K, putCount skip ov m a = m) →
    K.foldl (putCount skip ov) m = m
  | [], _ => rfl
  | b :: K, h => by
    rw [List.foldl_cons, h b List.mem_cons_self]
    exact foldl_done fun a ha ↦ h a (List.mem_cons_of_mem _ ha)

end

section
variable {T : Type} {m : Mem T} {run : Run} {ks : Array KeccakState} {seg : Segment}
  {p : Prediction Arg} {b : Nat} {last : Bool}

/-- **A cell's count put ahead** changes nothing of the merge's end. -/
theorem mergeEnd_put {k : Nat} (h : k ∈ seg.overlayKeys) :
    mergeEnd (putCount (skipOf seg last) seg.overlay m k) run ks seg p b last =
      mergeEnd m run ks seg p b last := by
  unfold mergeEnd
  rw [foldl_put m h]

/-- **Every cell's count put**: the merge's end is the counts' maximum with the segment's, and the run at the
stop. -/
theorem mergeEnd_done
    (h : ∀ k ∈ seg.overlayKeys, putCount (skipOf seg last) seg.overlay m k = m) :
    mergeEnd m run ks seg p b last = ({ m with counts := max m.counts seg.counts },
      { run with
        fp := (p.start b).fp
        nextFree := (p.start b).nextFree
        streams := run.streams.mapIdx fun i st ↦
          match (p.start b).cursors[i]? with
          | some n => { st with next := n }
          | none => st }, ks) := by
  unfold mergeEnd
  rw [foldl_done h]
  rfl

end

section
open ProverAsm.Model.Segments (SegMachine mergeAll)
variable {S E A G : Type} {M : SegMachine S E A G} {p : Prediction A} {bs : List Nat} {segs : Nat}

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

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
