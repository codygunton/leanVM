module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Room
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverAsm.Model.Trace.Counts

/-!
# The cells' counts along a handler's steps

A read advances its cell's count and keeps the others (`segCnt_read`), a put none (`segCnt_put`), nor
does `MUL`'s back-solve (`backRun_segCnt`). So the counts the handler's reads return, in order, are
`readCountsN` of the counts before the step (`arith_counts`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open ProverAsm.Model.Execute (Machine)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (cntBump readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Loop (Grow GrowS grow_put)

public section

/-- As many counts as reads. -/
theorem readCountsN_length : ∀ (cs : List Nat) (mc : Nat → Nat),
    (readCountsN cs mc).length = cs.length
  | [], _ => rfl
  | c :: cs, mc => by rw [readCountsN, List.length_cons, List.length_cons, readCountsN_length cs]

/-- **A read's counts**: its cell's one more, the others kept. -/
theorem segCnt_read {T : Type} (s : SegMem T) (c : Nat) :
    segCnt (s.read c).2.2 = cntBump (segCnt s) c := funext fun k ↦ by
  unfold segCnt cntBump
  rw [Reads.slot_count_read]
  split
  · rename_i h; rw [h]
  · rfl

/-- **The count a read returns** is its cell's before it. -/
theorem read_cnt {T : Type} (s : SegMem T) (c : Nat) : (s.read c).2.1 = segCnt s c := by
  unfold segCnt
  rw [← Reads.slot_ensure s c c]
  cases hc : s.own c
  · have h1 : (s.ensure c).own c = false := hc
    rw [ReadK.read_not_own hc]
    simp only [SegMem.slot, h1, Bool.false_eq_true, ↓reduceIte]
  · have h1 : (s.ensure c).own c = true := hc
    rw [ReadK.read_own hc]
    simp only [SegMem.slot, h1, ↓reduceIte]
    rfl

/-- A step that raises no count keeps every count. -/
theorem segCnt_of_grow {T : Type} {s s' : SegMem T} (h : Grow 0 s s') : segCnt s' = segCnt s := funext fun k ↦ by
  have := h k
  unfold segCnt
  rw [SegMem.slot_fst, SegMem.slot_fst]
  omega

/-- **`MUL`'s back-solve keeps the counts.** -/
theorem backRun_segCnt {isXor : Bool} {aa ab ac : Nat} {s s1 : SegMem GPow}
    (h : backRun isXor aa ab ac s = .ok ((), s1)) : segCnt s1 = segCnt s := by
  have hg : GrowS 0 (backRun isXor aa ab ac) := by
    unfold backRun
    repeat' first
      | split
      | dsimp only
      | with_reducible exact GrowS.pure _
      | with_reducible exact GrowS.throw _
      | with_reducible exact GrowS.writtenS _
      | with_reducible exact GrowS.getS _
      | with_reducible exact GrowS.putS _ _
      | with_reducible refine GrowS.bind0 ?_ fun _ ↦ ?_
  exact segCnt_of_grow (hg _ _ _ h)

/-- **The counts of `read aa`, `read ab`, `put_counted(ac, v)`** are the reads' of the three cells
from the counts at the start. -/
theorem arith_counts (s : SegMem GPow) (aa ab ac : Nat) (v : LeanVM.Parameters.E) :
    [(cnts2 s aa ab).1, (cnts2 s aa ab).2, segCnt ((readsOut s aa ab).2.2.put ac v) ac] =
      readCountsN [aa, ab, ac] (segCnt s) := by
  have h : segCnt ((readsOut s aa ab).2.2.put ac v) = cntBump (cntBump (segCnt s) aa) ab := by
    rw [segCnt_of_grow (grow_put _ ac v)]
    simp only [readsOut, segCnt_read]
  simp only [cnts2, h, segCnt_read, readCountsN]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
