module

public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `walk::<Segment>`'s witness handlers: the model's steps

`runHintS` of `RHint.witnessStack _ base len` and `RHint.witnessHeap _ ptr lo len` on a segment's
machine: the run of `len` cells from `fp + base` (from the heap base of the pointer at
`fp + ptr`, plus `lo`), `OutOfMemory` past `MAX_CELLS`; the stream's next entry (`popStream`);
each value `put` to its cell in order (`putRunSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Witness

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Machine runHintS cellAt runAt maxCells Fault Run RHint popStream
  heapBaseS putRunS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The values `vs` put, in order, to the cells from `b` on a segment's machine. -/
def putRunSeg (s : SegMem GPow) (b : Nat) (vs : List E) : SegMem GPow :=
  vs.zipIdx.foldl (fun s p ↦ s.put (b + p.2) p.1) s

end

public section

/-- `putRunS` over a segment: the puts never fault (`Segment`'s `put` gives up on a conflict). -/
theorem putRunS_seg (b : Nat) (vs : List E) (s : SegMem GPow) :
    putRunS (M := SegMem GPow) b vs s = .ok ((), putRunSeg s b vs) := by
  unfold putRunS putRunSeg
  generalize vs.zipIdx = l
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    simp only [List.forM_cons, List.foldl_cons]
    exact ih _

/-- **The model's `WitnessStack`** on a segment's machine. -/
theorem witnessStack_step (r : Run) (nm : String) (base len sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.witnessStack nm base len) sid s =
      match runAt r.fp base len with
      | .error e => .error e
      | .ok b => match popStream r.streams sid len with
        | .error e => .error e
        | .ok (vs, st) => .ok ({ r with streams := st }, putRunSeg s b vs) := by
  simp only [runHintS]
  cases runAt r.fp base len with
  | error e => rfl
  | ok b =>
    cases popStream r.streams sid len with
    | error e => rfl
    | ok p =>
      obtain ⟨vs, st⟩ := p
      show (putRunS (M := SegMem GPow) b vs >>= fun _ ↦ pure _) s = _
      simp only [bind, StateT.bind, putRunS_seg]
      rfl

/-- **The model's `WitnessHeap`** on a segment's machine. -/
theorem witnessHeap_step (r : Run) (nm : String) (ptr lo len sid : Nat) (s : SegMem GPow) :
    runHintS (M := SegMem GPow) r (.witnessHeap nm ptr lo len) sid s =
      match cellAt r.fp ptr with
      | .error e => .error e
      | .ok c => match heapBaseS (M := SegMem GPow) c s with
        | .error e => .error e
        | .ok (h, s1) => match runAt h lo len with
          | .error e => .error e
          | .ok b => match popStream r.streams sid len with
            | .error e => .error e
            | .ok (vs, st) => .ok ({ r with streams := st }, putRunSeg s1 b vs) := by
  simp only [runHintS]
  cases cellAt r.fp ptr with
  | error e => rfl
  | ok c =>
    show (heapBaseS (M := SegMem GPow) c >>= fun h ↦ _) s = _
    simp only [bind, StateT.bind]
    cases heapBaseS (M := SegMem GPow) c s with
    | error e => rfl
    | ok q =>
      obtain ⟨h, s1⟩ := q
      cases runAt h lo len with
      | error e => rfl
      | ok b =>
        cases popStream r.streams sid len with
        | error e => rfl
        | ok p =>
          obtain ⟨vs, st⟩ := p
          show (putRunS (M := SegMem GPow) b vs >>= fun _ ↦ pure _) s1 = _
          simp only [bind, StateT.bind, putRunS_seg]
          rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Witness
