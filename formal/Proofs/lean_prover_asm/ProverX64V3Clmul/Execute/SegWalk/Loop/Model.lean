module

public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.GPowTable

/-!
# `walk::<Segment>`'s model, as the loop's pieces meet it

The machine code runs `segInterp`'s loop (`Walk`) a pass at a time: the head's tests, the hints
at the pc one by one, the g-power cover and the bytecode count, the op. These lemmas cut the
model the same way, on the segment's machine `SegMem` and the run (`walk::<Mem>`'s
`WalkMem/Model.lean` cut `walk` on `Mem`).

- `hintsUpTo`: the machine and the run after a list's first `i` hints.
- `opFrom`: the state the op runs from: the g-power cover (`gGrow`) and the bytecode count.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverAsm.Model.Execute
open ProverAsm.Model.Segments (SegMem)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A hint list's step on the machine: `runHintS`. -/
def hintStepS (r : Run) (x : RHint × Nat) : MachineM (SegMem GPow) Run := runHintS r x.1 x.2

/-- **The machine and the run after a list's first `i` hints**, from `(r, s)`. -/
def hintsUpTo (hs : List (RHint × Nat)) (i : Nat) (r : Run) (s : SegMem GPow) :
    Except Fault (Run × SegMem GPow) :=
  (hs.take i).foldlM hintStepS r s

theorem hintsUpTo_zero (hs : List (RHint × Nat)) (r : Run) (s : SegMem GPow) :
    hintsUpTo hs 0 r s = .ok (r, s) := rfl

theorem foldlM_append_apply (l1 l2 : List (RHint × Nat)) (r : Run) (s : SegMem GPow) :
    (l1 ++ l2).foldlM hintStepS r s =
      ((l1.foldlM hintStepS r s).bind fun p ↦ l2.foldlM hintStepS p.1 p.2) := by
  rw [List.foldlM_append, MachineM.bind_apply]

/-- **One more hint.** -/
theorem hintsUpTo_succ {hs : List (RHint × Nat)} {i : Nat} (hi : i < hs.length) {r r1 : Run}
    {s s1 : SegMem GPow} (h : hintsUpTo hs i r s = .ok (r1, s1)) :
    hintsUpTo hs (i + 1) r s = runHintS r1 hs[i].1 hs[i].2 s1 := by
  unfold hintsUpTo at h ⊢
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, foldlM_append_apply, h]
  show (List.foldlM hintStepS r1 [hs[i]] s1) = _
  simp only [List.foldlM_cons, List.foldlM_nil, MachineM.bind_apply]
  show (hintStepS r1 hs[i] s1).bind (fun p ↦ (pure p.1 : MachineM (SegMem GPow) Run) p.2) =
    hintStepS r1 hs[i] s1
  generalize hintStepS r1 hs[i] s1 = x
  cases x <;> rfl

theorem hintsUpTo_all (hs : List (RHint × Nat)) (r : Run) (s : SegMem GPow) :
    hintsUpTo hs hs.length r s = hs.foldlM hintStepS r s := by
  simp [hintsUpTo]

/-- **A failed hint fails the list.** -/
theorem hints_error {hs : List (RHint × Nat)} {i : Nat} (hi : i < hs.length) {r r1 : Run}
    {s s1 : SegMem GPow} (h : hintsUpTo hs i r s = .ok (r1, s1)) {f : Fault}
    (hf : runHintS r1 hs[i].1 hs[i].2 s1 = .error f) :
    hs.foldlM hintStepS r s = .error f := by
  have h1 := hintsUpTo_succ hi h
  rw [hf] at h1
  rw [← List.take_append_drop (i + 1) hs, foldlM_append_apply]
  unfold hintsUpTo at h1
  rw [h1]
  rfl

/-- **The state the op runs from**: past the hints, the g-power cover (`gGrow`, which gives up
past the table) and the bytecode count at `pc`. -/
def opFrom (s1 : SegMem GPow) (r1 : Run) : SegMem GPow × Run :=
  (s1.gGrow (max (r1.pc + 2) r1.fp),
    { r1 with bytecodeCount := fun i ↦ if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i })

end

end ProverX64V3Clmul.Execute.SegWalk.Loop

namespace ProverX64V3Clmul.Execute.SegWalk

open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The counts fit**: every cell's count (`(s.slot k).1`, its own or its overlay cell) is at
least `j` below `2^32`, so `j` more bumps do not wrap the code's `u32`. -/
def CountsFit {T : Type} (j : Nat) (s : SegMem T) : Prop := ∀ k, (s.slot k).1.count + j < 2 ^ 32

end

end ProverX64V3Clmul.Execute.SegWalk
