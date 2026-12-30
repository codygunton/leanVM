module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler: the placed write's model

`keccakWriteS_some` (`Keccak/Model.lean`) on a segment's machine, in the code's order:

- the cells (`cells_mapM`): `n = placedCells c` cells `base + j` (`n` is `2` or `3`,
  `placedCells_le`), or `OutOfMemory` at the first past `MAX_CELLS`;
- the prior words (`getRun`, `priorOf`): `observe` of each cell in turn, its word's two low limbs;
- the put (`putRun`): `put_counted` of each cell with `place_value`'s word, in turn;
- `placed_run`: the write is these three.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM cellAt maxCells keccakWriteS keccakWriteE
  placeFillsOf placeValue Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The prior words' reads**: `observe` of each cell in turn, its word, and the machine after
them. -/
def getRun : List Nat → SegMem GPow → List E × SegMem GPow
  | [], s => ([], s)
  | a :: as, s =>
    let r := getRun as (s.observe a).2
    ((s.observe a).1.word :: r.1, r.2)

/-- The prior words: each word's two low limbs. -/
def priorOf (ws : List E) : List (K × K) := ws.map fun w ↦ (w.c0, w.c1)

/-- One `put_counted` of the put: the cell `a`, its word `E.ofLimbs w0 w1 0`. -/
def putStep (s : SegMem GPow) (x : Nat × (K × K)) : SegMem GPow :=
  ((s.put x.1 (E.ofLimbs x.2.1 x.2.2 0)).bump x.1).2

/-- **The put**: `put_counted` of each cell with its word, in turn. -/
def putRun (l : List (Nat × (K × K))) (s : SegMem GPow) : SegMem GPow := l.foldl putStep s

end

public section

/-- A placed write writes `placedCells c` cells: two, three when `2c = 14`. -/
theorem placedCells_le (c : Fin 8) : 2 ≤ placedCells c ∧ placedCells c ≤ 3 := by
  fin_cases c <;> decide

/-- `placedCells c` from the code's `2c`: `(2c + 35) >> 4`. -/
theorem placedCells_eq (c : Fin 8) : placedCells c = (2 * c.val + 35) / 16 := rfl

/-- A placed write's count of cells is `placedCells`. -/
theorem written_some {flags : KeccakFlags} {c : Fin 8} (h : flags.place = some c) :
    flags.written = placedCells c := by
  show flags.toKeccakFlagBits.written = _
  unfold KeccakFlagBits.written
  rw [h]

/-- **The cells** `cell_at(base, j)?` for `j < n`, `base` at most `MAX_CELLS`: `base + j` while
`base + n ≤ MAX_CELLS`, else `OutOfMemory`. -/
theorem cells_mapM {base : Nat} (hb : base ≤ maxCells) (n : Nat) :
    ((List.range n).mapM fun j ↦ cellAt base j : Except Fault (List Nat)) =
      if base + n ≤ maxCells then .ok ((List.range n).map (base + ·)) else .error .outOfMemory := by
  induction n with
  | zero => simp [hb]
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih]
    by_cases h1 : base + n < maxCells
    · simp [show base + n ≤ maxCells by omega, show base + (n + 1) ≤ maxCells by omega,
        Arith.cellAt_ok h1]
    · by_cases h2 : base + n ≤ maxCells
      · simp [h2, show ¬ base + (n + 1) ≤ maxCells by omega, Arith.cellAt_err h1]
      · simp [h2, show ¬ base + (n + 1) ≤ maxCells by omega]

/-- **The prior words' reads** on a segment's machine: `getRun`, never a fault. -/
theorem gets_mapM (outs : List Nat) (s : SegMem GPow) :
    (outs.mapM Machine.getS : MachineM (SegMem GPow) (List E)) s = .ok (getRun outs s) := by
  induction outs generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, MachineM.bind_apply, Machine.getS, get_seg, MachineM.pure_apply,
      ProverAsm.Model.Execute.Except.pure_eq', ProverAsm.Model.Execute.Except.ok_bind', ih, getRun]

/-- **A `forM` of steps that never fault** on a segment's machine: the steps' fold. -/
theorem forM_ok {α : Type} (l : List α) (f : α → MachineM (SegMem GPow) Unit)
    (g : SegMem GPow → α → SegMem GPow) (hf : ∀ x s, f x s = .ok ((), g s x)) (s : SegMem GPow) :
    l.forM f s = .ok ((), l.foldl g s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    show (f x >>= fun _ ↦ l.forM f) s = _
    rw [MachineM.bind_apply, hf]
    exact ih _

/-- **The placed write** on a segment's machine, `base` below `MAX_CELLS`: past `MAX_CELLS`
`OutOfMemory`, else the prior words of the cells `base + j` and the put of `place_value`'s. -/
theorem placed_run {base : Nat} (hb : base < maxCells) {flags : KeccakFlags} (output : KeccakState)
    {c : Fin 8} (h : flags.place = some c) (s : SegMem GPow) :
    keccakWriteS base flags output s =
      if base + placedCells c ≤ maxCells then
        let outs := (List.range (placedCells c)).map (base + ·)
        let p := getRun outs s
        .ok ((), putRun (outs.zip (placeValue (priorOf p.1) output c)) p.2)
      else .error .outOfMemory := by
  rw [keccakWriteS_some output h, ← written_some h]
  simp only [MachineM.bind_apply, MachineM.monadLift_apply, cells_mapM hb.le]
  split
  · simp only [ProverAsm.Model.Execute.Except.ok_bind', written_some h, gets_mapM]
    exact forM_ok _ _ putStep (fun _ _ ↦ rfl) _
  · rfl

/-- **The placed write with the fills its row holds** (`place_value`'s, from the prior words). -/
theorem placedE_run {base : Nat} (hb : base < maxCells) {flags : KeccakFlags}
    (output : KeccakState) {c : Fin 8} (h : flags.place = some c)
    (hle : base + placedCells c ≤ maxCells) (s : SegMem GPow) :
    keccakWriteE base flags output s =
      .ok (placeFillsOf (priorOf (getRun ((List.range (placedCells c)).map (base + ·)) s).1)
          (2 * c.val),
        putRun (((List.range (placedCells c)).map (base + ·)).zip
          (placeValue (priorOf (getRun ((List.range (placedCells c)).map (base + ·)) s).1) output c))
          (getRun ((List.range (placedCells c)).map (base + ·)) s).2) := by
  simp only [keccakWriteE, h]
  rw [← written_some h] at hle ⊢
  simp only [MachineM.bind_apply, MachineM.monadLift_apply, cells_mapM hb.le, hle, ↓reduceIte,
    ProverAsm.Model.Execute.Except.ok_bind', gets_mapM]
  exact congrArg (fun r ↦ Except.bind r _) (forM_ok _ _ putStep (fun _ _ ↦ rfl) _)

/-- `getRun`'s words: one per cell. -/
theorem getRun_length (outs : List Nat) (s : SegMem GPow) :
    (getRun outs s).1.length = outs.length := by
  induction outs generalizing s with
  | nil => rfl
  | cons a as ih => simp [getRun, ih]

/-- `place_value`'s words: one per prior word. -/
theorem placeValue_length (prior : List (K × K)) (output : KeccakState) (c : Fin 8) :
    (placeValue prior output c).length = prior.length := by
  simp [placeValue]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
