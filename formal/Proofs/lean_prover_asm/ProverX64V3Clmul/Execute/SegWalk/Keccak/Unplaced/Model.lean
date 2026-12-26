module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Count
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
public import ProverAsm.Model.Segments.Frame

/-!
# `walk::<Segment>`'s `KECCAK` handler: the unplaced write's model

`keccakWriteS_none` (`Keccak/Model.lean`) is `put_counted` of output cell `j` (`outW`) to
`at(base, j)?` for `j < written`. On a segment's machine:

- `wstep`, `wrun`: one write (`put`, then `bump`), the first `j` writes;
- `unplaced_run`: the write is `wrun … written` while `base + written ≤ MAX_CELLS`, else
  `OutOfMemory` (at the first `j` with `base + j` past it);
- `wrun_own`, `wrun_rows`: the writes keep the own ranges and the rows' counts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM cellAt maxCells keccakWriteS keccakWriteE Fault)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (cntBump readCountsN)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **Output cell `j`'s word**, `j mod 13` of the output's cells in the layout `odd`. -/
def outW (output : KeccakState) (odd : Bool) (j : Nat) : E :=
  cellsOfState output odd ⟨j % 13, Nat.mod_lt _ (by decide)⟩

/-- **One write**: `put_counted(base + j, v j)`, `put` then `bump`. -/
def wstep (base : Nat) (v : Nat → E) (j : Nat) (s : SegMem GPow) : SegMem GPow :=
  ((s.put (base + j) (v j)).bump (base + j)).2

/-- **The machine after the first `j` writes.** -/
def wrun (base : Nat) (v : Nat → E) (s : SegMem GPow) : Nat → SegMem GPow
  | 0 => s
  | j + 1 => wstep base v j (wrun base v s j)

end

public section

variable {base : Nat} {v : Nat → E} {s : SegMem GPow}

theorem wrun_zero : wrun base v s 0 = s := rfl

theorem wrun_succ (j : Nat) : wrun base v s (j + 1) = wstep base v j (wrun base v s j) := rfl

/-- `forM` over `range (n + 1)`: over `range n`, then `n`. -/
theorem forM_range_succ {m : Type → Type} [Monad m] [LawfulMonad m] (f : Nat → m PUnit)
    (n : Nat) : (List.range (n + 1)).forM f = ((List.range n).forM f >>= fun _ ↦ f n) := by
  rw [List.range_succ]
  simp

/-- **The first `n` writes** on a segment's machine, `base` at most `MAX_CELLS`: `wrun … n` while
`base + n ≤ MAX_CELLS`, else `OutOfMemory`. -/
theorem forM_writes (hb : base ≤ maxCells) (n : Nat) :
    ((List.range n).forM (fun j ↦ do
        Machine.putCountedS (← cellAt base j) (v j)) : MachineM (SegMem GPow) Unit) s =
      if base + n ≤ maxCells then .ok ((), wrun base v s n) else .error .outOfMemory := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, hb, ↓reduceIte]
    rfl
  | succ n ih =>
    rw [forM_range_succ, MachineM.bind_apply, ih]
    by_cases h1 : base + n < maxCells
    · simp only [show base + n ≤ maxCells by omega, show base + (n + 1) ≤ maxCells by omega,
        ↓reduceIte, ProverAsm.Model.Execute.Except.ok_bind', MachineM.bind_apply,
        MachineM.monadLift_apply, Arith.cellAt_ok h1]
      rfl
    · by_cases h2 : base + n ≤ maxCells
      · simp only [h2, show ¬ base + (n + 1) ≤ maxCells by omega, ↓reduceIte,
          ProverAsm.Model.Execute.Except.ok_bind', MachineM.bind_apply,
          MachineM.monadLift_apply, Arith.cellAt_err h1]
        rfl
      · simp only [h2, show ¬ base + (n + 1) ≤ maxCells by omega, ↓reduceIte]
        rfl

/-- **The unplaced write** on a segment's machine, `base` at most `MAX_CELLS`: the first `written`
writes of the output's cells, or `OutOfMemory` past `MAX_CELLS`. -/
theorem unplaced_run {flags : KeccakFlags} (output : KeccakState) (h : flags.place = none)
    (hb : base ≤ maxCells) (s : SegMem GPow) :
    keccakWriteS base flags output s =
      if base + flags.written ≤ maxCells then
        .ok ((), wrun base (outW output flags.outOdd) s flags.written)
      else .error .outOfMemory := by
  rw [keccakWriteS_none output h s]
  exact forM_writes (v := outW output flags.outOdd) hb _

/-- The writes keep the own ranges. -/
theorem wrun_own (j : Nat) : (wrun base v s j).seg.own = s.seg.own := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrun_succ, wstep, (SegMem.bump_grows _ _).1, SegMem.put_own, ih]

/-- The writes keep the rows' counts. -/
theorem wrun_rows (j : Nat) : (wrun base v s j).seg.rows = s.seg.rows := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrun_succ, wstep, RowKit.bump_rows, SegMem.put_rows, ih]

/-- Each write bumps `nbump` once. -/
theorem wrun_nbump (j : Nat) : (wrun base v s j).seg.nbump = s.seg.nbump + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrun_succ, wstep, ← RowKit.Bump.sB, RowKit.sB_nbump, SegMem.put_nbump, ih]
    omega

/-- **The counts after `j` writes**: each of the cells `base` to `base + j - 1` once more. -/
theorem wrun_count (j k : Nat) :
    ((wrun base v s j).slot k).1.count =
      (s.slot k).1.count + if base ≤ k ∧ k < base + j then 1 else 0 := by
  induction j with
  | zero => simp only [wrun_zero, Nat.add_zero]; split <;> omega
  | succ j ih =>
    rw [wrun_succ, wstep, RowKit.slot_count_bump, SegMem.put_count, ih]
    split_ifs <;> omega

/-- A write's counts: its cell's one more. -/
theorem segCnt_wstep (j : Nat) :
    segCnt (wstep base v j s) = cntBump (segCnt s) (base + j) := funext fun k ↦ by
  unfold segCnt cntBump wstep
  rw [RowKit.slot_count_bump, SegMem.put_count]
  split
  · rename_i h; rw [h]
  · rfl

/-- **The counts after `j` writes**, as `readCountsN` advances them. -/
theorem segCnt_wrun (j : Nat) :
    segCnt (wrun base v s j) = ((List.range j).map (base + ·)).foldl cntBump (segCnt s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrun_succ, segCnt_wstep, ih, List.range_succ, List.map_append, List.foldl_append]
    rfl

/-- **The write's counts, one more**: the next cell's before its bump. -/
theorem writeCnts_succ (j : Nat) :
    readCountsN ((List.range (j + 1)).map (base + ·)) (segCnt s) =
      readCountsN ((List.range j).map (base + ·)) (segCnt s) ++
        [segCnt (wrun base v s j) (base + j)] := by
  rw [List.range_succ, List.map_append, readCountsN_append, segCnt_wrun]
  rfl

/-- The unplaced write's placed fills are zero. -/
theorem writeE_none {flags : KeccakFlags} {output : KeccakState} (h : flags.place = none)
    {s s' : SegMem GPow} (hS : keccakWriteS base flags output s = .ok ((), s')) :
    keccakWriteE base flags output s = .ok (Vector.replicate 4 0, s') := by
  rw [keccakWriteS_none output h] at hS
  simp only [keccakWriteE, h]
  rw [MachineM.bind_apply, hS]
  rfl

/-- **The next write's cell has room**: after `j` writes and the `put` of cell `base + j`, its
count plus one below `2^32`, from the room at the write's entry. -/
theorem fit_next (hfit : CountsFit 1 s) (j : Nat) (x : E) :
    (((wrun base v s j).put (base + j) x).slot (base + j)).1.count + 1 < 2 ^ 32 := by
  rw [SegMem.put_count, wrun_count]
  have := hfit (base + j)
  simp only [show ¬ (base ≤ base + j ∧ base + j < base + j) by omega, ↓reduceIte, Nat.add_zero]
  exact this

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
