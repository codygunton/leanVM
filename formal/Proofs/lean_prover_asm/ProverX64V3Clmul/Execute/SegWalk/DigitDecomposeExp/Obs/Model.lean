module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Model

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler: the model's outcomes

`digitDecomposeExpM` by the value's cell, its word in `K` and its logarithm, each as the code's
tests decide it, then the rest (`afterN`: the start, the digits' base, the digits' writes):

- `dde_cell_err`: the value's cell past `MAX_CELLS`;
- `dde_inK_err`: the word not in `K`; `dde_noLog`: no logarithm below `2^nbits`;
- `dde_afterN`: the logarithm `n`, then `afterN`;
- `afterN_start`: `afterN` after the start `st` and its machine (`afterSt`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault cellAt bitsBaseS inK maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

@[expose] public section

/-- **After the start `st`**, on the machine `s1`: the digits' base, then the digits' writes. -/
def afterSt (fp : Nat) (dst : Exec.BitsDest) (ndigits digitBits n st : Nat) (s1 : SegMem GPow) :
    Except Fault (SegMem GPow) := do
  let (bb, s2) ← bitsBaseS (M := SegMem GPow) fp dst ndigits s1
  pure (putEachSeg s2 bb (fun j ↦ digit n st digitBits j) ndigits)

/-- **After the logarithm `n`**, on the machine `s`: the start, then `afterSt`. -/
def afterN (fp : Nat) (dst : Exec.BitsDest) (ndigits digitBits start : Nat)
    (startCell : Option Nat) (n : Nat) (s : SegMem GPow) : Except Fault (SegMem GPow) := do
  let (st, s1) ← startOf fp start startCell s
  afterSt fp dst ndigits digitBits n st s1

end

public section

variable {fp value nbits ndigits digitBits start : Nat} {dst : Exec.BitsDest}
  {startCell : Option Nat} {s : SegMem GPow}

/-- **The value's cell past `MAX_CELLS`.** -/
theorem dde_cell_err (h : maxCells ≤ fp + value) :
    digitDecomposeExpM fp value dst nbits ndigits digitBits start startCell s =
      .error .outOfMemory := by
  simp only [digitDecomposeExpM, cellAt_err (show ¬ fp + value < maxCells by omega)]; rfl

/-- **The word not in `K`.** -/
theorem dde_inK_err {f : Fault} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .error f) :
    digitDecomposeExpM fp value dst nbits ndigits digitBits start startCell s = .error f := by
  simp [digitDecomposeExpM, cellAt_ok h, hk]

/-- **No logarithm below `2^nbits`.** -/
theorem dde_noLog {x : K} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .ok x) (hn : Exec.boundedDlog x nbits = none) :
    digitDecomposeExpM fp value dst nbits ndigits digitBits start startCell s =
      .error (.notAGPower x) := by
  simp [digitDecomposeExpM, cellAt_ok h, hk, hn]

/-- **The logarithm `n`**: the rest from the observe's machine. -/
theorem dde_afterN {x : K} {n : Nat} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .ok x) (hn : Exec.boundedDlog x nbits = some n) :
    digitDecomposeExpM fp value dst nbits ndigits digitBits start startCell s =
      afterN fp dst ndigits digitBits start startCell n (s.observe (fp + value)).2 := by
  simp [digitDecomposeExpM, afterN, afterSt, cellAt_ok h, hk, hn]

/-- **`afterN` after the start** `st` and its machine `s1`. -/
theorem afterN_start {n st : Nat} {s1 : SegMem GPow}
    (h : startOf fp start startCell s = .ok (st, s1)) :
    afterN fp dst ndigits digitBits start startCell n s = afterSt fp dst ndigits digitBits n st s1 := by
  simp only [afterN, h]
  rfl

/-- **`afterN` at the start's fault.** -/
theorem afterN_err {n : Nat} {f : Fault} (h : startOf fp start startCell s = .error f) :
    afterN fp dst ndigits digitBits start startCell n s = .error f := by
  simp only [afterN, h]
  rfl

/-- **`afterSt` at the digits' base's fault.** -/
theorem afterSt_err {n st : Nat} {s1 : SegMem GPow} {f : Fault}
    (h : bitsBaseS (M := SegMem GPow) fp dst ndigits s1 = .error f) :
    afterSt fp dst ndigits digitBits n st s1 = .error f := by
  simp only [afterSt, h]
  rfl

/-- **`afterSt` at the digits' base** `bb` and its machine `s2`. -/
theorem afterSt_ok {n st bb : Nat} {s1 s2 : SegMem GPow}
    (h : bitsBaseS (M := SegMem GPow) fp dst ndigits s1 = .ok (bb, s2)) :
    afterSt fp dst ndigits digitBits n st s1 =
      .ok (putEachSeg s2 bb (fun j ↦ digit n st digitBits j) ndigits) := by
  simp only [afterSt, h]
  rfl

/-! ## The start -/

/-- **No start cell**: the start `start`, the machine unchanged. -/
theorem startOf_none : startOf fp start none s = .ok (start, s) := rfl

/-- **The start cell past `MAX_CELLS`.** -/
theorem startOf_cell_err {cs : Nat} (h : maxCells ≤ fp + cs) :
    startOf fp start (some cs) s = .error .outOfMemory := by
  simp only [startOf, cellAt_err (show ¬ fp + cs < maxCells by omega)]; rfl

/-- **The start cell's word not in `K`.** -/
theorem startOf_inK_err {cs : Nat} {f : Fault} (h : fp + cs < maxCells)
    (hk : inK (s.observe (fp + cs)).1.word = .error f) :
    startOf fp start (some cs) s = .error f := by
  simp [startOf, cellAt_ok h, hk]

/-- **The start cell's word with no logarithm below `2^7`.** -/
theorem startOf_noLog {cs : Nat} {x : K} (h : fp + cs < maxCells)
    (hk : inK (s.observe (fp + cs)).1.word = .ok x) (hn : Exec.boundedDlog x 7 = none) :
    startOf fp start (some cs) s = .error (.notAGPower x) := by
  simp [startOf, cellAt_ok h, hk, hn]

/-- **The start cell's logarithm** `st` below `2^7`. -/
theorem startOf_ok {cs : Nat} {x : K} {st : Nat} (h : fp + cs < maxCells)
    (hk : inK (s.observe (fp + cs)).1.word = .ok x) (hn : Exec.boundedDlog x 7 = some st) :
    startOf fp start (some cs) s = .ok (st, (s.observe (fp + cs)).2) := by
  simp [startOf, cellAt_ok h, hk, hn]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp
