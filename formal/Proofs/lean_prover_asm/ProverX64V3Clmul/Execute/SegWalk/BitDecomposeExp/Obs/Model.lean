module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase
public import ProverAsm.Model.Execute.Dlog
public import ProverAsm.Model.Hints.Equiv
import Mathlib.Tactic.NormNum

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler: the model's outcomes

`bitDecomposeExpM` by the value's cell, the word in `K`, its logarithm and the bits' base, each as
the code's tests decide it:

- `bde_cell_err`: the value's cell past `MAX_CELLS`;
- `inK_ok`, `inK_err`; `bde_inK_err`: the word not in `K`;
- `bde_noLog`: no logarithm below `2^nbits`;
- `bde_ok`, `bde_err`: the bits' base `bb` and the machine `s1`, the loop's writes from there; or
  its fault;
- `dlog_eq`, `dlog_lt`: `bounded_dlog`'s logarithm is the statement's, below `2^128`, for
  `nbits < 81`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault cellAt bitsBaseS inK maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

public section

variable {fp value nbits : Nat} {bits : Exec.BitsDest} {s : SegMem GPow}

/-- **The value's cell past `MAX_CELLS`.** -/
theorem bde_cell_err (h : maxCells ≤ fp + value) :
    bitDecomposeExpM fp value bits nbits s = .error .outOfMemory := by
  simp only [bitDecomposeExpM, cellAt_err (show ¬ fp + value < maxCells by omega)]; rfl

theorem inK_ok {v : E} (h : v.c1 = 0 ∧ v.c2 = 0) : inK v = .ok v.c0 := by
  unfold inK
  split
  · rfl
  · contradiction

theorem inK_err {v : E} (h : ¬ (v.c1 = 0 ∧ v.c2 = 0)) : inK v = .error (.notInK v) := by
  unfold inK
  split
  · contradiction
  · rfl

/-- **The word not in `K`.** -/
theorem bde_inK_err {f : Fault} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .error f) :
    bitDecomposeExpM fp value bits nbits s = .error f := by
  simp [bitDecomposeExpM, cellAt_ok h, hk]

/-- **No logarithm below `2^nbits`.** -/
theorem bde_noLog {x : K} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .ok x) (hn : Exec.boundedDlog x nbits = none) :
    bitDecomposeExpM fp value bits nbits s = .error (.notAGPower x) := by
  simp [bitDecomposeExpM, cellAt_ok h, hk, hn]

/-- **The bits' base and the machine after it**: the loop's writes of the logarithm's bits. -/
theorem bde_ok {x : K} {n bb : Nat} {s1 : SegMem GPow} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .ok x) (hn : Exec.boundedDlog x nbits = some n)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .ok (bb, s1)) :
    bitDecomposeExpM fp value bits nbits s = .ok (putEachSeg s1 bb (Body.bitF n) nbits) := by
  simp [bitDecomposeExpM, cellAt_ok h, hk, hn, hb]
  congr 1
  funext j
  simp [Body.bitF, Nat.and_one_is_mod]

/-- **The bits' base's fault.** -/
theorem bde_err {x : K} {n : Nat} {f : Fault} (h : fp + value < maxCells)
    (hk : inK (s.observe (fp + value)).1.word = .ok x) (hn : Exec.boundedDlog x nbits = some n)
    (hb : bitsBaseS (M := SegMem GPow) fp bits nbits (s.observe (fp + value)).2 = .error f) :
    bitDecomposeExpM fp value bits nbits s = .error f := by
  simp [bitDecomposeExpM, cellAt_ok h, hk, hn, hb]

/-- **`bounded_dlog` is the statement's `boundedDlog`**, for `nbits < 81`. -/
theorem dlog_eq (x : K) (hn : nbits < 81) :
    ProverAsm.Model.Hints.boundedDlog x nbits = Exec.boundedDlog x nbits :=
  ProverAsm.Model.Hints.boundedDlog_eq x hn

/-- `bounded_dlog`'s logarithm is below `2^128`, for `nbits < 81`. -/
theorem dlog_lt {x : K} {nv : Nat} (hn : nbits < 81) (h : Exec.boundedDlog x nbits = some nv) :
    nv < 2 ^ 128 := by
  have hs := (ProverAsm.Model.Execute.boundedDlog_sound h).2
  have hle : 2 ^ 17 * (0 + if 17 < nbits then 2 ^ (nbits - 17) else 1) ≤ 2 ^ 128 := by
    split
    · rw [zero_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    · norm_num
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp
