module

public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Model

/-!
# `walk::<Segment>`'s `WindowsExp` handler: the model's outcomes

`windowsExpM` by the value's cell and the bits' base, as the code's tests decide them:

- `we_cell_err`: the value's cell past `MAX_CELLS`;
- `we_bits_err`, `we_ok`: the bits' base's fault; else the loop's writes of `g^window` from
  `bb + pos`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellAt_ok cellAt_err)

public section

variable {fp value pos start width count : Nat} {dest : Exec.BitsDest} {s : SegMem GPow}

/-- **The value's cell past `MAX_CELLS`.** -/
theorem we_cell_err (h : maxCells ≤ fp + value) :
    windowsExpM fp value dest pos start width count s = .error .outOfMemory := by
  simp only [windowsExpM, cellAt_err (show ¬ fp + value < maxCells by omega)]; rfl

/-- **The bits' base's fault.** -/
theorem we_bits_err {f : Fault} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp dest (min (pos + count) (2 ^ 32 - 1))
      (s.observe (fp + value)).2 = .error f) :
    windowsExpM fp value dest pos start width count s = .error f := by
  rw [show (2 ^ 32 - 1 : Nat) = 4294967295 from rfl] at hb
  simp [windowsExpM, cellAt_ok h, hb, Except.bind]

/-- **The bits' base `bb` and the machine `s1` after it**: the loop's writes of `g^window` from
`bb + pos`. -/
theorem we_ok {bb : Nat} {s1 : SegMem GPow} (h : fp + value < maxCells)
    (hb : bitsBaseS (M := SegMem GPow) fp dest (min (pos + count) (2 ^ 32 - 1))
      (s.observe (fp + value)).2 = .ok (bb, s1)) :
    windowsExpM fp value dest pos start width count s =
      .ok (putEachSeg s1 (bb + pos)
        (fun i ↦ ofK (g ^ ProverAsm.Model.Execute.window (s.observe (fp + value)).1.word start width i))
        count) := by
  rw [show (2 ^ 32 - 1 : Nat) = 4294967295 from rfl] at hb
  simp [windowsExpM, cellAt_ok h, hb, Except.bind]

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp
