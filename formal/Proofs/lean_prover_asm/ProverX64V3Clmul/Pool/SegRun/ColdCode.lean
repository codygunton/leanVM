module

public import ProverX64V3Clmul.Pool.SegRun.Site
public import ProverX64V3Clmul.Runtime.DispKit.InitCall
public meta import ProverX64V3Clmul.Pool.SegRun.Site
public meta import ProverX64V3Clmul.Runtime.DispKit.InitCall

/-!
# The segments' dispatch through `POOL`'s setup: its code (x86-64)

With two threads or more and no pool, `POOL`'s test (`2024`) takes the edge `2027` to `4380`: the call of `OnceLock<&Pool>::initialize` (back at `4382`),
then the jump to the lock (`2028`).

- `sIc` (`2024`): the test, to the call; `sJc` (`4382`): the jump back;
- `sLB` (`2028`): the lock from after the test, `segLockCold`;
- `segCodeCold`: the site's dispatch code with this lock.
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- `run`'s frame below its saved registers, from `R - 16`. -/
def coldFrame : Nat := 2464

/-- The site's jumps, with the one back from the setup's call. -/
def coldJt : List (Nat × Nat) := (4382, 2028) :: jt

/-- The cuts of the walk from `POOL`'s test to the setup's call: the lock after it. -/
def coldCuts : List Nat := [2028, 2054]

/-- The walks to the setup's call and back from it do not come to 2131. -/
instance fenceCold : FenceAt 2131 code coldJt coldCuts := Execute.SegRun.Top.fence2131On (by heavy_decide)

instance fenceBack : FenceAt 2131 code coldJt [2028] := Execute.SegRun.Top.fence2131On (by heavy_decide)

end

set_option Elab.async false

sym_walk sIc := run code coldJt coldCuts 2024 (onceS coldFrame)
sym_walk sJc := run code coldJt [2028] 4382 (callS coldFrame)
sym_walk sLB := run code jt cuts 2028 lockS

@[expose] public section

/-- The ends of a walk. -/
def ends : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

theorem sIc_run : run code coldJt coldCuts 2024 (onceS coldFrame) = some (ends (run code coldJt coldCuts 2024 (onceS coldFrame))) := by
  rw [sIc]; rfl

theorem sJc_run : run code coldJt [2028] 4382 (callS coldFrame) = some (ends (run code coldJt [2028] 4382 (callS coldFrame))) := by
  rw [sJc]; rfl

/-- `POOL`'s test: the setup's call, or an end that `PoolUninit` refutes. -/
theorem sIc_ok : initOk poolInitLabel [.rbx] 4382 (ends (run code coldJt coldCuts 2024 (onceS coldFrame))) = true := by
  rw [sIc]; decide +kernel

/-- The setup's return: the jump to the lock. -/
theorem sJc_ok : jmpOk 2028 [.rbx] (ends (run code coldJt [2028] 4382 (callS coldFrame))) = true := by
  rw [sJc]; decide +kernel

/-- **The segments' lock from after `POOL`'s test.** -/
def segLockCold : LockCode where
  test := false
  jt := jt
  cuts := cuts
  start := 2028
  opn := 2054
  lo := 16
  ed := 448
  vt := segVt
  nS := .load 0 80 8
  fence := fenceEnd
  off := by decide +kernel
  sPool := 4380
  sGpc := 4390
  sPoison := 5043
  sLock := 4383
  s0 := sLB.S0
  s1 := sLB.S0
  s2 := sLB.S1
  s3 := sLB.S2
  s4 := sLB.S3
  eq := by rw [sLB]; rfl
  out := by decide +kernel
  wrote := by decide +kernel
  low := by decide

/-- **The segments' dispatch code after `POOL`'s setup.** -/
def segCodeCold : PassCode := ⟨segLockCold, segWin, segUnlock, rfl, rfl, rfl, rfl⟩

end

end ProverX64V3Clmul.Pool.SegRun
