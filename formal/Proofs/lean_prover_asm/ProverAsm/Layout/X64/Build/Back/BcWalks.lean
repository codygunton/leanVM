module

public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Layout.X64.Build.Back.DivWalk
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.Back.BcCuts
public meta import ProverAsm.Layout.X64.Build.T.Kit
public meta import ProverAsm.Layout.X64.Build.Back.DivWalk

/-!
# The bytecode counters (S5 and D5), 2382 to 2581 (x86-64): the walks
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.S3
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- The window's length, `32` times the threads. -/
def lenL : Sym := .load 23 72 8
def thr32 : Sym := .bin .shl .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 5)

/-- `⌈n / d⌉` from a `div`'s quotient and remainder. -/
def ceilS : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 278) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 279) (.lit 1)) (.lit 1)
    (.lit 0))

/-- The larger of `64` and the share of a task. -/
def shareS : Sym := .ite (.not (.cmp .ult .W64 ceilS (.lit 65))) ceilS (.lit 64)

/-- The larger of `1` and the length. -/
def len1S : Sym := .bin .add .W64 lenL (.ite (.cmp .ult .W64 lenL (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's slots. -/
def chunkS : Sym := .ite (.not (.cmp .ult .W64 len1S shareS)) shareS len1S

/-- To the chunk's choice (2421). -/
def chkC (_s : Bool) (lf : Leaf) : Bool :=
  oldTo 274 c2382 tgt5 lf && lf.stop == .at 2421 && (σB { B := c2421 } lf.S).lookup 274 == some
      (.load 23 64 8) &&
    (σB { B := c2421 } lf.S).lookup 275 == some lenL && (σB { B := c2421 } lf.S).lookup 276 == some chunkS

/-- To the task count (2447). -/
def chkT (s : Bool) (lf : Leaf) : Bool :=
  oldTo 277 c2421 tgt5 lf && lf.stop == .at 2447 &&
    (σB { B := c2447 } lf.S).lookup 277 == some (if s then .un .trunc .W32 (.var 278) else .var 278)

/-- Two tasks or more; one thread; the window is empty. -/
def fewT : SBool := .cmp .ult .W64 (.var 277) (.lit 2)
def oneT : SBool := .or (.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1))
    (.cmp .eq .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1))
def someW : SBool := .or (.cmp .ult .W64 (.var 276) sumS) (.cmp .eq .W64 (.var 276) sumS)

/-- To the publication, to the inline loop's first task, or to the end. -/
def chkP5 (lf : Leaf) : Bool :=
  oldTo 280 c2447 tgt5 lf && ((lf.stop == .at 2468 && lf.conds.contains (fewT, false) && lf.conds.contains
      (oneT, false)) ||
    (lf.stop == .at 2581 && lf.conds.contains (someW, false)) ||
    (lf.stop == .at 2693 && lf.conds.contains (someW, true) && [280, 281, 282].all fun j ↦
    (σB { B := c2693 } lf.S).lookup j == some (.lit 0)))

/-- The next task's registers. -/
def nextT (lf : Leaf) : Bool :=
  (σB { B := c2693 } lf.S).lookup 280 == some (.bin .add .W64 (.var 280) (.lit 1)) &&
    (σB { B := c2693 } lf.S).lookup 281 == some (.bin .sub .W64 (.var 281) (.lit 1)) &&
    (σB { B := c2693 } lf.S).lookup 282 == some (.bin .add .W64 (.lit 8) (.var 282))

/-- The last task. -/
def lastT : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 280) (.lit 1)) (.var 277)

/-- The task is past the last one, as the `div` says; the chunk has no slot. -/
def pastT : SBool := .not (.cmp .ult .W64 (.var 280) ceilS)
def noneT : SBool := .cmp .eq .W64 (.var 275) (.bin .mul .W64 (.var 276) (.var 280))

/-- The slots from the chunk's first on. -/
def restS : Sym := .bin .add .W64 (.bin .mul .W64 (.var 276) (.var 281)) (.var 275)

/-- From a task's head: to its slots, or an exit that the task's bound excludes. -/
def chkH (_s : Bool) (lf : Leaf) : Bool :=
  lf.conds.contains (pastT, true) || lf.conds.contains (noneT, true) || (oldTo 283 c2693 tgt5 lf && lf.stop
      == .at 2743 &&
    (σB { B := c2743 } lf.S).lookup 283 == some (.bin .add .W64 (.var 274) (.bin .mul .W64 (.var 276) (.var 282))) &&
    (σB { B := c2743 } lf.S).lookup 284 == some (.bin .shl .W64 (.ite (.cmp .ult .W64 (.var 276) restS) (.var 276)
    restS) (.lit 3)) &&
    (σB { B := c2743 } lf.S).lookup 285 == some (.bin .mul .W64 (.var 276) (.var 280)) &&
    (σB { B := c2743 } lf.S).lookup 287 == some (.load 1 264 8))

/-- To the first slot. -/
def chk0 (lf : Leaf) : Bool :=
  lf.stop == .at 2745 && writesWithin lf.S limF && (pB (σB { B := c2745 } lf.S) [] c2743 c2745 == 24) &&
      (σB { B := c2745 } lf.S).all
    (fun q ↦ decide (286 ≤ q.1)) &&
    (σB { B := c2745 } lf.S).lookup 286 == some (.lit 0) && [287, 288, 289, 290].all (sameG (σB { B := c2745 } lf.S))

/-- The chunk is 0, before the last `div`; the slot is past `bytecode_count`; its count is past `g_powers`. -/
def noChunk : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 276) (.var 276)) (.lit 0)
def pastC : SBool := .not (.cmp .ult .W64 (.var 285) (.var 287))
def overC : SBool := .or (.cmp .ult .W64 (.var 26) (.load 24 0 4)) (.cmp .eq .W64 (.var 26) (.load 24 0 4))

/-- A slot's write, or an exit that the slot's bound or its count's excludes. -/
def chkL (lf : Leaf) : Bool :=
  lf.conds.contains (pastC, true) || lf.conds.contains (overC, true) || (oldTo 288 c2745 tgt5 lf && lf.stop == .at 2756
      && writesWithin lf.S lim5 && lf.S.mem ==
      [⟨26, 0, 8, .load 25 0 8⟩])

/-- The chunk's last slot is written. -/
def moreS : SBool := .not (.cmp .eq .W64 (.var 284) (.bin .add .W64 (.lit 8) (.var 286)))

/-- After a slot: the next one, the next task, or the end. -/
def chkN5 (lf : Leaf) : Bool :=
  (lf.stop == .at 2745 && lf.conds.contains (moreS, true) && writesWithin lf.S limF && (pB (σB { B := c2745 } lf.S) []
      c2756 c2745 == 24) &&
    (σB { B := c2745 } lf.S).all (fun q ↦ decide (285 ≤ q.1)) && (σB { B := c2745 } lf.S).lookup 285 == some
    (.bin .add .W64 (.var 285) (.lit 1)) &&
    (σB { B := c2745 } lf.S).lookup 286 == some (.bin .add .W64 (.lit 8) (.var 286)) && [287, 288, 289, 290].all
    (sameG (σB { B := c2745 } lf.S))) ||
  (oldTo 280 c2756 tgt5 lf && lf.conds.contains (moreS, false) &&
      ((lf.stop == .at 2581 && lf.conds.contains (lastT, true)) ||
    (lf.stop == .at 2693 && lf.conds.contains (lastT, false) && nextT lf)))

end

public section

theorem c1_ok : divWalk c2382 cuts5 limF true tgt5 chkC 278 2382 2409 2404 .rcx lenL thr32
    (some (.cmp .eq .W64 thr32 (.lit 0))) = true :=
    by heavy_decide
theorem c2_ok : divWalk c2421 cuts5 limF true tgt5 chkT 278 2421 2445 2439 .r15 sumS (.var 276) none = true :=
    by heavy_decide
theorem c3_ok : walkT c2447 cuts5 limF true tgt5 chkP5 2447 c2447.S = true := by heavy_decide
theorem c4_ok : divWalk c2693 cuts5 limF true tgt5 chkH 278 2693 2715 2706 .rdi (.var 275) (.var 276) (some noChunk) =
    true :=
    by heavy_decide
theorem c5_ok : walkT c2743 cuts5 limF false tgt5 chk0 2743 c2743.S = true := by heavy_decide
theorem c6_ok : walkT c2745 cuts5 lim5 true tgt5 chkL 2745 c2745.S = true := by heavy_decide
theorem c7_ok : walkT c2756 cuts5 limF false tgt5 chkN5 2756 c2756.S = true := by heavy_decide

theorem div2404 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2404]? = some (divDir .W64 .rcx) := by heavy_decide
theorem div2409 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2409]? = some (divDir .W32 .rcx) := by heavy_decide
theorem div2439 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2439]? = some (divDir .W64 .r15) := by heavy_decide
theorem div2445 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2445]? = some (divDir .W32 .r15) := by heavy_decide
theorem div2706 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2706]? = some (divDir .W64 .rdi) := by heavy_decide
theorem div2715 : ProverX64V3Clmul.Prove.CpuProveExecution.code[2715]? = some (divDir .W32 .rdi) := by heavy_decide

end

end ProverAsm.Layout.X64.Build.Back
