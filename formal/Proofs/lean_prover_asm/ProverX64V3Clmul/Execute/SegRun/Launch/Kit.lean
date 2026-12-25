module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Site
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Launch.Site

/-!
# `segments::run`'s segments' dispatch: the kit's walks (`segK`)

The kit's hypotheses on the dispatch's code (`DispCodeT`, `InlCodeT`) hold of
`Execute.SegmentsRun.code`: the head (`2006`, no task test: `HeadCodeT`), `POOL`'s test and the lock
(`2024` to the wake loop's setup at `3642`), the wake loop through `syscall`'s GOT slot (R12, `3651` to
`3669`, done at `drain`'s call `2063`), the join (`2066`, the `CLOSED` loop `2068` and its spin `2078`,
the release from `2083` to the end `2131`), the inline path (`2019`, the worker's call with no test of
`n = 0`: `InlCodeT`) and the clear from the worker's return (`2023`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- A walk's leaves, `[]` for a walk that fails. -/
@[expose] def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

/-- The threads' test at the head: `num_threads()` (`TOPOLOGY`'s two counts) not below `2`
(`jae`, to `POOL`'s test). -/
@[expose] def cP : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)).not

theorem cP_eval [Kraken.Labels] (env : Env) (perf eff : Nat)
    (hp : env.load 2 0 8 = BitVec.ofNat 64 perf) (he : env.load 2 8 8 = BitVec.ofNat 64 eff) :
    cP.eval env = decide (2 ≤ (eff + perf) % 2 ^ 64) := by
  have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
      BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
    rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  show (!CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 2)) = _
  rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

sym_walk segHead := run code jt kCuts 2006 segK.headS
sym_walk segLock := run code jt kCuts 2024 (lockS 2464)
sym_walk segSetup := run code jt kCuts 3642 (wake0S .rbp)
sym_walk segCall := run code jt kCuts 2063 (callS 2464)
sym_walk segJ0 := run code jt kCuts 2066 (joinS .rbp)
sym_walk segClose := run code jt kCuts 2068 (joinS .rbp)
sym_walk segUn := run code jt kCuts 2083 (unS 2464 80 32 .rbp)
sym_walk segWHead := run code jt kCuts 3651 segR.wakeS
sym_walk segWPark := run code jt kCuts 3658 segR.parkSG
sym_walk segWBack := run code jt kCuts 3669 (init [])
sym_walk segInl := run code jt kCuts 2019 (inlS 2464)
sym_walk segClr := run code jt kCuts 2023 (clrS segK [])

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def segH : HeadCodeT code segK kRs where
  jt := jt
  cuts := kCuts
  pool := 2024
  cP := cP
  lv := lvOf (run code jt kCuts 2006 segK.headS)
  wH := segHead.trans (by rw [segHead]; rfl)
  cP_eval := cP_eval
  ok := by rw [segHead]; decide +kernel

/-- The wake loop. -/
@[expose] def segW : WakeCodeG code segR where
  jt := jt
  cuts := kCuts
  head := 3651
  park := 3658
  back := 3669
  done := 2063
  h0 := segWHead.S0
  h1 := segWHead.S1
  h2 := segWHead.S2
  wH_eq := segWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := segWPark.S0
  p1 := segWPark.S1
  wP_eq := segWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := segWBack.S0
  wO_eq := segWBack
  o0_S := by decide +kernel
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def segD : DispCodeT code segK where
  rs := kRs
  HT := segH
  jt := jt
  cuts := kCuts
  pR := .rbp
  lim := .r14
  kr := [.rbx]
  wake0 := 3642
  lvL := lvOf (run code jt kCuts 2024 (lockS 2464))
  wL := segLock.trans (by rw [segLock]; rfl)
  okL := by rw [segLock]; decide +kernel
  R := segR
  Wk := .got segW
  lvS := lvOf (run code jt kCuts 3642 (wake0S .rbp))
  wS := segSetup.trans (by rw [segSetup]; rfl)
  okS := by rw [segSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt kCuts 2063 (callS 2464))
  wC := segCall.trans (by rw [segCall]; rfl)
  okC := by rw [segCall]; decide +kernel
  cl := 2068
  un := 2083
  lockO := 32
  lvJ := lvOf (run code jt kCuts 2066 (joinS .rbp))
  wJ := segJ0.trans (by rw [segJ0]; rfl)
  okJ := by rw [segJ0]; decide +kernel
  lvCl := lvOf (run code jt kCuts 2068 (joinS .rbp))
  wCl := segClose.trans (by rw [segClose]; rfl)
  okCl := by rw [segClose]; decide +kernel
  lvU := lvOf (run code jt kCuts 2083 (unS 2464 80 32 .rbp))
  wU := segUn.trans (by rw [segUn]; rfl)
  okU := by rw [segUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path (the worker's call) and the clear.** -/
@[expose] def segI : InlCodeT code segK kRs where
  jt := jt
  cuts := kCuts
  tr := [(.rbx, .kept .rbx)]
  itR := []
  lvI := lvOf (run code jt kCuts 2019 (inlS 2464))
  wI := segInl.trans (by rw [segInl]; rfl)
  okI := by rw [segInl]; decide +kernel
  lvT := lvOf (run code jt kCuts 2023 (clrS segK []))
  wT := segClr.trans (by rw [segClr]; rfl)
  okT := by rw [segClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Execute.SegRun.Launch
