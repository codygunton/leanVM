module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite

/-!
# `prove_layer`'s dispatch of `skip_sums`: the window and the wait (x86-64)

`skipC` is the site's window and wait for the pool's contract (`SiteCert`): the dispatch opens at directive `2599` and calls `drain` at `2610`; the wait is over at `2630`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

public section

sym_walk ksOpen := run code jumpTargets (skipCuts [2599]) 2570 (lockS 74480)

/-- **The lock's walk to the opening** (directive `2599`): the job's words written, `Pool::entry` unwritten. -/
theorem skipOpen [Kraken.Labels] : run code jumpTargets (skipCuts [2599]) skipH.pool (lockS 74480) = some (leavesOf (run code jumpTargets (skipCuts [2599]) 2570 (lockS 74480))) :=
  ksOpen.trans (by rw [ksOpen]; rfl)

theorem skipOpen_ok : leavesOk (fun lf ↦ lockCore skipK skipRs .r13 2599 lf && (openRest lf && [Reg64.r12, .rbp].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (skipCuts [2599]) 2570 (lockS 74480))) = true := by
  rw [ksOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. The wake loop reads a worker's flag at `5103` and steps R15 by 24. -/
@[expose] def skipC : SiteCert where
  cert := ⟨2610, 5103, [.r15], [], [], [(".LProverProveLayer_463", 5092), (".LProverProveLayer_464", 5098), (".LProverProveLayer_465", 5102), (".LProverProveLayer_294", 2608), (".LProverProveLayer_911", 10185)]⟩
  opn := 2599
  fuel := 60
  pR := .r13
  keep := [.r12, .rbp]
  len := 20
  over := 19

theorem skipC_check : Open.check skipC.cert (skipC.fin code) code (skipC.head code) skipC.fuel skipC.opn (Open.openSt skipC.pR [] skipC.cert) = true := by decide +kernel

theorem skipC_wait : Quiet.check skipC.pR [] (skipC.waitCode code) skipC.over (Quiet.start []) = true := by decide +kernel

theorem skipC_ok : skipC.Ok code where
  own := ⟨rfl, rfl⟩
  check := skipC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [skipC, Open.callee]
  kept := by decide +kernel
  wait := skipC_wait
  regs := by decide +kernel
  last := by decide +kernel

end

#guard_axioms skipOpen_ok
#guard_axioms skipC_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer
