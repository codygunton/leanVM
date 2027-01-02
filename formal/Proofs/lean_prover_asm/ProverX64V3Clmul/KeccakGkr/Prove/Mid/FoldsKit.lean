module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverX64V3Clmul.Runtime.DispKit.SiteCert
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public meta import ProverAsm.Runtime.QuietKit
public meta import ProverX64V3Clmul.Runtime.DispKit.SiteCert

/-!
# `Witness::prove`'s `BitFold` dispatch (`746 → 883`): the window and the wait (x86-64)

The pool lets its workers run claims from the store that opens the dispatch (directive `790`, `Pool::entry`) on, so this site's walk to `drain`'s
call (`kitD1`) is split there:

- `open1`, `open1_ok`: the lock's walk to the opening;
- `siteC1`, `siteC1_ok`: the site's certificate: the window to `drain`'s call (`801`), and the wait from its return to `821`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk k1Open := run code jt (sCuts [790]) 761 (lockS 2016)

/-- **The lock's walk to the opening** (directive `790`): the job's words written, `Pool::entry` unwritten, the groups' count still
in R14. -/
theorem open1 [Kraken.Labels] : run code jt (sCuts [790]) kitH1.pool (lockS 2016) = some (lvOf (run code jt (sCuts [790]) 761 (lockS 2016))) :=
  k1Open.trans (by rw [k1Open]; rfl)

theorem open1_ok : ProverX64V3Clmul.DispKit.leavesOk (fun lf ↦ ProverX64V3Clmul.DispKit.lockCore kitK1.kit kitRs1 .r15 790 lf &&
    (ProverX64V3Clmul.DispKit.openRest lf && [Reg64.r14].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) ProverX64V3Clmul.DispKit.lockBad (lvOf (run code jt (sCuts [790]) 761 (lockS 2016))) = true := by
  rw [k1Open]; heavy_decide

/-- The site's window and wait. The wake loop reads a worker's flag at `939` and steps R13 by 24. -/
@[expose] def siteC1 : ProverX64V3Clmul.DispKit.SiteCert where
  cert := ⟨801, 939, [.r13], [], [], [(".LWitnessProve_163", 928), (".LWitnessProve_164", 934), (".LWitnessProve_165", 938), (".LWitnessProve_138", 799),
    (".LWitnessProve_377", 2224)]⟩
  opn := 790
  fuel := 60
  pR := .r15
  keep := [.r14]
  len := 20
  over := 19

theorem siteC1_ok : siteC1.Ok code where
  own := ⟨rfl, rfl⟩
  check := by decide +kernel
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [siteC1, Open.callee]
  kept := by decide +kernel
  wait := by decide +kernel
  regs := by decide +kernel
  last := by heavy_decide

end

#guard_axioms open1_ok
#guard_axioms siteC1_ok

end ProverX64V3Clmul.KeccakGkr.Prove
