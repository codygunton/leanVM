module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverX64V3Clmul.Execute.ExecOnce.Disp
public import ProverX64V3Clmul.Execute.ExecOnce.DispWindowPart
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch in `execute_once` (x86-64): its code from the lock to the clear

`site`: the dispatch between directives `262` (`POOL` read, set up) and `378` (the clear of `IN_TASK`), with the
checks on its code (`site_ok`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

/-- **The site**: the pool in R15, the tasks' count in RBX; the panic flag at `16(%rsp)`, the lock's address at
`24`, RBP saved at `32`, R13 read back
from `40`; the environment at `592`. -/
def site : SiteC where
  code := ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code
  jt := jt
  N := 2888
  tk := .rbx
  kn := []
  start := 262
  openI := 288
  ret := 300
  out := 20
  fin := 378
  pR := .r15
  slots := []
  regs := [(.rbx, .kept), (.r13, .rel 40), (.rbp, .sav 32)]
  lk := none
  lslot := some 24
  frW := [(16, 4), (24, 8), (32, 8)]
  vt := Disp.eoVt
  env := 592
  cert := Window.openCert
  pubX := Disp.stops
  relX := Disp.stops

end

theorem c_pub : site.pubOk = true := by decide +kernel
theorem c_opn : Open.check site.cert site.fins site.code site.hd 60 site.openI (Open.openSt site.pR
    [] site.cert) = true := by decide +kernel
theorem c_fixed : site.fins.fixed site.cert = true := by decide +kernel
theorem c_fin : site.finOk = true := by decide +kernel
theorem c_chk : Quiet.check site.pR site.slots site.wcode site.out (Quiet.start site.kn) = true := by decide +kernel
theorem c_wait : site.waitOk = true := by decide +kernel
theorem c_last : Quiet.isInstr site.wcode[site.out - 1]? = true := by decide +kernel
theorem c_rel : site.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site_ok : site.Ok :=
  ⟨c_pub, c_opn, c_fixed, c_fin, c_chk, c_wait, c_last, c_rel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site_ok

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
