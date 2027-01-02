module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
import ProverAsm.Heavy

/-!
# `expand`'s dispatch in `table_sumcheck::prove` (x86-64): its numbers, and the checks on its code

The window after the opening stores the pool into the frame's word 32, which had the count of the tasks until the publication read it; the release reads the pool from there.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.TableSumcheckProve (code)

@[expose] public section

/-- The jumps from 2220 to 2355 and from 2787 to 2916, the dispatch of `expand`'s job: `(directive, target)`. -/
def expandJt : List (Nat × Nat) :=
    [(2222, 2821), (2225, 2343), (2229, 2343), (2232, 2825), (2240, 2829), (2244, 2837), (2249, 5770), (2265, 5782), (2269, 2787), (2281, 2277), (2286,
    2292), (2291, 2287), (2299, 2846), (2303, 2853), (2309, 5790), (2316, 2321), (2320, 2891), (2325, 2861), (2327, 2333), (2332, 2904), (2338, 2877),
    (2341, 2351), (2342, 5850), (2345, 2351), (2355, 2646), (2792, 2797), (2796, 2270), (2800, 2793), (2803, 2793), (2808, 2793), (2816, 2793), (2820,
    1794), (2824, 2223), (2828, 2233), (2836, 2245), (2844, 2250), (2845, 5770), (2852, 2304), (2859, 2310), (2860, 5790), (2875, 2328), (2876, 2333),
    (2889, 2351), (2890, 5850), (2900, 2321), (2903, 2321), (2913, 2333), (2916, 2333)]

/-- **The dispatch of the job that builds a table's state**: the pool in R15 at the opening, then in RBX and in the frame's word 32, which had the count of the tasks; the environment at 1472. -/
def expandSite : SiteC where
  code := code
  jt := expandJt
  N := 3840
  tk := .rax
  kn := []
  start := 2230
  openI := 2260
  ret := 2275
  out := 17
  fin := 2351
  pR := .rbx
  slots := []
  regs := [(.rbp, .kept), (.r14, .kept), (.r12, .kept), (.r15, .rel 520), (.r13, .rel 96), (.rbx, .rel 1256)]
  lk := none
  lslot := none
  frW := [(320, 8), (160, 4), (32, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.10"
  env := 1472
  cert := ⟨2274, 2798, [.rbx], [], [32], [(".LTableSumcheckProve_324", 2270), (".LTableSumcheckProve_360", 2787), (".LTableSumcheckProve_361", 2793), (".LTableSumcheckProve_362", 2797),
    (".LTableSumcheckProve_661", 5782)]⟩
  pubX := [2825, 2829, 2837, 5770, 5782]
  relX := [2846, 2853, 2861, 2877, 2891, 2904, 5790, 5850]
  wrs := [(32, .r15)]
  pO := .r15
  tkO := some 32

end

theorem expandSite_pub : expandSite.pubOk = true := by decide +kernel
theorem expandSite_opn : Open.check expandSite.cert expandSite.fins expandSite.code expandSite.hd 60 expandSite.openI (Open.openSt expandSite.pO expandSite.pslot.toList expandSite.cert) = true := by
  decide +kernel
theorem expandSite_fixed : expandSite.fins.fixed expandSite.cert = true := by decide +kernel
theorem expandSite_fin : expandSite.finOk = true := by decide +kernel
theorem expandSite_chk : Quiet.check expandSite.pR expandSite.slots expandSite.wcode expandSite.out (Quiet.start expandSite.known) = true := by decide +kernel
theorem expandSite_wait : expandSite.waitOk = true := by decide +kernel
theorem expandSite_last : Quiet.isInstr expandSite.wcode[expandSite.out - 1]? = true := by decide +kernel
theorem expandSite_rel : expandSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem expandSite_ok : expandSite.Ok :=
  ⟨expandSite_pub, expandSite_opn, expandSite_fixed, expandSite_fin, expandSite_chk, expandSite_wait, expandSite_last, expandSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#guard_axioms expandSite_ok

end ProverAsm.Bus.X64.Table.Prove.Disp
