module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of `equal_blocks` in the opening: its code (x86-64)

`site`: the dispatch inlined between directives 2356 and 2499, with the checks on its code (`site_ok`). R14 holds the pool, RBP the number of blocks. The code reads nothing but its frame after the dispatch.
-/

namespace ProverAsm.Whir.Open.Blocks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def siteJt : List (Nat × Nat) :=
  [(2358, 4005), (2365, 4009), (2369, 4017), (2374, 4024), (2389, 4035), (2393, 3400), (2405, 2401), (2410, 2417), (2416, 2412), (2423, 4043), (2427, 4050), (2432, 4056), (2438, 2443), (2442, 4164), (2447, 4066), (2449, 2455), (2454, 4172), (2459, 4078), (2461, 2499), (2465, 4490), (2468, 2499), (2474, 2499), (2482, 4439), (2498, 2478), (3404, 3410), (3409, 2394), (3413, 3406), (3416, 3406), (3421, 3406), (3429, 3406), (4008, 2359), (4016, 2370), (4023, 2375), (4034, 4490), (4042, 4490), (4049, 2428), (4055, 2433), (4065, 4490), (4076, 2450), (4077, 2455), (4088, 2499), (4089, 2462), (4169, 2443), (4171, 2443), (4177, 2455), (4179, 2455)]

/-- **The site**: the panic flag at `64(%rsp)`, the lock's address at `88(%rsp)`, the environment at `264(%rsp)`. -/
def site : SiteC where
  code := code
  jt := siteJt
  N := 448
  tk := .rbp
  kn := []
  start := 2356
  openI := 2385
  ret := 2398
  out := 19
  fin := 2499
  pR := .r14
  slots := []
  regs := []
  lk := none
  lslot := none
  frW := [(64, 4), (88, 8)]
  vt := ProverAsm.Statement.Whir.X64.equalBlocksVtableLabel
  env := 264
  cert := ⟨2397, 3411, [.r15], [], [], [(".LStackOpenOpenBatchMixedWhirStacked_542", 4035), (".LStackOpenOpenBatchMixedWhirStacked_415", 3400), (".LStackOpenOpenBatchMixedWhirStacked_289", 2394), (".LStackOpenOpenBatchMixedWhirStacked_417", 3410), (".LStackOpenOpenBatchMixedWhirStacked_416", 3406)]⟩
  pubX := [4005, 4009, 4017, 4024]
  relX := [2462, 4043, 4050, 4056, 4066, 4078, 4164, 4172]
  lits := []
  wrs := []

end

theorem c_pub : site.pubOk = true := by decide +kernel
theorem c_opn : Open.check site.cert site.fins site.code site.hd 60 site.openI (Open.openSt site.pR [] site.cert) = true := by decide +kernel
theorem c_fixed : site.fins.fixed site.cert = true := by decide +kernel
theorem c_fin : site.finOk = true := by decide +kernel
theorem c_chk : Quiet.check site.pR site.slots site.wcode site.out (Quiet.start site.known) = true := by decide +kernel
theorem c_wait : site.waitOk = true := by decide +kernel
theorem c_last : Quiet.isInstr site.wcode[site.out - 1]? = true := by decide +kernel
theorem c_rel : site.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site_ok : site.Ok :=
  ⟨c_pub, c_opn, c_fixed, c_fin, c_chk, c_wait, c_last, c_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site_ok

end ProverAsm.Whir.Open.Blocks
