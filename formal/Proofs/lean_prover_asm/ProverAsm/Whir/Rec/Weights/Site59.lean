module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of the sparse transform's first pass in the recursive prover: its code (x86-64)

`site59`: the dispatch inlined between directives 4964 and 5102, with the checks on its code (`site59_ok`). RBX holds the pool, R14 the number of tasks.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt59 : List (Nat × Nat) := [
  (4966, 7181), (4974, 7184), (4978, 7191), (4983, 9153), (4996, 9165), (5000, 5460), (5010, 5006), (5015, 5021), (5020, 5016), (5026, 7199), (5030, 7206), (5035, 9172),
    (5041, 5046), (5045, 7239), (5050, 7213), (5052, 5058), (5057, 7245), (5063, 7223), (5065, 5102), (5066, 9462), (5464, 5469), (5468, 5001), (5472, 5465),
    (5475, 5465), (5480, 5465), (5487, 5465), (7183, 4967), (7190, 4979), (7197, 4984), (7198, 9153), (7205, 5031), (7211, 5036), (7212, 9172), (7221, 5053),
    (7222, 5058), (7231, 5102), (7232, 9462), (7242, 5046), (7244, 5046), (7248, 5058), (7250, 5058)]

/-- **The site**: the panic flag at `48(%rsp)`, the lock's address at `16(%rsp)`, the environment at `3136(%rsp)`. -/
def site59 : SiteC where
  code := code
  jt := jt59
  N := 3240
  tk := .r14
  kn := []
  start := 4964
  openI := 4992
  ret := 5004
  out := 17
  fin := 5102
  pR := .rbx
  slots := []
  regs := []
  lk := none
  lslot := some 16
  frW := [(48, 4), (16, 8)]
  vt := ProverAsm.Statement.Whir.X64.sparseNttBVtableLabel
  env := 3136
  cert := ⟨5003, 5470, [.r13], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1571", 9165), (".LWhirRecursiveProverWithPreparedBasis_868", 5460), (".LWhirRecursiveProverWithPreparedBasis_785", 5001),
    (".LWhirRecursiveProverWithPreparedBasis_870", 5469), (".LWhirRecursiveProverWithPreparedBasis_869", 5465)]⟩
  pubX := [7181, 7184, 7191, 9153]
  relX := [5066, 7199, 7206, 7213, 7223, 7239, 7245, 9172]
  lits := []
  wrs := []

end

theorem c59_pub : site59.pubOk = true := by decide +kernel
theorem c59_opn : Open.check site59.cert site59.fins site59.code site59.hd 60 site59.openI (Open.openSt site59.pR [] site59.cert) = true := by decide +kernel
theorem c59_fixed : site59.fins.fixed site59.cert = true := by decide +kernel
theorem c59_fin : site59.finOk = true := by decide +kernel
theorem c59_chk : Quiet.check site59.pR site59.slots site59.wcode site59.out (Quiet.start site59.known) = true := by decide +kernel
theorem c59_wait : site59.waitOk = true := by decide +kernel
theorem c59_last : Quiet.isInstr site59.wcode[site59.out - 1]? = true := by decide +kernel
theorem c59_rel : site59.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site59_ok : site59.Ok :=
  ⟨c59_pub, c59_opn, c59_fixed, c59_fin, c59_chk, c59_wait, c59_last, c59_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site59_ok

end ProverAsm.Whir.Rec.Weights
