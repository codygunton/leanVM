module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of `induce_basis`' packed weights in the recursive prover: its code (x86-64)

`site60`: the dispatch inlined between directives 5946 and 6056, with the checks on its code (`site60_ok`). R13 holds the pool, R14 the number of tasks.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt60 : List (Nat × Nat) := [
  (5948, 7309), (5956, 7312), (5960, 7319), (5965, 9291), (5978, 9303), (5982, 6632), (5992, 5988), (5997, 6003), (6002, 5998), (6008, 7327), (6012, 7334), (6017, 9310),
    (6023, 6028), (6027, 7425), (6032, 7341), (6034, 6040), (6039, 7431), (6045, 7351), (6047, 6056), (6048, 9474), (6636, 6641), (6640, 5983), (6644, 6637),
    (6647, 6637), (6652, 6637), (6659, 6637), (7311, 5949), (7318, 5961), (7325, 5966), (7326, 9291), (7333, 6013), (7339, 6018), (7340, 9310), (7349, 6035),
    (7350, 6040), (7359, 6056), (7360, 9474), (7428, 6028), (7430, 6028), (7434, 6040), (7436, 6040)]

/-- **The site**: the panic flag at `48(%rsp)`, the lock's address at `16(%rsp)`, the environment at `608(%rsp)`. -/
def site60 : SiteC where
  code := code
  jt := jt60
  N := 1000
  tk := .r14
  kn := []
  start := 5946
  openI := 5974
  ret := 5986
  out := 17
  fin := 6056
  pR := .r13
  slots := []
  regs := [(.r12, .kept), (.rbp, .kept)]
  lk := none
  lslot := some 16
  frW := [(48, 4), (16, 8)]
  vt := ProverAsm.Statement.Whir.X64.induceWeightsVtableLabel
  env := 608
  cert := ⟨5985, 6642, [.r15], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1593", 9303), (".LWhirRecursiveProverWithPreparedBasis_1067", 6632), (".LWhirRecursiveProverWithPreparedBasis_933", 5983),
    (".LWhirRecursiveProverWithPreparedBasis_1069", 6641), (".LWhirRecursiveProverWithPreparedBasis_1068", 6637)]⟩
  pubX := [7309, 7312, 7319, 9291]
  relX := [6048, 7327, 7334, 7341, 7351, 7425, 7431, 9310]
  lits := []
  wrs := []

end

theorem c60_pub : site60.pubOk = true := by decide +kernel
theorem c60_opn : Open.check site60.cert site60.fins site60.code site60.hd 60 site60.openI (Open.openSt site60.pR [] site60.cert) = true := by decide +kernel
theorem c60_fixed : site60.fins.fixed site60.cert = true := by decide +kernel
theorem c60_fin : site60.finOk = true := by decide +kernel
theorem c60_chk : Quiet.check site60.pR site60.slots site60.wcode site60.out (Quiet.start site60.known) = true := by decide +kernel
theorem c60_wait : site60.waitOk = true := by decide +kernel
theorem c60_last : Quiet.isInstr site60.wcode[site60.out - 1]? = true := by decide +kernel
theorem c60_rel : site60.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site60_ok : site60.Ok :=
  ⟨c60_pub, c60_opn, c60_fixed, c60_fin, c60_chk, c60_wait, c60_last, c60_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site60_ok

end ProverAsm.Whir.Rec.Weights
