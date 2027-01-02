module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of the sparse transform's last passes: its code (x86-64)

`site63`: the dispatch inlined between directives 6805 and 6907, with the checks on its code (`site63_ok`). R13 holds the pool.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt63 : List (Nat × Nat) := [
  (6807, 7452), (6815, 7455), (6819, 7462), (6824, 9395), (6837, 9416), (6841, 6983), (6851, 6846), (6856, 6862), (6861, 6857), (6867, 7470), (6871, 7477), (6876, 9406),
    (6882, 6887), (6886, 7509), (6891, 7484), (6893, 6899), (6898, 7515), (6904, 7494), (6906, 9494), (6987, 6992), (6991, 6842), (6995, 6988), (6998, 6988),
    (7003, 6988), (7010, 6988), (7454, 6808), (7461, 6820), (7468, 6825), (7469, 9395), (7476, 6872), (7482, 6877), (7483, 9406), (7492, 6894), (7493, 6899),
    (7502, 6907), (7503, 9494), (7512, 6887), (7514, 6887), (7518, 6899), (7520, 6899)]

/-- **The site**: the panic flag in RBP, the lock's address at `16(%rsp)`, the environment at `3136(%rsp)`. -/
def site63 : SiteC where
  code := code
  jt := jt63
  N := 3240
  tk := .r14
  kn := []
  start := 6805
  openI := 6833
  ret := 6845
  out := 17
  fin := 6907
  pR := .r13
  slots := []
  regs := [(.r12, .kept)]
  lk := none
  lslot := some 16
  frW := [(16, 8)]
  vt := ProverAsm.Statement.Whir.X64.sparseNttAVtableLabel
  env := 3136
  cert := ⟨6844, 6993, [.r15], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1610", 9416), (".LWhirRecursiveProverWithPreparedBasis_1143", 6983), (".LWhirRecursiveProverWithPreparedBasis_1100", 6842),
    (".LWhirRecursiveProverWithPreparedBasis_1145", 6992), (".LWhirRecursiveProverWithPreparedBasis_1144", 6988)]⟩
  pubX := [7452, 7455, 7462, 9395]
  relX := [7470, 7477, 7484, 7494, 7509, 7515, 9406, 9494]
  lits := []
  wrs := []
  tkN := some 64

end

theorem c63_pub : site63.pubOk = true := by decide +kernel
theorem c63_opn : Open.check site63.cert site63.fins site63.code site63.hd 60 site63.openI (Open.openSt site63.pR [] site63.cert) = true := by decide +kernel
theorem c63_fixed : site63.fins.fixed site63.cert = true := by decide +kernel
theorem c63_fin : site63.finOk = true := by decide +kernel
theorem c63_chk : Quiet.check site63.pR site63.slots site63.wcode site63.out (Quiet.start site63.known) = true := by decide +kernel
theorem c63_wait : site63.waitOk = true := by decide +kernel
theorem c63_last : Quiet.isInstr site63.wcode[site63.out - 1]? = true := by decide +kernel
theorem c63_rel : site63.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site63_ok : site63.Ok :=
  ⟨c63_pub, c63_opn, c63_fixed, c63_fin, c63_chk, c63_wait, c63_last, c63_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site63_ok

end ProverAsm.Whir.Rec.Sparse
