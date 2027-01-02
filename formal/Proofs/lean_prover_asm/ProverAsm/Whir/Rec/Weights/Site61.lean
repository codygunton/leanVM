module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of `induce_basis`' outputs in the recursive prover: its code (x86-64)

`site61`: the dispatch inlined between directives 6118 and 6226, with the checks on its code (`site61_ok`). RBP holds the pool, RBX the number of tasks.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt61 : List (Nat × Nat) := [
  (6120, 7361), (6128, 7364), (6132, 7371), (6137, 9327), (6150, 9320), (6154, 6660), (6164, 6160), (6169, 6175), (6174, 6170), (6180, 7379), (6184, 7386), (6189, 9339),
    (6195, 6200), (6199, 7437), (6204, 7393), (6206, 6212), (6211, 7443), (6217, 7403), (6219, 6226), (6220, 9489), (6664, 6669), (6668, 6155), (6672, 6665),
    (6675, 6665), (6680, 6665), (6687, 6665), (7363, 6121), (7370, 6133), (7377, 6138), (7378, 9327), (7385, 6185), (7391, 6190), (7392, 9339), (7401, 6207),
    (7402, 6212), (7411, 6226), (7412, 9489), (7440, 6200), (7442, 6200), (7446, 6212), (7448, 6212)]

/-- **The site**: the panic flag at `48(%rsp)`, the lock's address at `16(%rsp)`, the environment at `640(%rsp)`. -/
def site61 : SiteC where
  code := code
  jt := jt61
  N := 1000
  tk := .rbx
  kn := []
  start := 6118
  openI := 6146
  ret := 6158
  out := 17
  fin := 6226
  pR := .rbp
  slots := []
  regs := [(.r12, .kept)]
  lk := none
  lslot := some 16
  frW := [(48, 4), (16, 8)]
  vt := ProverAsm.Statement.Whir.X64.induceBasisVtableLabel
  env := 640
  cert := ⟨6157, 6670, [.r15], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1595", 9320), (".LWhirRecursiveProverWithPreparedBasis_1073", 6660), (".LWhirRecursiveProverWithPreparedBasis_962", 6155),
    (".LWhirRecursiveProverWithPreparedBasis_1075", 6669), (".LWhirRecursiveProverWithPreparedBasis_1074", 6665)]⟩
  pubX := [7361, 7364, 7371, 9327]
  relX := [6220, 7379, 7386, 7393, 7403, 7437, 7443, 9339]
  lits := []
  wrs := []

end

theorem c61_pub : site61.pubOk = true := by decide +kernel
theorem c61_opn : Open.check site61.cert site61.fins site61.code site61.hd 60 site61.openI (Open.openSt site61.pR [] site61.cert) = true := by decide +kernel
theorem c61_fixed : site61.fins.fixed site61.cert = true := by decide +kernel
theorem c61_fin : site61.finOk = true := by decide +kernel
theorem c61_chk : Quiet.check site61.pR site61.slots site61.wcode site61.out (Quiet.start site61.known) = true := by decide +kernel
theorem c61_wait : site61.waitOk = true := by decide +kernel
theorem c61_last : Quiet.isInstr site61.wcode[site61.out - 1]? = true := by decide +kernel
theorem c61_rel : site61.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site61_ok : site61.Ok :=
  ⟨c61_pub, c61_opn, c61_fixed, c61_fin, c61_chk, c61_wait, c61_last, c61_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site61_ok

end ProverAsm.Whir.Rec.Weights
