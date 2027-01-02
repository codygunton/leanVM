module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of `glue` in the recursive prover: its code (x86-64)

`siteG`: the dispatch inlined between directives 6402 and 6508, with the checks on its code (`siteG_ok`). R15 holds the pool, R14 the number of chunks, RBX the lock's address, RBP the panic flag.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jtG : List (Nat × Nat) := [(6404, 7257), (6411, 7260), (6415, 7267), (6420, 9264), (6433, 9274), (6437, 6604), (6447, 6443), (6452, 6458), (6457, 6453), (6463, 7275), (6467, 7282), (6472, 9281), (6478, 6483), (6482, 7413), (6487, 7289), (6489, 6495), (6494, 7419), (6499, 7299), (6501, 6508), (6502, 9479), (6608, 6613), (6612, 6438), (6616, 6609), (6619, 6609), (6624, 6609), (6631, 6609), (7259, 6405), (7266, 6416), (7273, 6421), (7274, 9264), (7281, 6468), (7287, 6473), (7288, 9281), (7297, 6490), (7298, 6495), (7307, 6508), (7308, 9479), (7416, 6483), (7418, 6483), (7422, 6495), (7424, 6495)]

/-- **The site**: the environment at `608(%rsp)`. -/
def siteG : SiteC where
  code := code
  jt := jtG
  N := 1000
  tk := .r14
  kn := []
  start := 6402
  openI := 6429
  ret := 6441
  out := 17
  fin := 6508
  pR := .r15
  slots := []
  regs := []
  lk := some .rbx
  lslot := none
  frW := []
  vt := ProverAsm.Statement.Whir.X64.glueVtableLabel
  env := 608
  cert := ⟨6440, 6614, [.r13], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1590", 9274), (".LWhirRecursiveProverWithPreparedBasis_1061", 6604), (".LWhirRecursiveProverWithPreparedBasis_1018", 6438),
    (".LWhirRecursiveProverWithPreparedBasis_1063", 6613), (".LWhirRecursiveProverWithPreparedBasis_1062", 6609)]⟩
  pubX := [7257, 7260, 7267, 9264]
  relX := [6502, 7275, 7282, 7289, 7299, 7413, 7419, 9281]
  lits := []
  wrs := []

end

theorem cG_pub : siteG.pubOk = true := by decide +kernel
theorem cG_opn : Open.check siteG.cert siteG.fins siteG.code siteG.hd 60 siteG.openI (Open.openSt siteG.pR [] siteG.cert) = true := by decide +kernel
theorem cG_fixed : siteG.fins.fixed siteG.cert = true := by decide +kernel
theorem cG_fin : siteG.finOk = true := by decide +kernel
theorem cG_chk : Quiet.check siteG.pR siteG.slots siteG.wcode siteG.out (Quiet.start siteG.known) = true := by decide +kernel
theorem cG_wait : siteG.waitOk = true := by decide +kernel
theorem cG_last : Quiet.isInstr siteG.wcode[siteG.out - 1]? = true := by decide +kernel
theorem cG_rel : siteG.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem siteG_ok : siteG.Ok :=
  ⟨cG_pub, cG_opn, cG_fixed, cG_fin, cG_chk, cG_wait, cG_last, cG_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms siteG_ok

end ProverAsm.Whir.Rec.Weights
