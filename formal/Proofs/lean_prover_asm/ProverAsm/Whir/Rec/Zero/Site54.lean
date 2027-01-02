module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of `Terms::project` in the recursive prover: its code (x86-64)

`site54`: the dispatch inlined between directives 272 and 406, with the checks on its code (`site54_ok`). RBP holds the pool, R13 the number of tasks.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt54 : List (Nat × Nat) := [
  (274, 7803), (281, 7807), (285, 7815), (290, 7822), (305, 7833), (309, 444), (321, 317), (326, 333), (332, 328), (338, 7841), (342, 7848), (347, 7854), (353, 358),
    (357, 8303), (362, 7864), (364, 370), (369, 8309), (374, 7874), (376, 406), (448, 454), (453, 310), (457, 450), (460, 450), (465, 450), (473, 450), (7806, 275),
    (7814, 286), (7821, 291), (7832, 9498), (7840, 9498), (7847, 343), (7853, 348), (7863, 9498), (7872, 365), (7873, 370), (7882, 406), (7883, 377), (8306, 358),
    (8308, 358), (8312, 370), (8314, 370)]

/-- **The site**: the panic flag at `128(%rsp)`, the lock's address in R12, the environment at `1504(%rsp)`. -/
def site54 : SiteC where
  code := code
  jt := jt54
  N := 1608
  tk := .r13
  kn := []
  start := 272
  openI := 300
  ret := 315
  out := 18
  fin := 406
  pR := .rbp
  slots := []
  regs := [(.r13, .kept)]
  lk := some .r12
  lslot := none
  frW := [(128, 4)]
  vt := ProverAsm.Statement.Whir.X64.projectVtableLabel
  env := 1504
  cert := ⟨314, 455, [.r12], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1320", 7833), (".LWhirRecursiveProverWithPreparedBasis_65", 444), (".LWhirRecursiveProverWithPreparedBasis_38", 310),
    (".LWhirRecursiveProverWithPreparedBasis_67", 454), (".LWhirRecursiveProverWithPreparedBasis_66", 450)]⟩
  pubX := [7803, 7807, 7815, 7822]
  relX := [377, 7841, 7848, 7854, 7864, 7874, 8303, 8309]
  lits := [(.rbx, 2 ^ 63)]
  wrs := []
  lkw := true

end

theorem c54_pub : site54.pubOk = true := by decide +kernel
theorem c54_opn : Open.check site54.cert site54.fins site54.code site54.hd 60 site54.openI (Open.openSt site54.pR [] site54.cert) = true := by decide +kernel
theorem c54_fixed : site54.fins.fixed site54.cert = true := by decide +kernel
theorem c54_fin : site54.finOk = true := by decide +kernel
theorem c54_chk : Quiet.check site54.pR site54.slots site54.wcode site54.out (Quiet.start site54.known) = true := by decide +kernel
theorem c54_wait : site54.waitOk = true := by decide +kernel
theorem c54_last : Quiet.isInstr site54.wcode[site54.out - 1]? = true := by decide +kernel
theorem c54_rel : site54.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site54_ok : site54.Ok :=
  ⟨c54_pub, c54_opn, c54_fixed, c54_fin, c54_chk, c54_wait, c54_last, c54_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site54_ok

end ProverAsm.Whir.Rec.Zero
