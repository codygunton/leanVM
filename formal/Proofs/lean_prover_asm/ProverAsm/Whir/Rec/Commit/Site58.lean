module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatch of the out-of-domain value's sum: its code (x86-64)

`site58`: the dispatch inlined between directives 2960 and 3072, with the checks on its code (`site58_ok`). R12 holds the pool, RBX the number of chunks. After the dispatch the code uses R14 and R15, which the site keeps, and RBP, which
it loads from the frame: the address of `IN_TASK`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt58 : List (Nat × Nat) :=
  [(2962, 6694), (2970, 6697), (2974, 6704), (2979, 8840), (2993, 8851), (2997, 3135), (3007, 3003), (3012, 3018), (3017, 3013), (3023, 6768), (3027, 6775), (3032, 8858), (3038, 3043), (3042,
    6951), (3047, 6782), (3049, 3055), (3054, 6957), (3061, 6792), (3063, 3072), (3064, 9353), (3139, 3144), (3143, 2998), (3147, 3140), (3150, 3140), (3155, 3140), (3162, 3140), (6696, 2963),
    (6703, 2975), (6710, 2980), (6711, 8840), (6774, 3028), (6780, 3033), (6781, 8858), (6790, 3050), (6791, 3055), (6799, 3072), (6800, 9353), (6954, 3043), (6956, 3043), (6960, 3055), (6962,
    3055)]

/-- **The site**: the panic flag at `40(%rsp)`, the lock's address at `224(%rsp)`, the environment at `960(%rsp)`. -/
def site58 : SiteC where
  code := code
  jt := jt58
  N := 1000
  tk := .rbx
  kn := []
  start := 2960
  openI := 2989
  ret := 3001
  out := 17
  fin := 3072
  pR := .r12
  slots := []
  regs := [(.rbp, .rel 8), (.r14, .kept), (.r15, .kept)]
  lk := none
  lslot := some 224
  frW := [(40, 4), (224, 8)]
  vt := ProverAsm.Statement.Whir.X64.recReduceVtableLabel
  env := 960
  cert := ⟨3000, 3145, [.rbp], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1513", 8851), (".LWhirRecursiveProverWithPreparedBasis_481", 3135), (".LWhirRecursiveProverWithPreparedBasis_454", 2998), (".LWhirRecursiveProverWithPreparedBasis_483", 3144), (".LWhirRecursiveProverWithPreparedBasis_482", 3140)]⟩
  pubX := [6694, 6697, 6704, 8840]
  relX := [3064, 6768, 6775, 6782, 6792, 6951, 6957, 8858]
  lits := []
  wrs := []

end

theorem c58_pub : site58.pubOk = true := by decide +kernel
theorem c58_opn : Open.check site58.cert site58.fins site58.code site58.hd 60 site58.openI (Open.openSt site58.pR [] site58.cert) = true := by decide +kernel
theorem c58_fixed : site58.fins.fixed site58.cert = true := by decide +kernel
theorem c58_fin : site58.finOk = true := by decide +kernel
theorem c58_chk : Quiet.check site58.pR site58.slots site58.wcode site58.out (Quiet.start site58.known) = true := by decide +kernel
theorem c58_wait : site58.waitOk = true := by decide +kernel
theorem c58_last : Quiet.isInstr site58.wcode[site58.out - 1]? = true := by decide +kernel
theorem c58_rel : site58.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site58_ok : site58.Ok :=
  ⟨c58_pub, c58_opn, c58_fixed, c58_fin, c58_chk, c58_wait, c58_last, c58_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site58_ok

end ProverAsm.Whir.Rec.Commit
