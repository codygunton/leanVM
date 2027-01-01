module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldAndMsgLsb
import ProverAsm.Heavy

/-!
# `fold_and_msg_lsb`'s pool dispatch: its code (x86-64)

`site`: the dispatch inlined between directives `320` and `430`, with the checks on its code (`site_ok`). The publication keeps `IN_TASK`'s address and the first summand of the threads' count in the frame.
-/

namespace ProverX64V3Clmul.Whir.Rounds.Fold

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

def jt : List (Nat × Nat) := jumpTable WhirFoldAndMsgLsb.code

/-- **The site**: the pool in RBP, the count in RBX, `2 ^ 63` in R13; the lock's address at `48(%rsp)`, the panic flag at `88(%rsp)`, the environment at `208(%rsp)`. -/
def site : SiteC where
  code := WhirFoldAndMsgLsb.code
  jt := jt
  N := 408
  tk := .rbx
  kn := [(.r13, 9223372036854775808)]
  start := 320
  openI := 352
  ret := 364
  out := 18
  fin := 430
  pR := .rbp
  slots := []
  regs := [(.rbp, .sav 40), (.r15, .sav 112), (.r14, .rel 32)]
  lk := none
  lslot := some 48
  frW := [(40, 8), (48, 8), (88, 4), (112, 8)]
  vt := ProverAsm.Statement.Whir.X64.foldMsgVtableLabel
  env := 208
  cert := ⟨363, 624, [.r15], [], [], [(".LWhirFoldAndMsgLsb_65", 613), (".LWhirFoldAndMsgLsb_40", 361), (".LWhirFoldAndMsgLsb_66", 619), (".LWhirFoldAndMsgLsb_67", 623), (".LWhirFoldAndMsgLsb_78", 682)]⟩
  pubX := [654, 657, 664, 671]
  relX := [689, 696, 702, 712, 722, 731, 737, 743]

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

end ProverX64V3Clmul.Whir.Rounds.Fold
