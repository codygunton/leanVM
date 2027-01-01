module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb
import ProverAsm.Heavy

/-!
# `round_msg_lsb`'s pool dispatch: its code (x86-64)

`site`: the dispatch inlined between directives `264` and `373`, with the checks on its code (`site_ok`). The publication keeps `IN_TASK`'s address and the slots' capacity in the frame.
-/

namespace ProverX64V3Clmul.Whir.Rounds.Msg

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

def jt : List (Nat × Nat) := jumpTable WhirRoundMsgLsb.code

/-- **The site**: the pool in R13, the count in RBX; the panic flag at `24(%rsp)`, the lock's address at `32(%rsp)`, the environment at `160(%rsp)`. -/
def site : SiteC where
  code := WhirRoundMsgLsb.code
  jt := jt
  N := 328
  tk := .rbx
  kn := []
  start := 264
  openI := 295
  ret := 307
  out := 19
  fin := 373
  pR := .r13
  slots := []
  regs := [(.rbp, .kept), (.r12, .kept), (.r13, .sav 0), (.r15, .sav 40)]
  lk := none
  lslot := none
  frW := [(0, 8), (24, 4), (32, 8), (40, 8)]
  vt := ProverAsm.Statement.Whir.X64.roundMsgVtableLabel
  env := 160
  cert := ⟨306, 560, [.r15], [], [], [(".LWhirRoundMsgLsb_61", 549), (".LWhirRoundMsgLsb_36", 304), (".LWhirRoundMsgLsb_62", 555), (".LWhirRoundMsgLsb_63", 559), (".LWhirRoundMsgLsb_76", 628)]⟩
  pubX := [600, 603, 610, 617]
  relX := [635, 642, 648, 658, 670, 682, 687, 695]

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

end ProverX64V3Clmul.Whir.Rounds.Msg
