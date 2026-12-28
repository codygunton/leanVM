module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Witness.X64.FromCommitted.Tail.Cuts
public import ProverAsm.Contract.KeccakGkr.FromCommitted
import ProverAsm.Heavy

/-!
# `from_committed`'s pool dispatch: its code

`site`: the dispatch inlined between directives `213` and `331`, with the checks on its code (`site_ok`).
-/

namespace ProverAsm.Witness.X64.FromCommitted.Pooled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

/-- **The site**: the pool in RBP, the count in R15, `2^63` in R12; the lock's address at `16(%rsp)`, the panic flag at `28(%rsp)`, the
environment at `120(%rsp)`. -/
def site : SiteC where
  code := ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code
  jt := Tail.jt
  N := 224
  tk := .r15
  kn := [(.r12, 9223372036854775808)]
  start := 213
  openI := 241
  ret := 255
  out := 18
  fin := 331
  pR := .rbp
  slots := [8]
  regs := [(.r15, .kept)]
  lk := none
  lslot := some 16
  frW := [(28, 4), (16, 8)]
  vt := ProverAsm.Contract.KeccakGkr.fromCommittedVtableLabel
  env := 120
  cert := ⟨254, 436, [.r14], [8], [], [
    (".LWitnessFromCommitted_88", 542), (".LWitnessFromCommitted_54", 425), (".LWitnessFromCommitted_57", 250), (".LWitnessFromCommitted_56", 431), (".LWitnessFromCommitted_55", 435)]⟩
  pubX := [509, 513, 521, 529]
  relX := [318, 550, 557, 563, 573, 583, 592, 598]

end

theorem c_pub : site.pubOk = true := by decide +kernel
theorem c_opn : Open.check site.cert site.fins site.code site.hd 60 site.openI (Open.openSt site.pR [] site.cert) = true := by decide +kernel
theorem c_fixed : site.fins.fixed site.cert = true := by decide +kernel
theorem c_fin : site.finOk = true := by decide +kernel
theorem c_chk : Quiet.check site.pR site.slots site.wcode site.out (Quiet.start site.kn) = true := by decide +kernel
theorem c_wait : site.waitOk = true := by decide +kernel
theorem c_last : Quiet.isInstr site.wcode[site.out - 1]? = true := by decide +kernel
theorem c_rel : site.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site_ok : site.Ok :=
  ⟨c_pub, c_opn, c_fixed, c_fin, c_chk, c_wait, c_last, c_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site_ok

end ProverAsm.Witness.X64.FromCommitted.Pooled
