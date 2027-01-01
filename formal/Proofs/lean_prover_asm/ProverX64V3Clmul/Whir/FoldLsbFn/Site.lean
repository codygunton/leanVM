module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverX64V3Clmul.Whir.FoldLsbFn.Contract
import ProverAsm.Heavy

/-!
# `fold_lsb`'s pool dispatch: its code (x86-64)

`site`: the dispatch inlined between directives `59` and `180`, with the checks on its code (`site_ok`). The code sets R15 to `2 ^ 63` and stores R14, the result's address, and RBP,
the buffer, in its frame after the store that opens the dispatch.
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

@[expose] public section

def jt : List (Nat × Nat) := jumpTable Whir.WhirFoldLsb.code

/-- **The site**: the pool in R12, the count in R15; the lock's address at `16(%rsp)`, the panic flag at `4(%rsp)`, the environment at `48(%rsp)`. -/
def site : SiteC where
  code := Whir.WhirFoldLsb.code
  jt := jt
  N := 136
  tk := .r15
  kn := []
  start := 59
  openI := 87
  ret := 103
  out := 18
  fin := 180
  pR := .r12
  slots := []
  regs := [(.rbx, .kept), (.r14, .win 56), (.rbp, .win 24)]
  lk := none
  lslot := some 16
  frW := [(4, 4), (16, 8), (56, 8), (24, 8)]
  vt := ProverAsm.Statement.Whir.X64.foldLsbVtableLabel
  env := 48
  cert := ⟨102, 205, [.r14], [], [56, 24], [(".LWhirFoldLsb_29", 194), (".LWhirFoldLsb_32", 99), (".LWhirFoldLsb_31", 200), (".LWhirFoldLsb_30", 204), (".LWhirFoldLsb_63", 261)]⟩
  pubX := [232, 235, 242, 249]
  relX := [168, 268, 275, 281, 292, 302, 311, 317]
  lits := [(.r15, 9223372036854775808)]
  wrs := [(56, .r14), (24, .rbp)]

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

end ProverX64V3Clmul.Whir.FoldLsbFn
