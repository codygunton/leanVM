module

public import ProverAsm.Bus.X64.Products.Two.MsgSites
import ProverAsm.Heavy

/-!
# The checks on the code of the dispatch `vmsgSite` in `prove_products_with` (x86-64)

`vmsgSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem vmsgSite_pub : vmsgSite.pubOk = true := by decide +kernel
theorem vmsgSite_opn : Open.check vmsgSite.cert vmsgSite.fins vmsgSite.code vmsgSite.hd 60 vmsgSite.openI (Open.openSt vmsgSite.pO vmsgSite.pslot.toList vmsgSite.cert) = true := by decide +kernel
theorem vmsgSite_fixed : vmsgSite.fins.fixed vmsgSite.cert = true := by decide +kernel
theorem vmsgSite_fin : vmsgSite.finOk = true := by decide +kernel
theorem vmsgSite_chk : Quiet.check vmsgSite.pR vmsgSite.slots vmsgSite.wcode vmsgSite.out (Quiet.start vmsgSite.known) = true := by decide +kernel
theorem vmsgSite_wait : vmsgSite.waitOk = true := by decide +kernel
theorem vmsgSite_last : Quiet.isInstr vmsgSite.wcode[vmsgSite.out - 1]? = true := by decide +kernel
theorem vmsgSite_rel : vmsgSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem vmsgSite_ok : vmsgSite.Ok :=
  ⟨vmsgSite_pub, vmsgSite_opn, vmsgSite_fixed, vmsgSite_fin, vmsgSite_chk, vmsgSite_wait, vmsgSite_last, vmsgSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Two

#guard_axioms ProverAsm.Bus.X64.Products.Two.vmsgSite_ok
