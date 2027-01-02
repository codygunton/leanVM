module

public import ProverAsm.Bus.X64.Products.Round.Sites
import ProverAsm.Heavy

/-!
# The dispatch of the vertical fold in `prove_products_with` (x86-64): the checks on its code

`verticalSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Round.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem verticalSite_pub : verticalSite.pubOk = true := by decide +kernel
theorem verticalSite_opn : Open.check verticalSite.cert verticalSite.fins verticalSite.code verticalSite.hd 60 verticalSite.openI (Open.openSt verticalSite.pO verticalSite.pslot.toList verticalSite.cert) = true := by decide +kernel
theorem verticalSite_fixed : verticalSite.fins.fixed verticalSite.cert = true := by decide +kernel
theorem verticalSite_fin : verticalSite.finOk = true := by decide +kernel
theorem verticalSite_chk : Quiet.check verticalSite.pR verticalSite.slots verticalSite.wcode verticalSite.out (Quiet.start verticalSite.known) = true := by decide +kernel
theorem verticalSite_wait : verticalSite.waitOk = true := by decide +kernel
theorem verticalSite_last : Quiet.isInstr verticalSite.wcode[verticalSite.out - 1]? = true := by decide +kernel
theorem verticalSite_rel : verticalSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem verticalSite_ok : verticalSite.Ok :=
  ⟨verticalSite_pub, verticalSite_opn, verticalSite_fixed, verticalSite_fin, verticalSite_chk, verticalSite_wait, verticalSite_last, verticalSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Round.Disp

#guard_axioms ProverAsm.Bus.X64.Products.Round.Disp.verticalSite_ok
