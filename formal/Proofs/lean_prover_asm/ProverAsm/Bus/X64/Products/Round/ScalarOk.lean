module

public import ProverAsm.Bus.X64.Products.Round.Sites
import ProverAsm.Heavy

/-!
# The dispatch of the fold with the next message in `prove_products_with` (x86-64): the checks on its code

`scalarSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Round.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem scalarSite_pub : scalarSite.pubOk = true := by decide +kernel
theorem scalarSite_opn : Open.check scalarSite.cert scalarSite.fins scalarSite.code scalarSite.hd 60 scalarSite.openI (Open.openSt scalarSite.pO scalarSite.pslot.toList scalarSite.cert) = true := by decide +kernel
theorem scalarSite_fixed : scalarSite.fins.fixed scalarSite.cert = true := by decide +kernel
theorem scalarSite_fin : scalarSite.finOk = true := by decide +kernel
theorem scalarSite_chk : Quiet.check scalarSite.pR scalarSite.slots scalarSite.wcode scalarSite.out (Quiet.start scalarSite.known) = true := by decide +kernel
theorem scalarSite_wait : scalarSite.waitOk = true := by decide +kernel
theorem scalarSite_last : Quiet.isInstr scalarSite.wcode[scalarSite.out - 1]? = true := by decide +kernel
theorem scalarSite_rel : scalarSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem scalarSite_ok : scalarSite.Ok :=
  ⟨scalarSite_pub, scalarSite_opn, scalarSite_fixed, scalarSite_fin, scalarSite_chk, scalarSite_wait, scalarSite_last, scalarSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Round.Disp

#guard_axioms ProverAsm.Bus.X64.Products.Round.Disp.scalarSite_ok
