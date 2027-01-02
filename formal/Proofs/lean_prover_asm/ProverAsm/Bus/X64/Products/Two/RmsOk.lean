module

public import ProverAsm.Bus.X64.Products.Two.MsgSites
import ProverAsm.Heavy

/-!
# The checks on the code of the dispatch `rmsSite` in `prove_products_with` (x86-64)

`rmsSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem rmsSite_pub : rmsSite.pubOk = true := by decide +kernel
theorem rmsSite_opn : Open.check rmsSite.cert rmsSite.fins rmsSite.code rmsSite.hd 60 rmsSite.openI (Open.openSt rmsSite.pO rmsSite.pslot.toList rmsSite.cert) = true := by decide +kernel
theorem rmsSite_fixed : rmsSite.fins.fixed rmsSite.cert = true := by decide +kernel
theorem rmsSite_fin : rmsSite.finOk = true := by decide +kernel
theorem rmsSite_chk : Quiet.check rmsSite.pR rmsSite.slots rmsSite.wcode rmsSite.out (Quiet.start rmsSite.known) = true := by decide +kernel
theorem rmsSite_wait : rmsSite.waitOk = true := by decide +kernel
theorem rmsSite_last : Quiet.isInstr rmsSite.wcode[rmsSite.out - 1]? = true := by decide +kernel
theorem rmsSite_rel : rmsSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem rmsSite_ok : rmsSite.Ok :=
  ⟨rmsSite_pub, rmsSite_opn, rmsSite_fixed, rmsSite_fin, rmsSite_chk, rmsSite_wait, rmsSite_last, rmsSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Two

#guard_axioms ProverAsm.Bus.X64.Products.Two.rmsSite_ok
