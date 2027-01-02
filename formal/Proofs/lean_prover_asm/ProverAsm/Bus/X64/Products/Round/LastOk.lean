module

public import ProverAsm.Bus.X64.Products.Round.Sites
import ProverAsm.Heavy

/-!
# The dispatch of the last round's fold in `prove_products_with` (x86-64): the checks on its code

`lastSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Products.Round.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem lastSite_pub : lastSite.pubOk = true := by decide +kernel
theorem lastSite_opn : Open.check lastSite.cert lastSite.fins lastSite.code lastSite.hd 60 lastSite.openI (Open.openSt lastSite.pO lastSite.pslot.toList lastSite.cert) = true := by decide +kernel
theorem lastSite_fixed : lastSite.fins.fixed lastSite.cert = true := by decide +kernel
theorem lastSite_fin : lastSite.finOk = true := by decide +kernel
theorem lastSite_chk : Quiet.check lastSite.pR lastSite.slots lastSite.wcode lastSite.out (Quiet.start lastSite.known) = true := by decide +kernel
theorem lastSite_wait : lastSite.waitOk = true := by decide +kernel
theorem lastSite_last : Quiet.isInstr lastSite.wcode[lastSite.out - 1]? = true := by decide +kernel
theorem lastSite_rel : lastSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem lastSite_ok : lastSite.Ok :=
  ⟨lastSite_pub, lastSite_opn, lastSite_fixed, lastSite_fin, lastSite_chk, lastSite_wait, lastSite_last, lastSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProverAsm.Bus.X64.Products.Round.Disp

#guard_axioms ProverAsm.Bus.X64.Products.Round.Disp.lastSite_ok
