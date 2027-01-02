module

public import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
import ProverAsm.Heavy

/-!
# The dispatch of the final values in `table_sumcheck::prove` (x86-64): the checks on its code

`evalsSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem evalsSite_pub : evalsSite.pubOk = true := by decide +kernel
theorem evalsSite_opn : Open.check evalsSite.cert evalsSite.fins evalsSite.code evalsSite.hd 60 evalsSite.openI (Open.openSt evalsSite.pO evalsSite.pslot.toList evalsSite.cert) = true := by
  decide +kernel
theorem evalsSite_fixed : evalsSite.fins.fixed evalsSite.cert = true := by decide +kernel
theorem evalsSite_fin : evalsSite.finOk = true := by decide +kernel
theorem evalsSite_chk : Quiet.check evalsSite.pR evalsSite.slots evalsSite.wcode evalsSite.out (Quiet.start evalsSite.known) = true := by decide +kernel
theorem evalsSite_wait : evalsSite.waitOk = true := by decide +kernel
theorem evalsSite_last : Quiet.isInstr evalsSite.wcode[evalsSite.out - 1]? = true := by decide +kernel
theorem evalsSite_rel : evalsSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem evalsSite_ok : evalsSite.Ok :=
  ⟨evalsSite_pub, evalsSite_opn, evalsSite_fixed, evalsSite_fin, evalsSite_chk, evalsSite_wait, evalsSite_last, evalsSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#guard_axioms evalsSite_ok

end ProverAsm.Bus.X64.Table.Prove.Disp
