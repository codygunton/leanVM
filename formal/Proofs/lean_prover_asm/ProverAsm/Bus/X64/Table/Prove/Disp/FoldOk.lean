module

public import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
import ProverAsm.Heavy

/-!
# `fold_and_message`'s dispatch in `table_sumcheck::prove` (x86-64): the checks on its code

`foldSite_ok`: the publication, the window that other threads can see, the wait and the release, each by a walk of the code from a state that knows only what the site assumes.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite

theorem foldSite_pub : foldSite.pubOk = true := by decide +kernel
theorem foldSite_opn : Open.check foldSite.cert foldSite.fins foldSite.code foldSite.hd 60 foldSite.openI (Open.openSt foldSite.pO foldSite.pslot.toList foldSite.cert) = true := by
  decide +kernel
theorem foldSite_fixed : foldSite.fins.fixed foldSite.cert = true := by decide +kernel
theorem foldSite_fin : foldSite.finOk = true := by decide +kernel
theorem foldSite_chk : Quiet.check foldSite.pR foldSite.slots foldSite.wcode foldSite.out (Quiet.start foldSite.known) = true := by decide +kernel
theorem foldSite_wait : foldSite.waitOk = true := by decide +kernel
theorem foldSite_last : Quiet.isInstr foldSite.wcode[foldSite.out - 1]? = true := by decide +kernel
theorem foldSite_rel : foldSite.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem foldSite_ok : foldSite.Ok :=
  ⟨foldSite_pub, foldSite_opn, foldSite_fixed, foldSite_fin, foldSite_chk, foldSite_wait, foldSite_last, foldSite_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#guard_axioms foldSite_ok

end ProverAsm.Bus.X64.Table.Prove.Disp
