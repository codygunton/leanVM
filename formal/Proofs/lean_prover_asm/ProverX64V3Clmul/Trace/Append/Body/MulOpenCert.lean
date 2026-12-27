module

public import ProverX64V3Clmul.Trace.Append.Body.XOpenCert

/-!
# The `MUL` table's window: its certificate and its check (x86-64)

The `MUL` window is the `XOR` one's instruction for instruction (`XOpenCert`), labels moved by `+106`, blocks by `+129`:
from the opening store (block 183 directive 8) through the generation, `T`'s tests (`.LBB507_197`, the empty pool), the wake loop
(`.LBB507_181`, `.LBB507_182`, `.LBB507_183`) to `drain`'s call (`.LBB507_156`, block 185 directive 4). One register differs:
before the call the code loads the frame's word at `F + 8` (`IN_TASK`'s address) into R12, not RBX (`movq 8(%rsp), %r12`).

`mcert`: the certificate; `mcert_check`: `Open.check` accepts it (`decide +kernel`); `mcert_fin`: at `drain`'s call R13 the pool
(`var 1`), R12 the frame's word at `F + 8` (`var 108`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `MUL` window's certificate**: `drain`'s call (block 185 directive 4), the read of a worker's flag (block 216 directive
1), R12 up by 24 each round, the frame's word at `F + 8` read, none written, the labels. -/
def mcert : Open.Cert := ⟨b185Offset + 4, b216Offset + 1, [.r12], [8], [], [(".LRowSetAppend_197", b237Offset),
  (".LRowSetAppend_181", b213Offset), (".LRowSetAppend_182", b215Offset), (".LRowSetAppend_183", b216Offset),
  (".LRowSetAppend_156", b185Offset)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def mhead : Open.St := Open.cutOf mcert code 60 (b183Offset + 8) (Open.openSt .r13 [] mcert)

/-- The callee-saved registers at `drain`'s call. -/
def mfin : Open.Vals := Open.finalsOf mcert code 60 [] mhead

end

public section

/-- The certificate's labels are the code's. -/
theorem mcert_labels :
    Execute.RowSetAppend.code[b213Offset]? = some (.label ".LRowSetAppend_181") ∧
    Execute.RowSetAppend.code[b215Offset]? = some (.label ".LRowSetAppend_182") ∧
    Execute.RowSetAppend.code[b216Offset]? = some (.label ".LRowSetAppend_183") ∧
    Execute.RowSetAppend.code[b237Offset]? = some (.label ".LRowSetAppend_197") ∧
    Execute.RowSetAppend.code[b185Offset]? = some (.label ".LRowSetAppend_156") := by
  decide +kernel

/-- **The check accepts the `MUL` window.** -/
theorem mcert_check : Open.check mcert mfin code mhead 60 (b183Offset + 8) (Open.openSt .r13 [] mcert) = true := by
  decide +kernel

theorem mcert_fixed : mfin.fixed mcert = true := by decide +kernel

/-- At `drain`'s call: R13 the pool, R12 the frame's word at `F + 8`. -/
theorem mcert_fin : mfin.regs.lookup .r13 = some (.var 1) ∧ mfin.regs.lookup .r12 = some (.var 108) := by decide +kernel

/-- Its slots are in the frame. -/
theorem mcert_bound : ∀ off ∈ mcert.rd ++ mcert.wr, off + 8 ≤ 168 := by decide

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mcert_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mcert_check
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mcert_fin
