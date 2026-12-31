module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce

/-!
# Two plain rows: the pattern for the others

**A contract's row** (C2.05, `firstNonce_correct`: `Placed LanesFirstNonce.code k → FirstNonceSpec`): the conclusion is a contract,
for every state of its precondition. The record checks that precondition at the function's entries that the run makes, so one
stop: the entry, the first arrival (more arrivals: `nth`). Each conjunct of the precondition is one premise. No ghost but `k`.

**A call site's row** (C12.17:log10, `log10GotReturn rt S k m`): the state `m` is the caller's at its call through the GOT slot of
`log10`; the inner state `a` is the callee's entry, one step later. Two stops of one thread: `site`, the call instruction's
directive in its caller, and `callee`, `log10`'s entry, the first arrival after `site`. The premise `Host.prog[k]? = call …` is a
fact of the host at `site`'s directive. `S`: the scratch stack, chosen; the contract `Log10Spec rt S` is not decided.

The other plain rows follow one of the two.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.Keccak

@[expose] public section

/-- **C2.05.** -/
def c205 : Row where
  id := "C2.05"
  thm := "Deployment.C2.Target.firstNonce_correct"
  stops := [{ id := "fn_entry", sym := some firstNonceSym, directive := some 0 }]
  premises := placedAt "Placed Keccak.LanesFirstNonce.code k" ProverX64V3Clmul.Keccak.LanesFirstNonce.code firstNonceSym "fn_entry" ++ [
    ⟨"FirstNoncePre: df = false", ["fn_entry"], fun c ↦ c.at "fn_entry" fun s ↦ (verdictOf (dfB s) "DF set", "")⟩,
    ⟨"FirstNoncePre: StackOk m firstNonceStack", ["fn_entry"], fun c ↦ c.at "fn_entry" fun s ↦
      (verdictOf (stackB s firstNonceStack) s!"rsp = {(s.reg .rsp).toNat}", "")⟩,
    needs "FirstNoncePre: TablesAt m firstNonceStack firstNonceTables" "tablesAtB (Kinds.lean)",
    needs "FirstNoncePre: BufAt m firstNonceStack rdi 200" "bufAtB (Kinds.lean)",
    ⟨"FirstNoncePre: rsi < 25", ["fn_entry"], fun c ↦ c.at "fn_entry" fun s ↦
      (verdictOf (decide ((s.reg .rsi).toNat < 25)) s!"rsi = {(s.reg .rsi).toNat}", "")⟩]

/-- **C12.17:log10**, at its one call site, in `execute_once` (`gotRowAt`). No run of Prove reaches it with `DBG_PROF` unset:
`pretty_f64`, which calls it, is called only in the `DBG_PROF` profile's loop (`execute.rs:913`). That loop runs over
`fn_ranges`, which the shim leaves empty (`shim/src/lib.rs:579`), so it is not reached even with `DBG_PROF` set. -/
def c1217log10 : Row :=
  gotRowAt "C12.17:log10" "Deployment.C12.Target.log10GotReturn" "log10" "Log10Spec rt S" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code none [
    model "StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed",
    ⟨"0 < XMM0's low 64 bits < 2^63 (at callee)", ["callee"], fun c ↦ c.at "callee" fun s ↦
      (verdictOf (decide (0 < s.thread.zmm.getD 0 0 % 2 ^ 64 ∧ s.thread.zmm.getD 0 0 % 2 ^ 64 < 2 ^ 63)) "the argument is zero or its sign bit is set", "")⟩,
    needs "rt.DataOk (scratchRet a S) a.dmem (at callee)" "the fixed bytes of libm, which the model names only through the runtime"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
