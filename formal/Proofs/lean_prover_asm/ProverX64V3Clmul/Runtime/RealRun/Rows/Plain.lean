module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202

/-!
# Two plain rows: the pattern for the others

**A contract's row** (C2.05, `firstNonce_correct`: `Placed LanesFirstNonce.code k → FirstNonceSpec`): the conclusion is a contract,
for every state of its precondition. The record checks that precondition at the function's entries that the run makes, so one
stop: the entry, the first arrival (more arrivals: `nth`). Each conjunct of the precondition is one premise. No ghost but `k`.

**A call site's row** (C12.17:log10, `log10GotReturn S k m`): the state `m` is the caller's at its call through the GOT slot of
`log10`; the inner state `a` is the callee's entry, one step later. Two stops of one thread: `site`, the call instruction's
directive in its caller, and `callee`, `log10`'s entry, the first arrival after `site`. The premise `Host.prog[k]? = call …` is a
fact of the host at `site`'s directive. `S`: the scratch stack, chosen; the contract `Log10Spec S` is not decided.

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

/-- **C12.17:log10**, at one call site of `log10` (its caller and directive are the row's: `site`). -/
def c1217log10 (caller : String) (directive : Nat) : Row where
  id := "C12.17:log10"
  thm := "Deployment.C12.Target.log10GotReturn"
  stops := [
    { id := "site", sym := some caller, directive := some directive },
    { id := "callee", sym := some "log10", directive := some 0, after := some "site", sameThread := true }]
  premises := [
    contract "Log10Spec S",
    needs "Host.prog[k]? = call through log10's GOT slot (k: site's directive on the host)" "callGotB on the host (C1210Producer: labels)",
    needs "SlotBound m \"log10\" (at site)" "slotBoundB (Kinds.lean)",
    ⟨"StackOk m 8 (at site)", ["site"], fun c ↦ c.at "site" fun s ↦
      (verdictOf (stackB s 8) s!"rsp = {(s.reg .rsp).toNat}", "")⟩,
    model "StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
