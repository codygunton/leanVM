module

public import ProverX64V3Clmul.Execute.FormatOf
public import ProverAsm.Runtime.X64.Fmt.OfContracts
import ProverAsm.Heavy

/-!
# The executor's `format!` contracts from the runtime's contracts (x86-64)

`format_inner`'s contract at the executor's two templates (`FormatOf.lean`), from its proof
(`formatInner_of_contracts`): the placed code (`FmtPlaced`) and `Contracts rt S0 tb cell off`, at every budget `S` with
`S0 + 400 ≤ S` and `416 ≤ S`.

- `siteFormat_of_contracts`: `ExecError::new`'s call. The segment walk takes it at `S - 144`
  (`SegWalkCallees.errNewFormat`) and `walk_spec` at `S - (walkFrame + 8) - 144`.
- `twiceFormat_of_contracts`: `execute_once`'s call (`ExecOnce.cmp_step`).
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt (FmtPlaced formatInner_of_contracts)

public section

variable [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`SiteFormatSpec`** (`ExecError::new`'s call) from the runtime's contracts. -/
theorem siteFormat_of_contracts (hp : FmtPlaced) (hc : Contracts rt S0 tb cell off) (hS : S0 + 400 ≤ S)
    (hS' : 416 ≤ S) : SegWalk.SiteFormatSpec rt S :=
  siteFormatSpec_of_inner (formatInner_of_contracts hp hc hS hS') (Nat.le_refl _)

/-- **`TwiceFormatSpec`** (`execute_once`'s call) from the runtime's contracts. -/
theorem twiceFormat_of_contracts (hp : FmtPlaced) (hc : Contracts rt S0 tb cell off) (hS : S0 + 400 ≤ S)
    (hS' : 416 ≤ S) : ExecOnce.TwiceFormatSpec rt S :=
  twiceFormatSpec_of_inner (formatInner_of_contracts hp hc hS hS') (Nat.le_refl _)

end

#guard_axioms siteFormat_of_contracts
#guard_axioms twiceFormat_of_contracts

end ProverX64V3Clmul.Execute
