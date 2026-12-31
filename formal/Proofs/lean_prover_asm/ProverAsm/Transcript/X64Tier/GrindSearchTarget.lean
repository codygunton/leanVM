import ProverAsm.Transcript.X64Tier.Announce.Start
import ProverAsm.Contract.Prove.TranscriptSizes
import ProverAsm.Transcript.X64Tier.ObserveSite.PolySpec
import ProverAsm.Runtime.X64.AllocStop
import Spec.LeanIsa
import Spec.Verifier.Lib
import ProverAsm.Transcript.X64Tier.GrindSearch
import ProverAsm.Heavy

/-!
# C3.06's fixed text against `grindSearch`

`Deployment.C3.Target.C306GrindSearch` is the fixed text of C3.06, under its file's imports and opens. It is
`Deployment.C3.C306GrindSearch` by definition (`c306_eq`), so `grindSearch` proves it.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Transcript ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches frameAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul

private def grindCall : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label grindSym) .after_current_instruction))))

/-- C3.06, `Spec/Prover/Run.lean` and the v14 WHIR code: the two actual callq sites,
3209 and 7697, reach the same placed 17-bit grind body. C12.13 supplies the same
`RuntimeContracts` (TLS, drain and counters); P.03 supplies read-only statics, actual
TLS offsets, and the host bindings. Existing component proof:
`ProverAsm.Transcript.X64Tier.Callees.grind_spec_of_runtime` (`Callees.lean`), through
`Grind.scan_window`, `Grind.dispatch_spec`, `Grind.join_spec` and `Grind.loop_spec`
under the named serial/pooled invariants. Window geometry is 1024 × 512 × 64;
`Grind.Pj` binds the minimum against *all* 512 tasks at the join and
the final conjunct states the minimum or exhaustion on the whole fixed domain.
C10.07 owes both concrete caller states. -/
def C306GrindSearch [Host] : Prop :=
  ∀ k kg kd kn kc kr kf rt S0 Sw S tb cell off,
    Placed Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed Transcript.ProverStateGrind.code kg → Placed Transcript.FiatShamirStateDuplex.code kd →
    Placed Keccak.LanesFirstNonce.code kn → Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    RuntimeContracts rt S0 Sw tb cell off → S0 + 80 ≤ S → S ≤ Sw → grindClaimStack ≤ S →
    ProverAsm.Transcript.X64Tier.Grind.StaticsGot → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel) →
    (∀ i ∈ ([3209, 7697] : List Nat), Host.prog[k + i]? = some grindCall) ∧
    Kraken.label! grindSym = Host.addrOf kg ∧ GrindSpec rt S tb cell off ∧
    ∀ sp : Sponge,
      let passes := fun n => powOk 17
        (Id.run (absorbNonce (m := Id) keccakF1600 sp (LeanVM.Prover.nonceOf n))).1
      match grindFound sp with
      | none => ∀ n < 1024 * 512 * 64, passes n = false
      | some x => ∃ n < 1024 * 512 * 64,
          x = LeanVM.Prover.nonceOf n ∧ passes n = true ∧ ∀ i < n, passes i = false

/-- The fixed text is the statement that `Deployment.C3.grindSearch` proves. -/
theorem c306_eq [Host] : Deployment.C3.Target.C306GrindSearch = Deployment.C3.C306GrindSearch := rfl

/-- **The proof-of-work search of the WHIR prover**, in C3.06's fixed text. -/
theorem grindSearch [Host] : Deployment.C3.Target.C306GrindSearch := Deployment.C3.grindSearch

#guard_axioms c306_eq
#guard_axioms grindSearch

end Deployment.C3.Target
