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
`Deployment.C3.C306GrindSearch` up to its own `grindCall` and `match`, so `Deployment.C3.grindSearch` proves it. The
two `match`es are different auxiliary definitions; `rfl` between the statements times out, because it unfolds
`grindFound`'s search, so the proof generalizes the search and splits on its result instead.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Transcript ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches frameAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul

private def grindCall : Directive :=
  .instr (.regular .W64 .W64 (.call (.rel (.sub (.label grindSym) .after_current_instruction))))

/-- C3.06. `GrindAllocSpec` is `GrindSpec` where the only stop, for a proof shorter than `2^61` bytes, is a failed allocation. The first text had `GrindSpec`, with any stop.
`Spec/Prover/Run.lean` and the v14 WHIR code: the two actual callq sites,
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
    Kraken.label! grindSym = Host.addrOf kg ∧ ProverAsm.Transcript.X64Tier.Callees.GrindAllocSpec rt S tb cell off ∧
    ∀ sp : Sponge,
      let passes := fun n => powOk 17
        (Id.run (absorbNonce (m := Id) keccakF1600 sp (LeanVM.Prover.nonceOf n))).1
      match grindFound sp with
      | none => ∀ n < 1024 * 512 * 64, passes n = false
      | some x => ∃ n < 1024 * 512 * 64,
          x = LeanVM.Prover.nonceOf n ∧ passes n = true ∧ ∀ i < n, passes i = false

/-- **The proof-of-work search of the WHIR prover**, in C3.06's fixed text. -/
theorem grindSearch [Host] : Deployment.C3.Target.C306GrindSearch := by
  intro k kg kd kn kc kr kf rt S0 Sw S tb cell off hk hg hd hn hc hr hf hC hS0 hSw hcl hA hB
  obtain ⟨hcall, hlabel, hspec, hfound⟩ :=
    Deployment.C3.grindSearch k kg kd kn kc kr kf rt S0 Sw S tb cell off hk hg hd hn hc hr hf hC hS0 hSw hcl hA hB
  -- Generalize the search first: elaborating a term whose type is a `match` on `grindFound sp` runs the search.
  generalize grindFound = found at hfound ⊢
  refine ⟨hcall, hlabel, hspec, fun sp => ?_⟩
  have h := hfound sp
  revert h
  cases found sp <;> exact id

#guard_axioms grindSearch

end Deployment.C3.Target
