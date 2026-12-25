module

public import ProverAsm.Commit.X64.Keep.EntrySource
public import ProverAsm.Commit.X64.Keep.Placed
public import ProverAsm.Commit.X64.Ood.Placed
public import ProverAsm.Runtime.X64.ReservePcs
public import ProverX64V3Clmul.Ntt.Deep.Budget
public import ProverX64V3Clmul.Ntt.Replicate.Contract
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import ProverX64V3Clmul.Ntt.Transform.SpecCallees
public import ProverX64V3Clmul.Ntt.Transpose.Contract

/-!
# The stacks of `commit_keeping` and `ood_sample`

`commit_keeping`, `standard`, `transform`, the Merkle sink and `ood_sample` state their contracts for any stacks that
meet some bounds. Here each stack has a value, all from `S0`, the bytes a call into the runtime may use:

- the sink: `absorbStack S0`, `S0 + 36392` from `280` bytes on;
- `transform`: `transformStack S0`, its deep pass's budget (`deepSt`), whose claims call the sink;
- the fragments `commit_keeping` and `ood_sample`: `commitStack S0`, `8` bytes more for a callee's return address:
  `S0 + 37336` from `280` bytes on, below `46824` while `S0` is at most `9487`.

`commit_bounds` proves every bound at these values: those `keep_spec_of_sink` takes, those of `standard` and
`ood_spec_placed`, those of `transform`'s callees (`transform_spec_ho`), and that every job's claims fit the workers'
stack `Sw` when the deep pass's do. `transformStacks_at` gives `TransformStacks`, the bounds `transform_spec_callees`
takes, at the same values.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Commit.X64.Keep
open ProverX64V3Clmul.Ntt
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack)

@[expose] public section

/-- `transform`'s stack, with `S0` bytes for the runtime: its deep pass's, whose claims call the sink. -/
abbrev transformStack (S0 : Nat) : Nat := Deep.deepSt S0 (absorbStack S0)

/-- The fragments' stack below `cpu::prove_execution`'s frame, with `S0` bytes for the runtime. -/
abbrev commitStack (S0 : Nat) : Nat := transformStack S0 + 8

/-- A stack that holds the gathered passes' claims, with `S0` bytes for the runtime: at least their own
`Gathered.gatheredStack S0`. -/
abbrev gatheredStack (S0 : Nat) : Nat := S0 + 2384

/-- The larger of the budgets of `transform`'s closures for the runtime: the allocator's with
`do_reserve_and_handle`'s frames above it. -/
abbrev closureStack (S0 : Nat) : Nat := S0 + ProverAsm.Runtime.X64.ReservePcs.Rf

/-- `commit_keeping`'s stack in numbers. -/
theorem commitStack_eq (S0 : Nat) : commitStack S0 = max S0 280 + 37336 := by
  simp only [commitStack, transformStack, Deep.deepSt, Deep.deepSd, absorbStack, drainFrame, Absorb.fsz,
    ProverAsm.Statement.Keccak.leafHashStack, ProverAsm.Statement.Keccak.hashManyStack,
    ProverAsm.Statement.Keccak.keccakFStack]
  omega

/-- **The stack bounds of `commit_keeping` and `ood_sample` hold together**, at `commitStack S0` for both, for every
runtime budget `S0`, the workers' stack `Sw` at least the deep pass's claims'. In order: `commitStack S0` below `46824`
bytes for an `S0` of at most `9487`; `keep_spec_of_sink`'s jump table, sink, `transform` and fragment; `standard`;
`ood_spec_placed`'s claims, `mle_eval_par`, `duplex` and fragment; `transform_spec_ho`'s budgets (`__tls_get_addr`
and the futex wake with `S0`, the transpose's closure, the gathered passes', the deep pass's and `replicate`'s); and
each job's claims within `S0` to `Sw`, where `RuntimeContracts` gives `drain`'s contract. -/
theorem commit_bounds [Kraken.Labels] {S0 Sw : Nat} (hSw : Deep.deepSd S0 (absorbStack S0) ≤ Sw) :
    (S0 ≤ 9487 → commitStack S0 < 46824) ∧
    (0 < gatheredJt.2.length ∧ absorbStack S0 ≤ absorbStack S0 ∧
      TransformFits (transformStack S0) (absorbStack S0) ∧ transformStack S0 + 8 ≤ commitStack S0) ∧
    standardStack S0 + 8 ≤ commitStack S0 ∧
    (claimStack S0 ≤ Sw ∧ closedStack S0 ≤ transformStack S0 ∧
      duplexStack + ProverAsm.Transcript.X64Tier.SampleVec.frameSize ≤ transformStack S0) ∧
    (S0 + Transform.fsz ≤ transformStack S0 ∧
      Transpose.tlmStack (closureStack S0) + drainFrame + 8 + Transform.fsz ≤ transformStack S0 ∧
      S0 + 8 + Transform.fsz ≤ transformStack S0 ∧
      gatheredStack S0 + drainFrame + 8 + Transform.fsz ≤ transformStack S0 ∧
      Deep.Sres S0 ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 (absorbStack S0) ∧
      Deep.deepSd S0 (absorbStack S0) + drainFrame + 8 + Transform.fsz ≤ transformStack S0 ∧
      S0 + 176 ≤ transformStack S0 - Transform.fsz ∧
      Replicate.replStack S0 + drainFrame + 176 ≤ transformStack S0 - Transform.fsz) ∧
    ∀ Sd ∈ [claimStack S0, Transpose.tlmStack (closureStack S0), gatheredStack S0, Deep.deepSd S0 (absorbStack S0),
      absorbStack S0 + 32, Replicate.replStack S0], S0 ≤ Sd ∧ Sd ≤ Sw := by
  have hS := commitStack_eq S0
  have hc := (ProverX64V3Clmul.Mle.EvalPar.closed_budget S0).2.2.2.2.2.2.2
  have hj : 0 < gatheredJt.2.length := by rw [gatheredJt_length]; decide
  have hA : absorbStack S0 = max S0 280 + 36392 := by
    simp only [absorbStack, Absorb.fsz, ProverAsm.Statement.Keccak.leafHashStack,
      ProverAsm.Statement.Keccak.hashManyStack, ProverAsm.Statement.Keccak.keccakFStack]
    omega
  have hT : transformStack S0 = max S0 280 + 37328 := by
    simp only [commitStack] at hS
    omega
  have hD : Deep.deepSd S0 (absorbStack S0) = max S0 280 + 36552 := by
    have h1 : S0 ≤ max S0 280 := Nat.le_max_left _ _
    have h2 : 280 ≤ max S0 280 := Nat.le_max_right _ _
    rw [Deep.deepSd, hA]
    generalize max S0 280 = M at h1 h2 ⊢
    rw [Nat.max_eq_right (show 2032 ≤ M + 36392 + 160 by omega),
      Nat.max_eq_right (show S0 + 1896 ≤ M + 36392 + 160 by omega)]
  have hSc : Deep.deepSc S0 (absorbStack S0) = max S0 280 + 36392 := by
    have : Deep.deepSc S0 (absorbStack S0) = Deep.deepSd S0 (absorbStack S0) - 160 := rfl
    omega
  rw [hD] at hSw
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [hc, hD, hSc]
  simp only [TransformFits, hS, hT, hA, standardStack, ProverX64V3Clmul.Field.Inv.invStack,
    ProverX64V3Clmul.Field.Inv.invFrame, claimStack, duplexStack, ProverAsm.Transcript.X64Tier.SampleVec.frameSize,
    Transform.fsz, Transpose.tlmStack, Transpose.tlmFrame, closureStack, ProverAsm.Runtime.X64.ReservePcs.Rf,
    drainFrame, gatheredStack, Deep.Sres, Replicate.replStack, Replicate.replFrame]
  refine ⟨fun h0 ↦ ?_, ⟨hj, ?_⟩, ?_⟩ <;> omega

/-- **`transform_spec_callees`' stack bounds hold** at `transformStack S0` and `absorbStack S0`, the workers' stack `Sw`
at least the deep pass's claims', as in `commit_bounds`. -/
theorem transformStacks_at [Kraken.Labels] {S0 Sw : Nat} (hSw : Deep.deepSd S0 (absorbStack S0) ≤ Sw) :
    Transform.TransformStacks S0 (transformStack S0) (absorbStack S0) Sw := by
  have h1 : absorbStack S0 + 160 ≤ Deep.deepSd S0 (absorbStack S0) := by unfold Deep.deepSd; omega
  refine .of_fits ?_ ?_ (by omega)
  · unfold TransformFits transformStack Deep.deepSt drainFrame; omega
  · unfold absorbStack; omega

end

#guard_axioms commit_bounds
#guard_axioms transformStacks_at

end ProverAsm.Commit.X64
