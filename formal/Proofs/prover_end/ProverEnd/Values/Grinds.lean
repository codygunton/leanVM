import ProverAsm.Model.Transcript.Prover
import Bridge.ProverAsm.Statement.Whir.Follows
import ProverAsm.Heavy

/-!
# The grinds of the verifier's opening

`grindsOk_opening`: each proof of work in the verifier's ring switching and stacked opening is of `1` to `63` bits, so the model of the prover's state makes the specification's proof along it (`proveFrom_intoProof`).
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Model.Transcript (GrindsOk)

section
variable {α β : Type}

theorem GrindsOk.bind {f : α → VerifierProgram β} (hf : ∀ a, GrindsOk (f a)) {P : VerifierProgram α} (h : GrindsOk P) : GrindsOk (P.bind f) := by
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read _ ih => exact fun x ↦ ih x (h x)
  | sample _ ih => exact fun x ↦ ih x (h x)
  | grind _ _ ih => exact ⟨h.1, h.2.1, ih h.2.2⟩
  | commit _ _ _ _ ih => exact ih h
  | query _ _ _ ih => exact fun r ↦ ih r (h r)

theorem grindsOk_ret (a : α) : GrindsOk (VerifierProgram.ret a) := trivial

theorem grindsOk_require (c : Prop) [Decidable c] : GrindsOk (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem grindsOk_read : GrindsOk VerifierProgram.readScalar := fun _ ↦ trivial

theorem grindsOk_sample : GrindsOk VerifierProgram.sampleChallenge := fun _ ↦ trivial

theorem grindsOk_reads : ∀ n : Nat, GrindsOk (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_reads n)) grindsOk_read

theorem grindsOk_samples : ∀ n : Nat, GrindsOk (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_samples n)) grindsOk_sample

theorem grindsOk_work {b : Nat} (h : b < 64) : GrindsOk (VerifierProgram.grindProofOfWork b) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨Nat.pos_of_ne_zero ‹_›, h, trivial⟩

theorem grindsOk_commitment (h w r : Nat) : GrindsOk (VerifierProgram.readCommitment h w r) := trivial

theorem grindsOk_queries (i : Nat) (ps : List Nat) : GrindsOk (VerifierProgram.queryOpenings i ps) := fun _ ↦ trivial

theorem grindsOk_sampleQueries (depth : Nat) : ∀ fuel remaining : Nat, GrindsOk (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_sampleQueries depth fuel _)) grindsOk_sample

theorem grindsOk_round (count : Nat) (claim : E) : ∀ mode : Option E, GrindsOk (sumcheckRoundPoly count claim mode)
  | none => GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_reads _)) grindsOk_read
  | some _ => GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_reads _)

theorem grindsOk_sumcheck (count : Nat) : ∀ (modes : List (Option E)) (claim : E), GrindsOk (sumcheck claim count modes)
  | [], _ => trivial
  | _ :: modes, _ => by
    unfold sumcheck
    exact GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_sumcheck count modes _)) grindsOk_sample) (grindsOk_round _ _ _)

end

/-- The levels of the WHIR opening. -/
theorem grindsOk_levels (logN folds : Nat) (weight : List E → E) : ∀ (ls : List Whir.Level) (i : Nat) (s : WhirState), GrindsOk (whirLevels logN folds weight i ls s)
  | [], _, _ => trivial
  | level :: [], i, s => by
    unfold whirLevels
    refine GrindsOk.bind (fun _ ↦ ?_) (grindsOk_sumcheck _ _ _)
    refine GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact grindsOk_require _
    · exact grindsOk_sumcheck _ _ _
    · exact grindsOk_require _
    · exact grindsOk_queries _ _
    · exact grindsOk_sampleQueries _ _ _
    · exact grindsOk_work (by decide)
    · exact grindsOk_reads _
  | level :: next :: rest, i, s => by
    unfold whirLevels
    refine GrindsOk.bind (fun _ ↦ ?_) (grindsOk_sumcheck _ _ _)
    refine GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact grindsOk_levels logN folds weight (next :: rest) _ _
    · exact grindsOk_queries _ _
    · exact grindsOk_sample
    · exact grindsOk_sampleQueries _ _ _
    · exact grindsOk_work (by decide)
    · exact grindsOk_read
    · exact grindsOk_samples _
    · exact grindsOk_commitment _ _ _

attribute [local irreducible] whirLevels in
theorem grindsOk_whir (μ ρ : Nat) (target : E) (weight : List E → E) : GrindsOk (verifyWhir μ ρ target weight) := by
  unfold verifyWhir
  refine GrindsOk.bind (fun _ ↦ grindsOk_levels _ _ _ _ _ _) ?_
  cases Whir.ladder μ ρ <;> trivial

attribute [local irreducible] verifyWhir in
theorem grindsOk_stacked (μ ρ : Nat) (claims : List StackClaim) : GrindsOk (verifyStackedOpening μ ρ claims) := by
  unfold verifyStackedOpening
  exact GrindsOk.bind (fun _ ↦ GrindsOk.bind (fun _ ↦ grindsOk_whir _ _ _ _) grindsOk_sample) (grindsOk_require _)

attribute [local irreducible] verifyStackedOpening GrindsOk VerifierProgram.sampleChallenges in
/-- **The opening's grinds** are of `1` to `63` bits. -/
theorem grindsOk_opening (μ ρ : Nat) (layout : Layout) (point slices : List E) (rest : List LeanVM.Prover.ClaimDesc) : GrindsOk (ProverAsm.Statement.Whir.openingProgram μ ρ layout point slices rest) := by
  unfold ProverAsm.Statement.Whir.openingProgram ringSwitch
  exact GrindsOk.bind (fun _ ↦ grindsOk_stacked _ _ _) (GrindsOk.bind (fun _ ↦ grindsOk_ret _) (grindsOk_samples _))

#guard_axioms grindsOk_opening

end ProverEnd.Values
