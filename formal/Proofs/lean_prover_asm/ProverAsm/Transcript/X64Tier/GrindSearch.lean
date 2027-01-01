module

public import ProverAsm.Transcript.X64Tier.GrindSearchStatement
public import ProverAsm.Transcript.X64Tier.Callees
public import ProverAsm.Model.Transcript.Grind
import ProverAsm.Heavy

/-!
# The proof-of-work search of the WHIR prover (x86-64)

`grindSearch` proves `C306GrindSearch`. The two call directives come from the blocks of the ingested code that hold them
(`call_siteA`, `call_siteB`), the contract from `grind_alloc_of_runtime`, and the least nonce from the model's search
(`searchM_eq`, `firstWith`).
-/

namespace Deployment.C3

open NativeRustcX64 ProverAsm.Model.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

public section

/-- The first call of `grind`, in block 557. -/
theorem call_siteA :
    ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code[3209]? = some grindCall :=
  b557_in_code.getElem?_of (i := 1) (by decide +kernel) (by decide +kernel)

/-- The second call of `grind`, in block 1533. -/
theorem call_siteB :
    ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code[7697]? = some grindCall :=
  b1533_in_code.getElem?_of (i := 2) (by decide +kernel) (by decide +kernel)

/-- No number of the range passes if `firstWith` finds none. -/
theorem firstWith_none {p : Nat → Bool} : ∀ {c n : Nat}, firstWith p n c = none → ∀ i, n ≤ i → i < n + c → p i = false
  | 0, _, _, _, h1, h2 => absurd h2 (by omega)
  | c + 1, n, h, i, h1, h2 => by
    rw [firstWith] at h
    split at h
    · cases h
    · next hp =>
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact Bool.eq_false_iff.mpr hp
      · exact firstWith_none h i h3 (by omega)

/-- What `firstWith` finds is the least number of the range that passes. -/
theorem firstWith_some {p : Nat → Bool} {x : Nat} : ∀ {c n : Nat}, firstWith p n c = some x →
    n ≤ x ∧ x < n + c ∧ p x = true ∧ ∀ i, n ≤ i → i < x → p i = false
  | 0, _, h => nomatch h
  | c + 1, n, h => by
    rw [firstWith] at h
    split at h
    · next hp =>
      cases h
      exact ⟨Nat.le_refl _, by omega, hp, fun i h1 h2 => absurd h2 (by omega)⟩
    · next hp =>
      obtain ⟨h1, h2, h3, h4⟩ := firstWith_some h
      refine ⟨by omega, by omega, h3, fun i h5 h6 => ?_⟩
      rcases Nat.eq_or_lt_of_le h5 with rfl | h7
      · exact Bool.eq_false_iff.mpr hp
      · exact h4 i h7 h6

/-- The search of `grind`'s contract is `firstWith` on the nonces below `1024 * 512 * 64`. -/
theorem grindFound_firstWith (sp : Sponge) :
    grindFound sp = (firstWith (fun n => powOk 17
      (Id.run (absorbNonce (m := Id) keccakF1600 sp (LeanVM.Prover.nonceOf n))).1) 0 (1024 * 512 * 64)).map
        LeanVM.Prover.nonceOf := by
  rw [grindFound, LeanVM.Prover.findNonceM, searchM_eq, show LeanVM.Prover.grindTries = 1024 * 512 * 64 by decide,
    show Whir.queryGrindingBits = 17 from rfl]

/-- **The proof-of-work search of the WHIR prover**: `C306GrindSearch`. -/
theorem grindSearch [Host] : C306GrindSearch := by
  intro k kg kd kn kc kr kf rt S0 Sw S tb cell off hk hg hd hn hc hr hf hC hS0 hSw hcl hA hB
  refine ⟨fun i hi => ?_, hg.label (j := 0) rfl,
    ProverAsm.Transcript.X64Tier.Callees.grind_alloc_of_runtime hg hd hn hc hr hf hC hS0 hSw hcl hA hB, fun sp => ?_⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact hk.1.getElem?_of (n := k + 3209) call_siteA (Eq.refl _)
    · rw [List.mem_singleton.mp hi]
      exact hk.1.getElem?_of (n := k + 7697) call_siteB (Eq.refl _)
  · intro passes
    rw [grindFound_firstWith]
    generalize 1024 * 512 * 64 = N
    cases h : firstWith passes 0 N with
    | none => exact fun n hn => firstWith_none h n (Nat.zero_le _) (by omega)
    | some x =>
      obtain ⟨-, h2, h3, h4⟩ := firstWith_some h
      exact ⟨x, by omega, rfl, h3, fun i hi => h4 i (Nat.zero_le _) hi⟩

end

#guard_axioms call_siteA
#guard_axioms call_siteB
#guard_axioms grindFound_firstWith
#guard_axioms grindSearch

end Deployment.C3
