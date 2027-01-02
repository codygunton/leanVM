module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.CutState
import ProverAsm.Model.KeccakGkr.Stage.Follows
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
import ProverX64V3Clmul.KeccakGkr.StepSums.Job
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.AddRoot.Store

/-!
# A round of `open` over the step, in the specification (x86-64)

- `nextStep`: the state after the challenge; `openSteps_next`: one round sends `zeroOf` and `infOf` and draws the challenge;
- `openSteps_ground`: no challenge of a grind waits after a round; `openSteps_sent`: a round sends `48` bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.Statement.Transcript
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The state after a round over the step at the challenge `ch`. -/
def nextStep (x : StepState) (ch : E) : StepState := ⟨x.gamma, x.rs ++ [ch], openFold x.st ch⟩

/-- The sponge after a round's two values. -/
def sentRound (x : StepState) (sp : Sponge) : Sponge := observed (observed sp (zeroOf x.st)) (infOf x.st)

/-- The proof after them. -/
def sentProof (x : StepState) (pf : List UInt8) : List UInt8 := pf ++ (zeroOf x.st).toBytes ++ (infOf x.st).toBytes

end

public section

variable {i : OpenInput} {r : Nat} {x : StepState} {sp sp' : Sponge} {pf pf' : List UInt8}

theorem wire_openRound (st : OpenState) : wire none (openRound st) = [zeroOf st, infOf st] := by
  have h := ProverAsm.Model.KeccakGkr.Stage.length_openRound st
  unfold zeroOf infOf
  match openRound st, h with
  | [_, _, _], _ => rfl

/-- **A round sends the two values and draws the challenge.** -/
theorem openSteps_next (h : drive (i.openSteps r) sp pf = some (x, sp', pf')) :
    drive (i.openSteps (r + 1)) sp pf = some (nextStep x (sampled (sentRound x sp')).1, (sampled (sentRound x sp')).2, sentProof x pf') := by
  rw [ProverAsm.Model.KeccakGkr.Stage.openSteps_split, drive_bind, h]
  show drive (((Script.sendList (wire none (openRound x.st))).bind _).bind _) sp' pf' = _
  rw [wire_openRound]
  rfl

/-- **No challenge of a grind waits after the rounds.** -/
theorem openSteps_ground (h : drive (i.openSteps r) sp pf = some (x, sp', pf')) : sp'.ground = none := by
  rw [OpenInput.openSteps, drive_bind] at h
  exact ProveLayer.Round.drive_ground _ h (ProverAsm.Transcript.X64Tier.sampled_ground sp)

/-- **A round sends `48` bytes.** -/
theorem openSteps_sent : ∀ {r : Nat} {x : StepState} {sp' : Sponge} {pf' : List UInt8}, drive (i.openSteps r) sp pf = some (x, sp', pf') → pf'.length = pf.length + 48 * r
  | 0, _, _, _, h => by cases h; rfl
  | r + 1, _, _, _, h => by
    have h0 := h
    rw [ProverAsm.Model.KeccakGkr.Stage.openSteps_split, drive_bind] at h0
    obtain ⟨⟨y, sp1, pf1⟩, h1, -⟩ := Option.bind_eq_some_iff.1 h0
    have h2 := openSteps_next h1
    rw [h] at h2
    have e := congrArg (fun z ↦ z.map fun z ↦ z.2.2) h2
    simp only [Option.map_some, Option.some.injEq] at e
    rw [e, sentProof, List.length_append, List.length_append, StepSums.toBytes_length, StepSums.toBytes_length, openSteps_sent h1]
    omega

end

#guard_axioms openSteps_next
#guard_axioms openSteps_sent

end ProverX64V3Clmul.KeccakGkr.OpenFn
