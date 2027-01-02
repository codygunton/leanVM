module

public import ProverAsm.Model.KeccakGkr.Stage.ProveRet
public import ProverX64V3Clmul.KeccakGkr.Prove.TailModel
public import ProverAsm.Model.KeccakGkr.Stage.LayerAt
import ProverAsm.Model.KeccakGkr.Layer.Pack
import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# The honest prover's state inside the opening of the Keccak GKR

What the specification's opening (`openProve`, `Spec/Prover/Keccak.lean`) holds at a place inside it, for the contracts of the machine code that stop there. Each state is built from the specification's
own rounds (`openRound`, `openFold`):

- `openSteps r`: the batching challenge `γ` is drawn and `r` rounds of the sumcheck over the step are done;
- `openSlots r`: all rounds over the step, and `r` rounds of the sumcheck over the slot;
- `openSent`: the whole opening, with the 64 slices sent, and its result;
- `keccakStageRun`: the whole Keccak stage from the draw of `r_pi` on, with the opening as the result.

`openSent_moves`: `openSent` makes the moves of the specification's `openProve`. `openSteps_split` and `openSlots_split`: a later state of a sumcheck comes from each earlier one by the specification's rounds.
`open_eq_openSent`: the code's model returns it.
-/

namespace ProverAsm.Model.KeccakGkr.Stage

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)

@[expose] public section

/-- **The opening's data**: the committed column, the steps' log less 4, the last layer's claim, the equality table of the instance point, and the weights of the two claims there: the committed outputs' and
the input words'. -/
structure OpenInput where
  col : Nat → K
  P : Nat
  claim : KeccakClaim
  eq : Array E
  committedW : Nat → Nat → E
  blockW : Nat → Nat → E

/-- After some rounds over the step: `γ`, the challenges in the order of the draws, the two pairs of tables folded at them. -/
structure StepState where
  gamma : E
  rs : List E
  st : OpenState

/-- After some rounds over the slot: the end of the step rounds, the challenges, the 64 pairs of tables folded at them, one pair for a slice. -/
structure SlotState where
  steps : StepState
  rs : List E
  st : OpenState

namespace OpenInput

variable (i : OpenInput)

/-- The weights of the last layer's claim. -/
def inputW : Nat → Nat → E := slotWeightOf (eqKernel (i.claim.point.drop i.P)) i.claim.weights.toArray 0 keccakSegments

/-- Where the step sumcheck starts: the last claim's step weight with its sums, and the instance's equality table with the other two claims' sums, batched by `γ`. -/
def stepStart (gamma : E) : OpenState :=
  let h := i.P + 4
  let committedSums := LeanVM.Prover.KeccakGkr.stepSums i.col h i.committedW
  let blockSums := LeanVM.Prover.KeccakGkr.stepSums i.col h i.blockW
  let pack := eqTable (i.claim.point.take i.P)
  ⟨1, [(Array.ofFn (n := 2 ^ h) fun x ↦ i.claim.mu.getD (x.val % 16) 0 * pack.getD (x.val / 16) 0, LeanVM.Prover.KeccakGkr.stepSums i.col h i.inputW),
    (i.eq, Array.ofFn (n := 2 ^ h) fun x ↦ gamma * (committedSums.getD x.val 0 + gamma * blockSums.getD x.val 0))]⟩

/-- Where the slot sumcheck starts: for each slice `z` the batched weights and the slices of the 64 slots at the steps' point. -/
def slotStart (x : StepState) : OpenState :=
  let onInputs := ((x.st.pairs.getD 0 (#[], #[])).1).getD 0 0
  let onInstance := ((x.st.pairs.getD 1 (#[], #[])).1).getD 0 0
  let sl := sliceTable i.col (i.P + 4) x.rs
  ⟨1, (List.range 64).map fun z ↦
    (Array.ofFn (n := 64) fun o ↦ onInputs * i.inputW o.val z + onInstance * x.gamma * (i.committedW o.val z + x.gamma * i.blockW o.val z),
      Array.ofFn (n := 64) fun o ↦ (sl.getD o.val #[]).getD z 0)⟩

/-- **The prover of the opening after `r` rounds over the step.** -/
def openSteps (r : Nat) : Script StepState :=
  Script.sampleE.bind fun gamma ↦ (sumcheckBy openRound openFold (List.replicate r none) (i.stepStart gamma)).bind fun y ↦ .ret ⟨gamma, y.1, y.2⟩

/-- **The prover of the opening after all rounds over the step and `r` rounds over the slot.** -/
def openSlots (r : Nat) : Script SlotState :=
  (i.openSteps (i.P + 4)).bind fun x ↦ (sumcheckBy openRound openFold (List.replicate r none) (i.slotStart x)).bind fun y ↦ .ret ⟨x, y.1, y.2⟩

end OpenInput

/-- **The specification's prover after the table sumcheck to the end of the Keccak stage** (`honestScript`, its public-input phase and `keccakPhaseProve`), with the opening as the result: `r_pi` is drawn; the
words' challenges give the claims on the `KECCAK` table's outputs and inputs; the reduction is on the committed column `col` at the table's point. `c` is the table's claim. -/
def keccakStageRun (col : Nat → K) (τ : Nat) (c : List E × List E) : Script Opening :=
  Script.sampleE.bind fun _ ↦
  (Script.follow (keccakClaims ((List.range keccakOutputWords).map fun w ↦ c.2.getD (keccakOut + w) 0) ((List.range keccakInputWords).map fun v ↦ c.2.getD (keccakInw + v) 0))).bind fun r ↦
  keccakProveRet col (τ - 4) c.1 r.1 r.2

/-- The 64 slices at the whole point: what is left of each slice's table. -/
def SlotState.slices (x : SlotState) : List E := x.st.pairs.map fun p ↦ p.2.getD 0 0

/-- The opening's result: the point, the steps' challenges and then the slots', with the slices there. -/
def SlotState.opening (x : SlotState) : Opening := ⟨x.steps.rs ++ x.rs, x.slices⟩

/-- **The whole opening**: after the six rounds over the slot the 64 slices are sent. -/
def OpenInput.openSent (i : OpenInput) : Script Opening :=
  (i.openSlots qkeccakSlotBits).bind fun x ↦ (Script.sendList x.slices).bind fun _ ↦ .ret x.opening

/-- **The code's table of step rows**, `n` rows of four: the two weights and then the two sums. -/
def StepState.rows (n : Nat) (x : StepState) : List E :=
  let p := x.st.pairs.getD 0 (#[], #[]); let q := x.st.pairs.getD 1 (#[], #[])
  (List.range n).flatMap fun t ↦ [p.1.getD t 0, q.1.getD t 0, p.2.getD t 0, q.2.getD t 0]

/-- **The code's tables over `n` slots**, 64 entries a slot: the slices, and the weights. -/
def SlotState.slotSlices (n : Nat) (x : SlotState) : List E := (List.range n).flatMap fun o ↦ x.st.pairs.map fun p ↦ p.2.getD o 0
def SlotState.slotWeights (n : Nat) (x : SlotState) : List E := (List.range n).flatMap fun o ↦ x.st.pairs.map fun p ↦ p.1.getD o 0

end

public section

variable {i : OpenInput}

/-- **`openSent` is the specification's opening**, with its result. -/
theorem openSent_eq : i.openSent = Script.sampleE.bind fun gamma ↦
    openProveRet i.col i.P i.claim i.eq (LeanVM.Prover.KeccakGkr.stepSums i.col (i.P + 4) i.committedW) i.committedW i.blockW gamma := by
  simp only [OpenInput.openSent, OpenInput.openSlots, OpenInput.openSteps, Script.bind_assoc, Script.ret_bind]
  rfl

/-- **The moves of `openSent` are those of the specification's `openProve`.** -/
theorem openSent_moves : i.openSent.bind (fun _ ↦ .ret ()) = Script.sampleE.bind fun gamma ↦
    openProve i.col i.P i.claim i.eq (LeanVM.Prover.KeccakGkr.stepSums i.col (i.P + 4) i.committedW) i.committedW i.blockW gamma := by
  rw [openSent_eq, Script.bind_assoc]
  exact congrArg _ (funext fun gamma ↦ openProveRet_moves _ _ _ _ _ _ _ gamma)

/-- **More rounds over the step come from fewer**, by the specification's rounds. -/
theorem openSteps_split (r s : Nat) : i.openSteps (r + s) = (i.openSteps r).bind fun x ↦
    (sumcheckBy openRound openFold (List.replicate s none) x.st).bind fun y ↦ .ret ⟨x.gamma, x.rs ++ y.1, y.2⟩ := by
  simp only [OpenInput.openSteps, List.replicate_add, Layer.sumcheckBy_append, Script.bind_assoc, Script.ret_bind]

/-- **More rounds over the slot come from fewer.** -/
theorem openSlots_split (r s : Nat) : i.openSlots (r + s) = (i.openSlots r).bind fun x ↦
    (sumcheckBy openRound openFold (List.replicate s none) x.st).bind fun y ↦ .ret ⟨x.steps, x.rs ++ y.1, y.2⟩ := by
  simp only [OpenInput.openSlots, List.replicate_add, Layer.sumcheckBy_append, Script.bind_assoc, Script.ret_bind]

/-- **`openSteps r` has `r` challenges.** -/
theorem openSteps_length {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : StepState} (h : drive (i.openSteps r) sp pf = some (x, sp', pf')) : x.rs.length = r := by
  simp only [OpenInput.openSteps, drive_bind] at h
  obtain ⟨⟨c, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp2, pf2⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have := drive_sumcheck_length _ _ _ _ hy
  cases h
  simpa using this

/-- **`openSlots r` has a point over the steps and `r` challenges more.** -/
theorem openSlots_length {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : SlotState} (h : drive (i.openSlots r) sp pf = some (x, sp', pf')) :
    x.steps.rs.length = i.P + 4 ∧ x.rs.length = r := by
  simp only [OpenInput.openSlots, drive_bind] at h
  obtain ⟨⟨s, sp1, pf1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp2, pf2⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have hs := openSteps_length hs
  have := drive_sumcheck_length _ _ _ _ hy
  cases h
  exact ⟨hs, by simpa using this⟩

/-- **The stage's moves are the specification's**: `r_pi`, and then `keccakPhaseProve` on the `KECCAK` table's claim. -/
theorem keccakStageRun_moves (cols : Array (Array K)) (τ : Nat) (ev : List (List E × List E)) :
    (keccakStageRun (fun n ↦ (cols.getD qkeccak #[]).getD n 0) τ (ev.getD opKeccak ([], []))).bind (fun _ ↦ .ret ()) = Script.sampleE.bind fun _ ↦ keccakPhaseProve τ cols ev := by
  simp only [keccakStageRun, keccakPhaseProve, Script.bind_assoc]
  refine congrArg _ (funext fun _ ↦ congrArg _ (funext fun r ↦ ?_))
  simp only [keccakProveRet, keccakProve, Script.bind_assoc, openProveRet_moves]

/-- **The claims at the instance point as the code holds them**: the two sums of a step side by side, and the two tables of slot weights. They are the specification's. -/
structure InstanceAt (i : OpenInput) (a : AtInstance) : Prop where
  size : a.sums.size = 2 ^ (i.P + 4) * 2
  sums : ∀ x < 2 ^ (i.P + 4), a.sums.getD (2 * x) 0 = (LeanVM.Prover.KeccakGkr.stepSums i.col (i.P + 4) i.committedW).getD x 0 ∧
    a.sums.getD (2 * x + 1) 0 = (LeanVM.Prover.KeccakGkr.stepSums i.col (i.P + 4) i.blockW).getD x 0
  sizes : a.committedWeights.size = 4096 ∧ a.blockWeights.size = 4096
  weights : ∀ o < 64, ∀ z < 64, a.committedWeights.getD (64 * o + z) 0 = i.committedW o z ∧ a.blockWeights.getD (64 * o + z) 0 = i.blockW o z

/-- **The code's model of `open` returns `openSent`**, from the specification's claims at the instance point. -/
theorem open_eq_openSent {committed : Array K} {a : AtInstance} (hP : 5 ≤ i.P) (hc : i.col = fun n ↦ committed.getD n 0) (heq : i.eq.size = 2 ^ (i.P + 4)) (h : InstanceAt i a) :
    «open» (shapeOf i.P) committed i.claim i.eq a = i.openSent := by
  rw [openSent_eq, open_eq_ret i.P hP committed i.claim i.eq heq a _ i.committedW i.blockW (fun x hx ↦ (h.sums x hx).1) (fun x hx ↦ hc ▸ (h.sums x hx).2)
    (fun o ho z hz ↦ (h.weights o ho z hz).1) (fun o ho z hz ↦ (h.weights o ho z hz).2), hc]

/-- **`AtInstance::new` gives them**, for weights of the layer's output at `first` and of the input words in `bw`. -/
theorem instanceAt_new {committed : Array K} {first : KeccakClaim} {bw : Array E} (hP : 5 ≤ i.P) (hc : i.col = fun n ↦ committed.getD n 0) (hbs : bw.size = 4096)
    (hcw : ∀ o < 64, ∀ z < 64, (slotWeights (shapeOf i.P) first 1 ((shapeOf i.P).segments - 1)).getD (64 * o + z) 0 = i.committedW o z)
    (hbw : ∀ o < 64, ∀ z < 64, bw.getD (64 * o + z) 0 = i.blockW o z) : InstanceAt i (AtInstance.new (shapeOf i.P) committed first bw) := by
  have hcs : (slotWeights (shapeOf i.P) first 1 ((shapeOf i.P).segments - 1)).size = 4096 := by
    rw [size_slotWeights, slotLog_shapeOf]; rfl
  refine ⟨by rw [AtInstance.new, size_stepSums, n_shapeOf]; rfl, fun x hx ↦ ?_, ⟨hcs, hbs⟩, fun o ho z hz ↦ ⟨hcw o ho z hz, hbw o ho z hz⟩⟩
  obtain ⟨h0, h1⟩ := atInstance_sums i.P hP committed _ _ hcs hbs hx
  rw [hc]
  exact ⟨h0.trans (stepSumsSpec_congr _ _ hcw hx), h1.trans (stepSumsSpec_congr _ _ hbw hx)⟩

#guard_axioms openSent_moves
#guard_axioms keccakStageRun_moves
#guard_axioms openSteps_split
#guard_axioms openSlots_split
#guard_axioms openSteps_length
#guard_axioms openSlots_length
#guard_axioms open_eq_openSent
#guard_axioms instanceAt_new

end

end ProverAsm.Model.KeccakGkr.Stage
