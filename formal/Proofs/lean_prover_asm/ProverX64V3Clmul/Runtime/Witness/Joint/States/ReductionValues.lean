import ProverX64V3Clmul.Runtime.Witness.Joint.States.RebuildBytes
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ColumnWritten
import ProverAsm.Model.Bus.Length
import ProverAsm.Model.KeccakGkr.Stage.InputWeights
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Heavy

/-!
# The run of the Keccak reduction

**`keccak_run`**: for the witness of the example, the Keccak reduction has a run from each sponge. It sends 1235 scalars (`sends_keccak`): one for the committed part, 95 in each of the twelve layers, and 94 in the opening. Its value is a point of
15 coordinates and 64 slices.
-/

namespace ProverAsm.Witness.ReductionCut

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.BusCut ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw

set_option maxRecDepth 100000

/-! ## What is sent -/

theorem wire_some {x : E} {c : List E} {n : Nat} (h : c.length = n + 1) : (wire (some x) c).length = n := by rw [wire, List.length_drop, h]; rfl
theorem wire_none {c : List E} {n : Nat} (h : c.length = n + 2) : (wire none c).length = n + 1 := by rw [wire, List.length_cons, List.length_drop, h]; rfl

/-- The scalars of a layer: the 47 of the skip, two for each coordinate of the claim's point, three for each of the 11 position bits, and the three values. -/
theorem sends_layer (col : Nat → K) (P d : Nat) (claim : KeccakClaim) : Sends (47 + 2 * claim.point.length + 36) (layerProve col P d claim) fun c ↦ c.point.length = claim.point.length := by
  unfold layerProve
  dsimp only
  refine Sends.mono (n := 47 + (0 + (2 * claim.point.length + (33 + (3 + (0 + 0)))))) ?_ (by omega) fun _ h ↦ h
  refine Sends.bind ((sends_sendList _).mono (length_gCoeffs ..) fun _ h ↦ h) fun _ _ ↦ ?_
  refine Sends.bind sends_sampleE fun t _ ↦ ?_
  refine Sends.bind (Q := fun r ↦ r.1.length = claim.point.length) ?_ fun pk hpk ↦ ?_
  · have := sends_sumcheck (c := 2) (round := packRound (sumE (keccakInstanceWeights (keccakLayerPoint t))) claim.weights.toArray) (fold := packFold) (fun _ _ ↦ True) (fun m ↦ ∃ x, m = some x)
      (fun _ m st _ ⟨x, hx⟩ ↦ by rw [hx]; exact wire_some (length_packRound ..)) (fun _ _ _ _ ↦ trivial) (claim.point.map some) (packStart (layerMasks col P (11 - d)) (keccakInstanceWeights (keccakLayerPoint t)) claim.point)
      (fun m hm ↦ by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
        exact ⟨x, rfl⟩) trivial
    rw [List.length_map] at this
    exact this.mono rfl fun _ h ↦ h.1
  refine Sends.bind (Q := fun _ ↦ True) ?_ fun pos _ ↦ ?_
  · have := sends_sumcheck (c := 3) (round := posRound (sumE (keccakInstanceWeights (keccakLayerPoint t)))) (fold := posFold) (fun _ _ ↦ True) (fun m ↦ m = none) (fun _ m st _ hx ↦ by rw [hx]; exact wire_none (length_posRound ..))
      (fun _ _ _ _ ↦ trivial) (List.replicate keccakLocalBits none) (posStart (pk.2.get 0) claim.weights.toArray) (fun m hm ↦ List.eq_of_mem_replicate hm) trivial
    rw [List.length_replicate] at this
    exact this.mono rfl fun _ _ ↦ trivial
  exact Sends.bind (sends_sendList _) fun _ _ ↦ Sends.bind sends_sampleE fun _ _ ↦ .ret hpk

theorem sends_layersProve (col : Nat → K) (P k : Nat) : ∀ (ds : List Nat) (claim : KeccakClaim), claim.point.length = k → Sends ((47 + 2 * k + 36) * ds.length) (layersProve col P ds claim) fun c ↦ c.point.length = k
  | [], _, h => .ret h
  | d :: ds, claim, h => ((sends_layer col P d claim).bind fun c hc ↦ sends_layersProve col P k ds c (hc.trans h)).mono (by rw [h, List.length_cons, Nat.mul_succ]; omega) fun _ h ↦ h

theorem sends_openRounds (I : OpenState → Prop) (hI : ∀ st c, I st → I (openFold st c)) (n : Nat) (st : OpenState) (h : I st) : Sends (2 * n) (sumcheckBy openRound openFold (List.replicate n none) st) fun r ↦ r.1.length = n ∧ I r.2 := by
  have := sends_sumcheck (c := 2) (round := openRound) (fold := openFold) (fun _ st ↦ I st) (fun m ↦ m = none) (fun _ m st _ hx ↦ by rw [hx]; exact wire_none (length_openRound _)) (fun _ st c h ↦ hI st c h) (List.replicate n none) st
    (fun m hm ↦ List.eq_of_mem_replicate hm) h
  rwa [List.length_replicate] at this

/-- The scalars of the opening: two for each coordinate of the point, and the 64 slices. -/
theorem sends_open (col : Nat → K) (P : Nat) (claim : KeccakClaim) (eq committedSums : Array E) (cW bW : Nat → Nat → E) (gamma : E) :
    Sends (2 * (P + 4) + 76) (openProveRet col P claim eq committedSums cW bW gamma) fun o ↦ o.point.length = P + 10 ∧ o.slices.length = 64 := by
  have h6 : qkeccakSlotBits = 6 := by decide +kernel
  unfold openProveRet
  dsimp only
  refine Sends.mono (n := 2 * (P + 4) + (2 * qkeccakSlotBits + (64 + 0))) ?_ (by rw [h6]) fun _ h ↦ h
  refine Sends.bind (sends_openRounds (fun _ ↦ True) (fun _ _ _ ↦ trivial) (P + 4) _ trivial) fun y hy ↦ ?_
  refine Sends.bind (sends_openRounds (fun st ↦ st.pairs.length = 64) (fun st c h ↦ (List.length_map _).trans h) qkeccakSlotBits _ (by rw [List.length_map, List.length_range])) fun x hx ↦ ?_
  refine Sends.bind ((sends_sendList _).mono ((List.length_map _).trans hx.2) fun _ h ↦ h) fun _ _ ↦ .ret ⟨?_, (List.length_map _).trans hx.2⟩
  show (y.1 ++ x.1).length = _
  rw [List.length_append, hy.1, hx.1, h6]

/-- The scalars that the Keccak reduction sends here. -/
def redN : Nat := 24 * 1235

/-- **The scalars that the Keccak reduction sends**, for `2 ^ 9` instances. -/
theorem sends_keccak (col : Nat → K) (inst : List E) (hi : inst.length = 9) (output inputs : List E × E) :
    Sends 1235 (keccakProveRet col 5 inst output inputs) fun o ↦ o.point.length = 15 ∧ o.slices.length = 64 := by
  have h1 : keccakSegmentBits = 1 := by decide +kernel
  unfold keccakProveRet
  dsimp only
  refine Sends.mono (n := 0 + (1 + ((47 + 2 * 6 + 36) * (List.range' 0 12).length + (0 + (2 * (5 + 4) + 76))))) ?_ (by rw [List.length_range']) fun _ h ↦ h
  refine Sends.bind (sends_sampleN _) fun segment hs ↦ ?_
  refine Sends.bind (sends_sendE _) fun _ _ ↦ ?_
  refine Sends.bind (sends_layersProve col 5 6 (List.range' 0 12) _ ?_) fun claim _ ↦ ?_
  · show (inst.drop 4 ++ segment).length = 6
    rw [List.length_append, List.length_drop, hi, hs, h1]
  exact Sends.bind sends_sampleE fun _ _ ↦ sends_open _ _ _ _ _ _ _ _

/-! ## The run -/

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim} {sp4 : Sponge} {bytes : List UInt8}

theorem steps_zero (h : Honest W) : keccakSteps W = 0 := by unfold keccakSteps; rw [rows_of h]; rfl

/-- **The output claim's point has nine coordinates**, those of the `KECCAK` table. -/
theorem inst_len (V : RVals W z ps sp q s xi chi r o sp4 bytes) : o.inst.length = 9 := by
  obtain ⟨zs, rfl⟩ := V.out
  rw [(output_sizes zs _).1]
  have e : (lateV W z ps sp s xi chi).evals.getD opKeccak default = tableClaim chi (tabP (argsE W ps sp) s xi 5) := by
    show ((tablesOf (argsE W ps sp) s xi).map (tableClaim chi)).getD 5 default = _
    rw [tabs_eq, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by decide)]
    rfl
  rw [e]
  show (chi.take (W.layout.tableLogHeights.getD 5 0)).length = 9
  rw [V.base.honest.heights, List.length_take, V.chiLen]
  rfl

/-- The code's script is the one of `sends_keccak`. -/
theorem script_eq (V : RVals W z ps sp q s xi chi r o sp4 bytes) : ∃ inputs, keccakScript W o = keccakProveRet (fun i ↦ (keccakColumn W).getD i 0) 5 o.inst (o.weights, o.value) inputs := by
  have hk := steps_zero V.base.honest
  obtain ⟨inputs, h1, h2⟩ := column_written (x := sInput) V.base.honest.witness
  have hp : packLog 0 = 5 := by decide +kernel
  have hi := inst_len V
  have hs := (out_ok V).2.2
  obtain ⟨zs, ho⟩ := V.out
  rw [hk] at h1 h2
  have hL := layerEnds_of (fun _ ↦ 0) h1 h2
  have hb : ∃ x, o.blockWeights = inputWeights x := ⟨_, by rw [ho]; rfl⟩
  obtain ⟨x, hx⟩ := hb
  refine ⟨(x, 0), ?_⟩
  unfold keccakScript
  rw [hk]
  refine prove_ret_eq 5 (Nat.le_refl 5) _ (by rw [stageWitness_shape, hp]) _ _ (fun d hd c hc ↦ ?_) (toGkrOutputClaim o) (x, 0) hi hs fun a ha b hb ↦ ?_
  · have := stageLayer_eq hL d hd c (by rw [hp]; exact hc)
    rwa [hp] at this
  · show o.blockWeights.getD _ 0 = _
    rw [hx]
    exact inputWeights_spec x a b ha hb

/-- **The Keccak reduction's run.** -/
theorem keccak_run (V : RVals W z ps sp q s xi chi r o sp4 bytes) : ∃ op sp5 b3, transcriptRun (keccakScript W o) sp4 = some (op, sp5, b3) ∧ b3.length = redN ∧ op.point.length = 15 ∧ op.slices.length = 64 ∧ Good sp5 := by
  obtain ⟨⟨op, sp5, b3⟩, hr⟩ := runs_keccak (stageWitness (keccakSteps W) (keccakColumn W) fun _ ↦ 0) (keccakColumn W) (toGkrOutputClaim o) sp4
  have hr : transcriptRun (keccakScript W o) sp4 = some (op, sp5, b3) := hr
  have hg := good_run _ V.good hr
  refine ⟨op, sp5, b3, hr, ?_⟩
  obtain ⟨inputs, he⟩ := script_eq V
  rw [he] at hr
  obtain ⟨h1, h2, h3⟩ := sends_keccak _ _ (inst_len V) _ _ _ _ _ _ hr
  exact ⟨h1, h2, h3, hg⟩

end

#guard_axioms keccak_run

end ProverAsm.Witness.ReductionCut
