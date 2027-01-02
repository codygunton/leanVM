import ProverEnd.Values.Inst
import ProverAsm.Model.Orch.Prefix
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Script
import ProverAsm.Heavy

/-!
# The specification's run up to the bus

**`proof_front`**: the proof of `x` is the bytes of the sizes, of the stack's commitment and of the out-of-domain value, then those of the run from the bus on. This is the state that `BusStart` names.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Prover.Script (Sim)
open LeanVM.Protocol.KeccakHash (digestHalves digestBytes)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Model.Transcript (Holds)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (BusStart)

/-- The verifier's program from the bus on, with the out-of-domain claim `ood`. -/
def programAfter (L : Layout) (ρ : Nat) (pi : Digest256) (ood : StackClaim) : VerifierProgram Unit :=
  (verifyBusBalance L).bind fun bus ↦ (tablePhase L bus).bind fun ev ↦ (publicInputPhase L pi).bind fun pub ↦ (keccakPhase L ev).bind fun k ↦ (ringSwitch k.1 k.2).bind fun tw ↦
    (verifyStackedOpening L.stackLog ρ (ringSwitchClaim L tw.1 tw.2 :: (bus.claims ++ tableColumnClaims ev ++ pub).filterMap (·.onStack L) ++ [ood])).bind fun _ ↦
      computedBytecodeValue L.bytecode bus.bytecodePoint bus.bytecodeValue

/-- The specification's prover from the bus on, with the out-of-domain point and value `ood`. -/
def scriptAfter (W : Witness) (ρ : Nat) (pi : Digest256) (ood : List E × E) : Script Unit :=
  (Script.alongside (verifyBusBalance W.layout) (busFast W.layout W.cols)).bind fun bus ↦
    (Script.alongside (tablePhase W.layout bus) (tableFast W.cols W.layout.tableLogHeights bus)).bind fun ev ↦
    (Script.alongside (publicInputPhase W.layout pi) Script.sampleE).bind fun pub ↦
    (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev)).bind fun k ↦
    (ringFast k.1 k.2).bind fun r ↦
      openingFast W.layout.stackLog ρ W.stack
        (r.claim W.layout :: ((bus.claims ++ tableColumnClaims ev ++ pub).filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map (ClaimDesc.column W.layout) ++ [.ood ood.1 ood.2])

theorem program_eq (bytecode : List K) (pi : Digest256) : verifyExecution computedBytecodeValue bytecode pi =
    (readAnnouncedSizes bytecode).bind fun p ↦ (commitStack p.1.stackLog p.2 p.1.stackLanes).bind fun _ ↦ (readOod p.1.stackLog).bind (programAfter p.1 p.2 pi) := rfl

theorem script_eq (W : Witness) (ρ : Nat) (pi : Digest256) : honestScript W ρ pi =
    (Script.sendList (W.announce ρ)).bind fun _ ↦ (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack)).bind fun _ ↦ (oodFast W.layout.stackLog W.stack).bind (scriptAfter W ρ pi) := rfl

/-- The proof is the specification's run from the seed. -/
theorem proof_run {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)} (I : Inst x W s q) :
    x.proof = run (verifyExecution computedBytecodeValue (bytecodeWords x.prog) (publicInputDigest x.input)) (honestScript W x.rho (publicInputDigest x.input))
      ⟨keccakF1600 (seedInput (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)), [], none⟩ [] := by
  obtain ⟨t, ht, hW⟩ := I.witness
  unfold ProverAsm.Statement.Input.proof
  rw [ht]
  dsimp only
  unfold LeanVM.Prover.prove
  rw [hW]
  dsimp only
  rw [ite_eq_left (show 1 ≤ x.rho ∧ x.rho ≤ 4 from I.rate)]
  rfl

/-- **The stack's commitment beside `commitStack`**: its root is sent, and the stack's tree is the first. -/
theorem commit_run {μ ρ lanes : Nat} (h : Whir.Admissible μ ρ) (word : Word) {β γ : Type} (k : Unit → VerifierProgram β) (f : Unit → Script γ) (sp : Sponge) :
    run ((commitStack μ ρ lanes).bind k) ((Script.commitS word).bind f) sp [] =
      let tree := Id.run (buildTreeM (m := Id) keccakF1600 (μ - 6 + ρ) word)
      (run (k ()) (f ()) (observed (observed sp (digestHalves tree.root).1) (digestHalves tree.root).2) [(tree, lanes)]).map (digestBytes tree.root ++ ·) := by
  obtain ⟨q₀, rest, hc, -⟩ := LeanVM.Protocol.Whir.Complete.exists_ladder h
  unfold commitStack
  rw [hc]
  rfl

/-- The out-of-domain sample beside `oodFast`: the verifier's claim is at the point and the value sent. -/
theorem sim_ood (μ : Nat) (stack : Array K) :
    Sim (fun a b c ↦ c = b ∧ a = (fun y ↦ eqEval b.1 y, b.2) ∧ b.1.length = μ ∧ b.2 = mleK stack b.1) (readOod μ) (oodFast μ stack) (oodFast μ stack) := by
  unfold readOod oodFast
  refine (ProverAsm.Model.Orch.sim_sampleN μ).bind fun a b c h ↦ ?_
  obtain ⟨rfl, rfl, hl⟩ := h
  exact .read _ (.ret ⟨rfl, rfl, hl, rfl⟩)

/-- **The run up to the bus**: its bytes are those of the state where the bus starts, and that state holds the run's sponge. -/
theorem proof_front {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)} (I : Inst x W s q) {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState}
    (start : BusStart x W z ps) {sp : Sponge} (hsp : Holds ps.fs sp) :
    ∃ spT, Same sp spT ∧ z.1.length = W.layout.stackLog ∧ z.2 = mleK W.stack z.1 ∧
      x.proof = (run (programAfter W.layout x.rho (publicInputDigest x.input) (fun y ↦ eqEval z.1 y, z.2)) (scriptAfter W x.rho (publicInputDigest x.input) z) spT
        [(ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho), W.layout.stackLanes)]).map (ps.proof ++ ·) := by
  obtain ⟨t, -, hW⟩ := I.witness
  have hwin := whirAdmissible x.prog I.adm I.rate
  have hμ : W.layout.stackLog = leanIsaμ x.prog s := by rw [I.layout, stackLog_verifierLayout]
  rw [proof_run I, program_eq, script_eq]
  generalize hsp0 : (⟨keccakF1600 (seedInput (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)), [], none⟩ : Sponge) = sp0
  have h0 : Holds (ProverAsm.Model.Transcript.ProverState.new keccakF1600 (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)).fs sp0 := hsp0 ▸ ProverAsm.Model.Transcript.holds_new keccakF1600 _ _
  -- the sizes
  obtain ⟨⟨⟨⟩, sp1, b1⟩, hr1⟩ := ProverX64V3Clmul.Shim.ProveJoin.Examples.runs_sendList (W.announce x.rho) sp0
  obtain ⟨ps1, hp1, h1, e1⟩ := play_run _ h0 hr1
  rw [ProverAsm.Model.Bus.Stages.play_sendList] at hp1
  obtain rfl : _ = ps1 := congrArg Prod.snd (Option.some.inj hp1)
  have hf1 := follows_readSizes x.prog I.adm I.rate []
  rw [← I.announce] at hf1
  obtain ⟨_, ⟨⟩, spT1, rfl, -, hs1, r1⟩ := reaches_of_sim (ProverAsm.Model.Orch.sim_announce (ProverAsm.Model.Orch.witness_buildLayout hW) I.rate) hf1 hr1 ⟨_, h0, h0⟩
  rw [r1]
  dsimp only
  -- the stack's commitment
  rw [commit_run (hμ ▸ hwin)]
  dsimp only
  have h2 : Holds (((ProverAsm.Model.Transcript.ProverState.new keccakF1600 (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)).addScalars keccakF1600 (W.announce x.rho)).addRoot keccakF1600
      (ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho)).root).fs
      (observed (observed sp1 (digestHalves (ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho)).root).1)
        (digestHalves (ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho)).root).2) := by
    rw [ProverAsm.Model.Transcript.addRoot_fs]
    exact ProverAsm.Model.Transcript.holds_observe keccakF1600 (ProverAsm.Model.Transcript.holds_observe keccakF1600 h1 _) _
  have hs2 := (hs1.observe (digestHalves (ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho)).root).1).observe
    (digestHalves (ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 W x.rho (W.layout.stackLog - 6 + x.rho)).root).2
  -- the out-of-domain value
  obtain ⟨⟨z', sp3, b3⟩, hr3⟩ := ((ProverX64V3Clmul.Shim.ProveJoin.Examples.runs_sampleN _).bind fun _ ↦ (ProverX64V3Clmul.Shim.ProveJoin.Examples.runs_send _).bind fun _ ↦
    ProverX64V3Clmul.Shim.ProveJoin.Examples.runs_ret _ : ProverX64V3Clmul.Shim.ProveJoin.Examples.Runs (oodFast W.layout.stackLog W.stack)) _
  obtain ⟨ps3, hp3, h3, e3⟩ := play_run _ h2 hr3
  obtain ⟨rfl, rfl⟩ : z' = z ∧ ps3 = ps := by
    have h := hp3.symm.trans start.2
    simpa using h
  have hf3 : LeanVM.Protocol.Whir.Complete.Follows (fun _ _ _ ↦ True) (oodFast W.layout.stackLog W.stack) (readOod W.layout.stackLog) [] := by
    rw [hμ, I.stack]
    exact LeanVM.Protocol.Whir.Complete.Follows.mono (fun _ _ _ _ ↦ trivial) _ _ _ (follows_of_corr _ _ _ _ (corr_oodFast q) (follows_readOod q []))
  obtain ⟨_, _, spT3, ⟨rfl, rfl, hz1, hz2⟩, -, hs3, r3⟩ := reaches_of_sim (sim_ood W.layout.stackLog W.stack) hf3 hr3 hs2
  obtain ⟨fs, a1, a2⟩ := hs3
  refine ⟨spT3, ⟨ps3.fs, hsp, ?_⟩, hz1, hz2, ?_⟩
  · have : fs = ps3.fs := by
      have c1 := a1.state.trans h3.state.symm
      have c2 := a1.nPending.trans h3.nPending.symm
      have c3 := a1.ground.trans h3.ground.symm
      cases fs
      cases hps : ps3.fs
      simp_all
    exact this ▸ a2
  · refine (congrArg (fun o ↦ Option.map _ (Option.map _ o)) (r3 _ _ _)).trans ?_
    rw [e3, ProverAsm.Model.Transcript.addRoot_proof, e1]
    simp only [Option.map_map, Function.comp_def, List.append_assoc, ProverAsm.Model.Transcript.ProverState.new, List.nil_append]
    rfl

#guard_axioms proof_front

end ProverEnd.Values
