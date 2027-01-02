import ProverEnd.Values.Front
import ProverEnd.Values.Keccak
import ProverEnd.Values.Grinds
import ProverEnd.StackTree
import ProverAsm.Heavy

/-!
# The opening is accepted, and the stages' runs are the specification's prover

**`openingAccepted`** (C11.08) and **`runIsProof`** (C11.10), the two facts on values that the join of `Prove` takes as premises (`ProveJoin/Rows/Values.lean`).

Both come from `opening_reached`: along the stages of `OpeningValues`, the specification's prover beside its verifier comes to the opening's call, with the bytes that the code has sent, and there the verifier's claims are true of the honest stack.

- `OpeningAccepted`: `lean_vm`'s completeness of the WHIR opening, at true slices and true claims (`accepts_opening_leanIsa`);
- `RunIsProof`: the rest of the specification's run is the opening's, and the check of the bytecode's value after it sends nothing.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Contract.Whir (PcsOpenArgs)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- The words of a stack and of the part of it that the code holds are the same. -/
theorem stackWord_cut {μ ρ : Nat} (h : μ - 6 + ρ ≤ 63) {c : List K} {stack : Array K} (hcut : ProverAsm.Model.OrchA.StackCut c.toArray stack μ) : stackWordFast μ ρ c.toArray = stackWordFast μ ρ stack := by
  obtain ⟨n, hn, hsize, -⟩ := id hcut
  exact (ProverAsm.Model.OrchA.whirCommitA_eq ρ ⟨n, hn, hsize, fun _ ↦ rfl⟩ h).symm.trans (ProverAsm.Model.OrchA.whirCommitA_eq ρ hcut h)

/-- **The code's tree is the honest commitment.** -/
theorem treesAgree_cut {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)} (I : Inst x W s q) {c : List K}
    (hcut : ProverAsm.Model.OrchA.StackCut c.toArray q.values.toArray (leanIsaμ x.prog s)) (n : Nat) :
    TreesAgree [LeanVM.Protocol.Whir.Complete.stackCommit (leanIsaμ x.prog s) x.rho q] [(ProverAsm.Statement.Whir.stackTree (leanIsaμ x.prog s) x.rho c, n)] := by
  have hμ : leanIsaμ x.prog s ≤ 30 := I.adm.2.2.2
  have hρ := I.rate.2
  have h := treesAgree_stackTree (μ := leanIsaμ x.prog s) (by omega) x.rho q (stack := q.values.toArray.toList) Array.toArray_toList n
  unfold ProverAsm.Statement.Whir.stackTree at h ⊢
  rw [stackWord_cut (by omega) hcut]
  rw [Array.toArray_toList] at h
  exact h

/-- The verifier's ring switching and stacked opening, on the claims of all phases, are the opening's program on the claims on committed columns. -/
theorem program_opening {L : Layout} (hl : Claims.LayoutOk L) {claims : List LeanVM.Protocol.Verifier.ColumnClaim} (hc : ∀ c ∈ claims, c.column < 210) (μ ρ : Nat) (point slices z : List E) (v : E) (k : Unit → VerifierProgram Unit) :
    ((ringSwitch point slices).bind fun tw ↦ (verifyStackedOpening μ ρ (ringSwitchClaim L tw.1 tw.2 :: claims.filterMap (·.onStack L) ++ [(fun y ↦ eqEval z y, v)])).bind k) =
      (ProverAsm.Statement.Whir.openingProgram μ ρ L point slices ((claims.filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)).map (ClaimDesc.column L) ++ [.ood z v])).bind k := by
  unfold ProverAsm.Statement.Whir.openingProgram
  rw [Script.vbind_assoc, Claims.filterMap_onStack hl claims hc, List.map_append, List.map_map]
  rfl

theorem transcriptRun_ret {α : Type} (a : α) (sp : Sponge) : transcriptRun (.ret a) sp = some (a, sp, []) := rfl

open ProverAsm.Statement.Transcript (sampled) in
theorem transcriptRun_sampleE (sp : Sponge) : transcriptRun Script.sampleE sp = some ((sampled sp).1, (sampled sp).2, []) := rfl

open ProverAsm.Statement.Transcript (sampled) in
attribute [local irreducible] transcriptRun ProverAsm.Model.Bus.Stages.busAt ProverAsm.Statement.Bus.tableSumcheckA keccakScript Script.sampleN Script.sampleE in
/-- **The code's runs, one for each stage**: the bus from the sponge where it starts, the draw of `ξ`, the table sumcheck, the public input's challenge, the seven draws, and the Keccak reduction. -/
theorem code_runs {x : ProverAsm.Statement.Input} {v : LateVals} {e : E} {o : ProverAsm.Model.Orch.OutputClaim} {op : ProverAsm.Model.KeccakGkr.Opening} {sp : Sponge} {bytes : List UInt8} (h : KeccakRun x v e o op sp bytes) :
    ∃ spa spc spz ba bc bk zs, transcriptRun (ProverAsm.Model.Bus.Stages.busAt v.a.L v.a.colsA 3) v.sp0 = some (v.s, spa, ba) ∧ (sampled spa).1 = v.xi ∧
      transcriptRun (ProverAsm.Statement.Bus.tableSumcheckA v.s.point v.ts) (sampled spa).2 = some ((v.chi, v.ts.flatMap fun t ↦ (ProverAsm.Statement.Bus.tableClaim v.chi t).2), spc, bc) ∧ (sampled spc).1 = e ∧
      transcriptRun (Script.sampleN keccakWordBits) (sampled spc).2 = some (zs, spz, []) ∧ o = outputAt zs v.evals ∧ transcriptRun (keccakScript v.W o) spz = some (op, sp, bk) ∧ bytes = ba ++ (bc ++ bk) := by
  obtain ⟨sp3, b3, b4, ⟨sp2, hT, hdraw⟩, hk, rfl⟩ := h
  obtain ⟨y, sp1, b1, b2, hstart, hrest, rfl⟩ := transcriptRun_split hT.run
  obtain ⟨st, spa, ba, bb, hbus, hdraw1, rfl⟩ := transcriptRun_split hstart
  rw [ProverAsm.Contract.Bus.transcriptRun_bind, transcriptRun_sampleE, Option.bind_some, transcriptRun_ret] at hdraw1
  simp only [Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hdraw1
  obtain ⟨rfl, rfl, rfl⟩ := hdraw1
  obtain ⟨⟨chi, evs⟩, spc, bc, bd, htab, hret, rfl⟩ := transcriptRun_split hrest
  rw [transcriptRun_ret] at hret
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hret
  subst h1 h3 h4 h5 h6
  obtain ⟨r, spd, bd, be, hr, hdraw, hbe⟩ := transcriptRun_split hdraw
  rw [transcriptRun_sampleE] at hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  rw [transcriptRun_map] at hdraw
  obtain ⟨⟨zs, spz, bz⟩, hz, e⟩ := Option.map_eq_some_iff.1 hdraw
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
  obtain rfl : bz = [] := hbe.symm
  exact ⟨spa, spc, spz, ba, bc, b4, zs, hbus, h2, htab, rfl, hz, rfl, hk, by simp only [List.append_nil, List.append_assoc]⟩

attribute [local irreducible] runFrom ProverAsm.Model.Transcript.proveFrom ringSwitch verifyStackedOpening openingFast ringFast Reaches verifyBusBalance tablePhase publicInputPhase keccakPhase busFast tableFast KeccakGkr.keccakPhaseProve Script.alongside in
/-- **The specification's run comes to the opening's call.** With the values that the call has of the specification: the witness is the honest stack's data, the opening's inputs are true of it, and the proof is the bytes so far and those of the
opening's run from a sponge that is the same. -/
theorem opening_reached {x : ProverAsm.Statement.Input} {v : LateVals} {e : E} {o : ProverAsm.Model.Orch.OutputClaim} {op : ProverAsm.Model.KeccakGkr.Opening} {sp : Sponge} {bytes : List UInt8} {a : PcsOpenArgs}
    (hρ : x.RateOk) (h : OpeningValues x v e o op sp bytes a) :
    ∃ s q cols spT, Inst x v.W s q ∧ OpeningInputs x.prog s q a.point a.slices cols a.z ∧ a.all = restClaims x.prog s q cols a.z ∧ Same a.sponge spT ∧
      x.proof = (run a.program a.script spT a.trees).map (a.proof ++ ·) := by
  obtain ⟨_, _, _, ⟨_, hT, _⟩, _⟩ := id h.run
  obtain ⟨⟨t, ht, hW⟩, -⟩ := hT.start
  obtain ⟨s, q, I⟩ := inst_of hρ ht hW
  obtain ⟨hL, hc⟩ := hT.data
  obtain ⟨spT, hs0, hz1, hz2, hproof⟩ := proof_front I hT.start hT.sponge
  have htables := hT.tables
  clear hT
  obtain ⟨spa, spc, spz, ba, bc, bk, zs, hbus, hxi, htab, he, hz, ho, hk, hbytes⟩ := code_runs h.run
  rw [← hxi] at htables
  subst he ho
  -- the stages beside the verifier
  have hlen := ProverX64V3Clmul.Shim.ProveJoin.BusTables.point_length hbus
  rw [hL, hc] at hbus
  obtain ⟨b, spT1, hB, hs1, r1⟩ := bus_run I hL hc hbus hs0
  obtain ⟨spT2, hT2, hs2, r2⟩ := table_run I hL hc hlen hB htables htab hs1
  obtain ⟨spT3, hP, hs3, r3⟩ := public_run I hs2
  obtain ⟨spT4, hK, hs4, r4⟩ := keccak_run I hB hT2 hP hz hk hs3
  -- the opening's call
  have hzv := h.ood
  obtain ⟨hza, hva⟩ : a.z = v.z.1 ∧ a.v = v.z.2 := ⟨congrArg Prod.fst hzv, congrArg Prod.snd hzv⟩
  have hzlen : a.z.length = leanIsaμ x.prog s := by rw [hza, hz1, I.layout, stackLog_verifierLayout]
  have hrest : a.all = (stacked b v.evals (ProverAsm.Model.Orch.publicClaimsAt v.W.layout (publicInputDigest x.input) (ProverAsm.Statement.Transcript.sampled spc).1)).map (ClaimDesc.column v.W.layout) ++ [.ood v.z.1 v.z.2] := by
    unfold PcsOpenArgs.all
    rw [h.claims.1, hza, hva]
    unfold ProverX64V3Clmul.Shim.ProveJoin.Rows.openingClaims LateVals.busClaims stacked
    rw [hB.claims]
  refine ⟨s, q, stacked b v.evals (ProverAsm.Model.Orch.publicClaimsAt v.W.layout (publicInputDigest x.input) (ProverAsm.Statement.Transcript.sampled spc).1), spT4, I,
    ⟨by rw [h.ring.1, h.ring.2]; exact hK.slices, hK.true_, hzlen, hK.count⟩, ?_, by rw [h.transcript.1]; exact hs4, ?_⟩
  · rw [← restClaims_eq x.prog s q _ hzlen, hrest, hz2, hza, I.layout, I.stack]
  have hl : Claims.LayoutOk v.W.layout := by rw [I.layout]; exact layoutOk_verifierLayout ⟨I.adm.1, I.adm.2.1, I.adm.2.2.1⟩
  have hcol : ∀ c ∈ b.claims ++ tableColumnClaims v.evals ++ ProverAsm.Model.Orch.publicClaimsAt v.W.layout (publicInputDigest x.input) (ProverAsm.Statement.Transcript.sampled spc).1, c.column < 210 := fun c hc ↦ by
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact (hB.columns c hc).trans (by decide)
      · exact Claims.tableClaims_lt hT2.rows c hc
    · exact (hP.columns c hc).trans (by decide)
  have hscript : a.script = ProverAsm.Statement.Whir.openingScript v.W.layout.stackLog x.rho v.W.stack v.W.layout op.point op.slices a.all := by
    unfold PcsOpenArgs.script ProverAsm.Statement.Whir.openingScript
    rw [h.size.1, h.size.2.1, h.size.2.2, h.ring.1, h.ring.2]
    exact congrArg _ (funext fun r ↦ ProverAsm.Model.OrchA.openingFast_cut h.stack _ _)
  have htrees : a.trees = [(ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 v.W x.rho (v.W.layout.stackLog - 6 + x.rho), v.W.layout.stackLanes)] := by
    have hμ : v.W.layout.stackLog ≤ 30 := by rw [I.layout, stackLog_verifierLayout]; exact I.adm.2.2.2
    have hρ := I.rate.2
    unfold PcsOpenArgs.trees ProverAsm.Statement.Whir.stackTree ProverAsm.Model.Bus.Stages.stackTreeOf
    rw [← h.lanes, h.size.1, h.size.2.1, h.size.2.2, stackWord_cut (by omega) h.stack]
  have hend : run (programAfter v.W.layout x.rho (publicInputDigest x.input) (fun y ↦ eqEval v.z.1 y, v.z.2)) (scriptAfter v.W x.rho (publicInputDigest x.input) v.z) spT
      [(ProverAsm.Model.Bus.Stages.stackTreeOf keccakF1600 v.W x.rho (v.W.layout.stackLog - 6 + x.rho), v.W.layout.stackLanes)] = _ :=
    (r1.eq _ _ _).trans (congrArg _ ((r2.eq _ _ _).trans (congrArg _ ((r3.eq _ _ _).trans (congrArg _ (r4.eq _ _ _))))))
  rw [hproof, hend]
  dsimp only
  have hprog := program_opening hl hcol v.W.layout.stackLog x.rho op.point op.slices v.z.1 v.z.2 fun _ ↦ computedBytecodeValue v.W.layout.bytecode b.bytecodePoint b.bytecodeValue
  unfold LateVals.evals at hprog
  rw [hprog]
  have hreq : run (a.program.bind fun _ ↦ computedBytecodeValue v.W.layout.bytecode b.bytecodePoint b.bytecodeValue) a.script spT4 a.trees = run a.program a.script spT4 a.trees :=
    run_require (fun _ : Unit ↦ multilinearEval (v.W.layout.bytecode.map ofK) b.bytecodePoint = b.bytecodeValue) a.program (some a.script) spT4 a.trees
  have hprog' : a.program = ProverAsm.Statement.Whir.openingProgram v.W.layout.stackLog x.rho v.W.layout op.point op.slices a.all := by
    unfold PcsOpenArgs.program
    rw [h.size.1, h.size.2.1, h.size.2.2, h.ring.1, h.ring.2]
  rw [← hreq, hscript, hprog', htrees, hrest, h.transcript.2.1, hbytes]
  simp only [Option.map_map]
  exact congrArg (Option.map · _) (funext fun r ↦ by simp only [Function.comp_apply, List.append_assoc, List.nil_append])

end ProverEnd.Values

namespace Deployment.C11.Target

open ProverEnd ProverEnd.Values
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Contract.Whir (PcsOpenArgs)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **C11.08**: for each valid input, the verifier accepts the opening's own script, at every state of the stages before it. The same definition is the join's premise. -/
def OpeningAccepted : Prop := ProverX64V3Clmul.Shim.ProveJoin.Rows.OpeningAccepted

/-- **C11.10, the stages' runs**: for each valid input, the specification's proof is what the opening's run sends after the stages before it. The same definition is the join's premise. -/
def RunIsProof : Prop := ProverX64V3Clmul.Shim.ProveJoin.Rows.RunIsProof

attribute [local irreducible] runFrom ProverAsm.Model.Transcript.proveFrom ringSwitch verifyStackedOpening openingFast ringFast Reaches verifyBusBalance tablePhase publicInputPhase keccakPhase busFast tableFast KeccakGkr.keccakPhaseProve Script.alongside in
/-- **C11.08: the verifier accepts the opening's script.** -/
theorem openingAccepted : OpeningAccepted := by
  intro x v e o op sp bytes a _ hρ h
  obtain ⟨s, q, cols, -, I, hin, hall, -, -⟩ := opening_reached hρ h
  have hμ : a.μ = leanIsaμ x.prog s := by rw [h.size.1, I.layout, stackLog_verifierLayout]
  have hL : a.layout = verifierLayout x.prog s := h.size.2.2.trans I.layout
  have hcut := h.stack
  rw [← h.size.1, hμ, I.stack] at hcut
  have hacc := accepts_opening_leanIsa I.adm I.rate q hin (treesAgree_cut I hcut a.nLanes) a.sponge
  have hprog : a.program = ProverAsm.Statement.Whir.openingProgram (leanIsaμ x.prog s) x.rho (verifierLayout x.prog s) a.point a.slices (restClaims x.prog s q cols a.z) := by
    unfold PcsOpenArgs.program
    rw [hμ, h.size.2.1, hL, hall]
  have hscript : a.script = ProverAsm.Statement.Whir.openingScript (leanIsaμ x.prog s) x.rho q.values.toArray (verifierLayout x.prog s) a.point a.slices (restClaims x.prog s q cols a.z) := by
    unfold PcsOpenArgs.script ProverAsm.Statement.Whir.openingScript
    rw [hμ, h.size.2.1, hL, hall]
    exact congrArg _ (funext fun r ↦ ProverAsm.Model.OrchA.openingFast_cut hcut _ _)
  have htrees : a.trees = [(ProverAsm.Statement.Whir.stackTree (leanIsaμ x.prog s) x.rho a.stack, a.nLanes)] := by
    unfold PcsOpenArgs.trees
    rw [hμ, h.size.2.1]
  rw [hprog, hscript, htrees]
  exact hacc

attribute [local irreducible] runFrom ProverAsm.Model.Transcript.proveFrom ringSwitch verifyStackedOpening openingFast ringFast Reaches verifyBusBalance tablePhase publicInputPhase keccakPhase busFast tableFast KeccakGkr.keccakPhaseProve Script.alongside in
/-- **C11.10: the stages' runs are the specification's prover.** -/
theorem runIsProof : RunIsProof := by
  intro x v e o op sp bytes a _ hρ h
  obtain ⟨s, q, cols, spT, I, -, -, hs, hp⟩ := opening_reached hρ h
  obtain ⟨fs, h1, -⟩ := id hs
  have hh : ProverAsm.Model.Transcript.Holds (transcriptState a.sponge a.proof a.openings).fs a.sponge := ⟨rfl, rfl, h1.bound, rfl⟩
  rw [hp]
  exact (run_proveFrom (ps := transcriptState a.sponge a.proof a.openings) (grindsOk_opening _ _ _ _ _ _) a.script hh hs h.transcript.2.2 a.trees).symm

#guard_axioms ProverEnd.Values.opening_reached
#guard_axioms openingAccepted
#guard_axioms runIsProof

end Deployment.C11.Target
