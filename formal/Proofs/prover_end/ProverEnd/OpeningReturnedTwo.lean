import ProverEnd.Values.End
import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningBack
import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningSize
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverAsm.Heavy

/-!
# `pcs::open` has returned to `prove_execution` with the specification's transcript, with two threads

**`opening_returned_two`**: the place `OpeningReturned` of the join can be met: a state where `OpeningAt` holds, and a later one where `OpeningBack` holds of it, with a ready pool of two threads whose second worker is there. The verifier accepts the
opening's script at these values (`openingAccepted`), and the specification's proof is that of the opening's run (`runIsProof`), for the input of `SmallInput.lean`.

Whether a search for a nonce fails in this run is not evaluated: the state after it has the transcript of the run where there is one, and AL = 1 where there is none.

**What it does not show**: that a run of the code goes from the first state to the second.
-/

namespace ProverEnd.OpeningTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Transcript (ProverState proveFrom)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Witness.RebuildCut (lateV open_few)
open ProverAsm.Witness.OpeningCut

set_option maxRecDepth 100000

attribute [local irreducible] ProverAsm.Model.Transcript.GrindsOk in
/-- Its proofs of work are small enough for the model of the prover's state. -/
theorem grinds (a : PcsOpenArgs) : ProverAsm.Model.Transcript.GrindsOk a.program := ProverEnd.Values.grindsOk_opening a.μ a.ρ a.layout a.point a.slices a.all

/-- The state of the call holds its sponge. -/
theorem holds_start {sp : Sponge} (h : sp.pending.length ≤ rateScalars) (pf : List UInt8) (ops : List (List UInt8)) : ProverAsm.Model.Transcript.Holds (transcriptState sp pf ops).fs sp := ⟨rfl, rfl, h, rfl⟩

attribute [local irreducible] ProverAsm.Model.Transcript.proveFrom LeanVM.Prover.runFrom ProverAsm.Model.Transcript.GrindsOk ringSwitch verifyStackedOpening openingFast ringFast in
/-- **`OpeningBack` from its parts**: the callee's return with the transcript in memory, and what the specification's run says of it. -/
theorem back_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {st : MachineState} {sp' : Sponge} {pf' : List UInt8} {ops : List (List UInt8)}
    {bufs : PsBufs} (hs : a.sponge.pending.length ≤ rateScalars) (B : Back rt S σ T pool wp tb cell sc (openGiven a m0.dmem) ((a.ps, proverStateBytes) :: openGiven a m0.dmem) m0 σ' bufs.blocks st) (hp : ProverStateAt st.data.dmem a.ps sp' pf' ops bufs)
    (hr : match openingRun a with
      | none => (reg st.data .rax).toNat % 256 = 1
      | some ps' => (reg st.data .rax).toNat % 256 = 0 ∧ ProverAsm.Model.Transcript.Holds ps'.fs sp' ∧ ps'.proof = pf' ∧ ps'.openings = ops) : OpeningBack rt S σ T pool wp tb cell sc a m0 st := by
  have e := ProverAsm.Model.Transcript.proveFrom_intoProof keccakF1600 a.program (grinds _) (some a.script) (transcriptState a.sponge a.proof a.openings) a.sponge a.trees (holds_start hs _ _)
  obtain ⟨lines, h1, -⟩ := B.run
  refine ⟨⟨σ', sp', pf', ops, bufs, ⟨lines, h1⟩, ⟨fun r hr ↦ ?_, B.kept⟩, B.df, B.inTask, fun b hb ↦ B.own.1 b hb, B.mem, hp, fun _ ↦ ?_⟩, σ', sp', pf', ops, bufs, B, hp, fun _ ↦ hr⟩
  · exact B.saved r hr
  · unfold openingRun at hr
    have e : (proveFrom keccakF1600 a.program (some a.script) (transcriptState a.sponge a.proof a.openings) a.trees).map ProverState.intoProof = (runBytes a.program a.script a.sponge a.trees).map fun r ↦ a.proof ++ r ++ a.openings.reverse.flatten := e
    rcases h2 : proveFrom keccakF1600 a.program (some a.script) (transcriptState a.sponge a.proof a.openings) a.trees with _ | ps'
    · rw [h2] at hr e
      rcases h3 : runBytes a.program a.script a.sponge a.trees with _ | r
      · exact hr
      · rw [h3] at e
        cases e
    · rw [h2] at hr e
      obtain ⟨g1, -, rfl, rfl⟩ := hr
      rcases h3 : runBytes a.program a.script a.sponge a.trees with _ | r
      · rw [h3] at e
        cases e
      · rw [h3] at e
        exact ⟨g1, Option.some.inj e⟩

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : ProverAsm.Model.Bus.Stages.BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim}
  {sp4 sp5 : Sponge} {bytes b3 : List UInt8} {ret : Nat} {g : Nat → UInt64} {op : ProverAsm.Model.KeccakGkr.Opening}

local notation "aP" => argsO W z ps sp q s xi chi r op sp5 (ps.proof ++ (bytes ++ b3))

/-- The values of the state are those of the specification. -/
theorem values (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3) : OpeningValues sInput (lateV W z ps sp s xi chi) r o op sp5 (bytes ++ b3) aP where
  run := ⟨sp4, bytes, b3, P.vals.run, P.run, rfl⟩
  stack := P.vals.base.cut
  size := ⟨rfl, rfl, rfl⟩
  lanes := by
    show W.layout.stackLanes = q.length / 2 ^ (W.layout.stackLog - 6)
    rw [P.vals.base.len, P.mu.1, P.mu.2]
    rfl
  ood := rfl
  claims := ⟨rfl, Nat.lt_of_le_of_lt (by rw [show (claimsP W z ps sp s xi chi r).length = (ProverAsm.Witness.RebuildCut.openP W z ps sp s xi chi r).length from (List.length_map _).symm]; exact open_few : (claimsP W z ps sp s xi chi r).length ≤ 212) (by decide)⟩
  ring := ⟨rfl, rfl⟩
  transcript := ⟨rfl, rfl, rfl⟩

attribute [local irreducible] ProverAsm.Model.Transcript.proveFrom LeanVM.Prover.runFrom ProverAsm.Model.Transcript.GrindsOk ringSwitch verifyStackedOpening openingFast ringFast Fits in
/-- **The specification's opening writes little.** -/
theorem run_size (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3) {ps' : ProverState} (h : openingRun aP = some ps') :
    (∃ sp', ProverAsm.Model.Transcript.Holds ps'.fs sp') ∧ ps'.proof.length ≤ 0x100000 ∧ ps'.openings.length ≤ 3 ∧ ∀ x ∈ ps'.openings, x.length ≤ 0x29000 := by
  have hf : Fits 11 50 223 (fun _ ↦ True) 64 3 (aP).program := by
    show Fits 11 50 223 (fun _ ↦ True) 64 3 (openingProgram W.layout.stackLog 1 W.layout op.point op.slices (aP).all)
    rw [P.mu.1]
    exact opening_fits _ _ _ _
  obtain ⟨h1, h2, h3, h4⟩ := proveFrom_size (aP).program hf (grinds _) _ _ sp5 (holds_start P.good.2 _ _) (aP).trees (fun c hc ↦ by
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨?_, ?_⟩
    · show W.layout.stackLog - 6 + 1 ≤ 11
      rw [P.mu.1]
    · show q.length / 2 ^ (W.layout.stackLog - 6) ≤ 50
      rw [P.vals.base.len, P.mu.1]
      decide) ps' h
  have h2 : ps'.proof.length ≤ (ps.proof ++ (bytes ++ b3)).length + 32 * 64 := h2
  have h3 : ps'.openings.length ≤ 0 + 3 := h3
  have l1 := P.vals.short
  have l2 := P.len
  have l3 : ProverAsm.Witness.ReductionCut.redN = 29640 := by decide
  rw [← List.append_assoc, List.length_append] at h2
  exact ⟨h1, by omega, by omega, fun x hx ↦ (h4 x hx).elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ h.trans (by decide)⟩

/-- **The callee can have returned** with what the specification says. -/
theorem later (P : Now G C σ d W z ps sp q s xi chi r o sp4 bytes ret g op sp5 b3) :
    let m := mB (regsO' (nP W z ps sp s xi chi r)) (dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3)
    ∃ σ2 st', OpeningBack ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) aP m st' ∧ PoolReady (held σ2) 2 pE wE cellW (scW C) st'.data.dmem ∧ (held σ2).tls 1 ≠ 0 := by
  intro m
  have eg : openGiven aP m.dmem = takenP ++ [(aZ, 384)] ++ [(ProverAsm.Witness.TablesCut.aPf, 0x100000)] := by
    unfold openGiven
    rw [show m.dmem = dmP d W z ps sp q s xi chi r o bytes ret g op sp5 b3 from rfl, P.ood]
    rfl
  rcases hr : openingRun aP with _ | ps'
  · obtain ⟨σ2, d2, h1, h2, h3, h4⟩ := P.back_exists 1 (sp' := sp5) (pf' := ps.proof ++ (bytes ++ b3)) (ops := []) P.good.2 P.le (Nat.zero_le _) fun _ h ↦ absurd h List.not_mem_nil
    refine ⟨σ2, _, back_of P.good.2 (by rw [eg]; exact h1) h2 ?_, h3, h4⟩
    rw [hr]
    show (BitVec.ofNat 64 1).toNat % 256 = 1
    decide
  · obtain ⟨⟨sp', k0⟩, k1, k2, k3⟩ := run_size P hr
    obtain ⟨σ2, d2, h1, h2, h3, h4⟩ := P.back_exists 0 (sp' := sp') (pf' := ps'.proof) (ops := ps'.openings) k0.bound k1 k2 k3
    refine ⟨σ2, _, back_of P.good.2 (by rw [eg]; exact h1) h2 ?_, h3, h4⟩
    rw [hr]
    exact ⟨show (BitVec.ofNat 64 0).toNat % 256 = 0 by decide, k0, rfl, rfl⟩

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The place `OpeningReturned` is met** by an execution that has the two states, the one of the call and the one of the return, each with a ready pool of two threads. -/
theorem opening_returned_two : ∃ cd S σ pool wp tb cell off sc mx r i j, Placed execCode cd ∧ OpeningReturned cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx r i j ∧
    ∃ σ' sc', PoolReady σ' 2 pool wp cell sc' (r j).data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, chi, r, o, sp4, bytes, g, op, sp5, b3, P⟩ := ProverAsm.Witness.OpeningCut.now_exists (ProverAsm.Witness.OpeningCut.retW cd)
  obtain ⟨σ2, st', h1, h2, h3⟩ := later P
  have V := values P
  refine ⟨cd, _, _, _, _, _, _, _, _, _, fun n ↦ if n = 0 then _ else st', 0, 1, hc, ⟨_, r, o, op, _, _, _, _, _, _, _, _, _, _, _, _, _, 0, Nat.le_refl _, Nat.zero_le _, P.openingAt cd, h1,
    ProverEnd.Values.openingAccepted _ _ _ _ _ _ _ _ valid_small rate_small V, ProverEnd.Values.runIsProof _ _ _ _ _ _ _ _ valid_small rate_small V⟩, _, _, h2, h3⟩

#guard_axioms opening_returned_two

end ProverEnd.OpeningTwo
