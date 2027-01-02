import ProverEnd.Values.Stages
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Heavy

/-!
# The Keccak reduction beside the verifier

**`keccak_run`**: the seven draws and `Witness::prove` beside `keccakPhase`. The verifier's result is the code's opening of `q_keccak`. Completeness says that its slices are true, and that each claim that the opening takes is true of a committed column.
-/

namespace ProverEnd.Values

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Prover.Script (FollowsUpTo VReturns)
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open ProverAsm.Statement.Bus (transcriptRun)
open ProverX64V3Clmul.Shim.ProveJoin.Rows (outputAt keccakScript keccakSteps keccakColumn)

section
variable {x : ProverAsm.Statement.Input} {W : Witness} {s : Sizes} {q : Column (leanIsaμ x.prog s)}

/-- **The committed column is one that `write_committed` writes** for the `KECCAK` table's input states. -/
theorem column_written {t : Execution x.prog} (hW : witness? x.prog x.input t = some W) :
    ∃ inputs : Array KeccakState, inputs.size = keccakSteps W ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy (ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W)) inputs (keccakColumn W) := by
  obtain ⟨rows, hrows, hcol⟩ : ∃ rows : Array (Array K), rows.size = keccakSteps W ∧ keccakColumn W = qkeccakColumn rows (W.layout.tableLogHeights.getD opKeccak 0) (midStates rows (W.layout.tableLogHeights.getD opKeccak 0)) := by
    unfold witness? at hW
    split_ifs at hW
    dsimp only at hW
    split at hW
    · rename_i steps _
      split_ifs at hW
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hW
      refine ⟨(rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs.getD 5 #[], ?_, ?_⟩
      · show _ = ((rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs.toList.map (·.size)).getD 5 0
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
        cases (rowsOf (LeanVM.Extraction.powIndex t.logMemorySize) t.memory x.prog.logSize steps).tabs[5]? <;> rfl
      · unfold keccakColumn
        simp only [buildWitness]
        unfold colsOf
        simp [columnAt, qkeccak, opKeccak]
    · cases hW
  obtain ⟨hP, hpk⟩ := ProverAsm.Model.KeccakGkr.Stage.packLog_spec (keccakSteps W)
  have hN : W.layout.tableLogHeights.getD opKeccak 0 = ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W) + 4 := (ProverAsm.Model.Orch.witness_keccak_nLog hW).trans hpk
  rw [hN] at hcol
  generalize ProverAsm.Model.KeccakGkr.Stage.packLog (keccakSteps W) = P at hP hcol
  have hvs : (⟨P + 4, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).Valid := ⟨by show 9 ≤ P + 4; omega, by show 0 < 12; decide, by show 12 ∣ 24; decide⟩
  have hsl : (⟨P + 4, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).slots = 50 := by
    unfold ProverAsm.Model.KeccakGkr.Witness.Shape.slots ProverAsm.Model.KeccakGkr.Witness.Shape.segments
    norm_num
  let inputs : Array KeccakState := Array.ofFn (n := rows.size) fun i ↦ inState rows i
  refine ⟨inputs, by simp [inputs, hrows], fun _ ↦ 0, 0, fun _ ↦ 0, fun i hlt ↦ ?_⟩
  have hpos : 0 < 2 ^ (P + 4) := Nat.two_pow_pos _
  have hx : i % 2 ^ (P + 4) < 2 ^ (P + 4) := Nat.mod_lt _ hpos
  have hk : i / 2 ^ (P + 4) < 50 := (Nat.div_lt_iff_lt_mul hpos).2 hlt
  have hdm : i / 2 ^ (P + 4) * 2 ^ (P + 4) + i % 2 ^ (P + 4) = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hA := ProverAsm.Model.Witness.Columns.stateSlotsAt_of_col inputs (2 ^ (P + 4)) 50 12 (ProverAsm.Model.KeccakGkr.Witness.writeCommitted ⟨P + 4, 12⟩ inputs (fun _ ↦ 0) 0 fun _ ↦ 0) rfl rfl
    (fun hs hx ↦ ProverAsm.Model.KeccakGkr.Witness.writeCommitted_col hvs _ _ _ (hsl.symm ▸ hs) hx) hx hk
  have hB := ProverAsm.Model.Witness.Columns.stateSlotsAt_eq rows (P + 4) inputs (by simp [inputs]) (fun y hy ↦ by simp [inputs, Array.getD_eq_getD_getElem?, hy]) hx hk
  rw [hdm] at hA hB
  rw [hcol, ← hB, ← hA]

/-- The output claim at the draws `zs` is the verifier's claims on the evaluations `ev`. -/
theorem outputAt_eq {ev : List (List E × List E)} (hev : Claims.RowsOk ev) (zs : List E) :
    ProverAsm.Model.KeccakGkr.Stage.toGkrOutputClaim (outputAt zs ev) =
      ⟨(ev.getD opKeccak ([], [])).1, (ProverAsm.Model.Orch.keccakClaimsAt ev zs).1.1, (ProverAsm.Model.Orch.keccakClaimsAt ev zs).1.2,
        ProverAsm.Model.KeccakGkr.Stage.inputWeights (ProverAsm.Model.Orch.keccakClaimsAt ev zs).2.1⟩ := by
  have hw : (ev.getD opKeccak ([], [])).2.length = (tables.getD opKeccak default).width := ((Claims.rowsOk_iff hev).2 opKeccak (by decide))
  have hlen : keccakOut + keccakOutputWords ≤ (ev.getD opKeccak ([], [])).2.length := by rw [hw]; decide +kernel
  have hv : ((ev.getD opKeccak ([], [])).2.drop keccakOut).take keccakOutputWords = (List.range keccakOutputWords).map fun w ↦ (ev.getD opKeccak ([], [])).2.getD (keccakOut + w) 0 := by
    generalize (ev.getD opKeccak ([], [])).2 = vals at hlen ⊢
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    have hi : i < keccakOutputWords := by simpa using h2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by omega)]
  unfold outputAt ProverAsm.Model.Orch.keccakClaimsAt ProverAsm.Model.KeccakGkr.Stage.toGkrOutputClaim
  dsimp only
  rw [show (default : List E × List E) = ([], []) from rfl, hv, toList_eqTable]
  rfl

/-- The specification's Keccak phase is the seven draws, then the reduction at the verifier's claims. -/
theorem keccakPhaseProve_eq (layout : Layout) (cols : Array (Array K)) (ev : List (List E × List E)) :
    KeccakGkr.keccakPhaseProve (layout.tableLogHeights.getD opKeccak 0) cols ev = (Script.sampleN keccakWordBits).bind (ProverAsm.Model.Orch.keccakHonest layout cols ev) := by
  unfold KeccakGkr.keccakPhaseProve ProverAsm.Model.Orch.keccakHonest ProverAsm.Model.Orch.keccakClaimsAt
  generalize ev.getD opKeccak ([], []) = p
  obtain ⟨point, values⟩ := p
  show (Script.follow ((VerifierProgram.sampleChallenges keccakWordBits).bind fun zs ↦ VerifierProgram.ret _)).bind _ = _
  rw [Script.follow_sampleChallenges, Script.bind_assoc]
  rfl

/-- The claims that the stacked opening takes: those of all phases on committed columns. -/
abbrev stacked (b : BusResult) (ev : List (List E × List E)) (pub : List LeanVM.Protocol.Verifier.ColumnClaim) : List LeanVM.Protocol.Verifier.ColumnClaim :=
  (b.claims ++ tableColumnClaims ev ++ pub).filter fun c ↦ decide (c.column ∉ keccakVirtualColumns)

/-- What the Keccak reduction leaves: the true slices of `q_keccak`, and true claims for the opening, few enough. -/
structure KeccakAt (x : ProverAsm.Statement.Input) (s : Sizes) (q : Column (leanIsaμ x.prog s)) (claims : List LeanVM.Protocol.Verifier.ColumnClaim) (point slices : List E) : Prop where
  slices : LeanVM.Protocol.KeccakGkr.slicesTrue (s.τ 5) (qkH x.prog s q) point slices
  true_ : ∀ c ∈ claims, TrueClaim x.prog s q c ∧ c.column ∉ keccakVirtualColumns
  count : claims.length + 2 ≤ maxStackedClaims

open LeanVM.Protocol.Whir.Complete (Follows) in
attribute [local irreducible] Follows Corr hKeccakPhase hBus verifyBusBalance verifyKeccak KeccakGkr.keccakProve in
/-- **The seven draws and the Keccak reduction beside `keccakPhase`.** -/
theorem keccak_run (I : Inst x W s q) {a : ProverAsm.Contract.Bus.Balance.BalanceArgs} {st : ProverAsm.Model.Bus.Stages.BusState} {b : BusResult} (hb : BusAt x W s q a st b) {ev : List (List E × List E)}
    (ht : TableAt x s q b ev) {pub : List LeanVM.Protocol.Verifier.ColumnClaim} (hp : PublicAt x s q pub) {zs : List E} {op : ProverAsm.Model.KeccakGkr.Opening} {sp sp1 sp' spT : Sponge} {b1 bs : List UInt8}
    (hz : transcriptRun (Script.sampleN keccakWordBits) sp = some (zs, sp1, b1)) (hr : transcriptRun (keccakScript W (outputAt zs ev)) sp1 = some (op, sp', bs)) (hs : Same sp spT) :
    ∃ spT', KeccakAt x s q (stacked b ev pub) op.point op.slices ∧ Same sp' spT' ∧
      Reaches (keccakPhase W.layout ev) (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev)) spT (b1 ++ bs) spT' (op.point, op.slices) (op.point, op.slices) := by
  obtain ⟨t, -, hW⟩ := I.witness
  obtain ⟨z, hzv⟩ := ht.virt
  -- the claims on the virtual columns are the table's, and the honest ones
  have hvirt : virtOf (b.claims ++ tableColumnClaims ev ++ pub) = Claims.laneClaims (ev.getD opKeccak ([], [])) := Claims.lanes_eq hb.ok.2 hp.memory ht.rows
  have hhon : virtOf (b.claims ++ tableColumnClaims ev ++ pub) = honestVirt x.prog s q z :=
    virtOf_honest x.prog s q (fun c hc ↦ (hb.columns c hc).trans (by norm_num)) (fun c hc ↦ (hp.columns c hc).trans (by norm_num)) z hzv
  have hpt : ((virtOf (b.claims ++ tableColumnClaims ev ++ pub)).headD default).point = (ev.getD opKeccak ([], [])).1 := by rw [hvirt]; rfl
  have hlen : (ev.getD opKeccak ([], [])).1.length = s.τ 5 := by
    rw [← hpt, hhon, honestVirt_point]
    simp
  have hτ : W.layout.tableLogHeights.getD opKeccak 0 = s.τ 5 := by rw [I.layout, verifierLayout_tableLogHeights, getD_tableLogs_keccak]
  have hN : W.layout.tableLogHeights.getD opKeccak 0 = (ProverAsm.Model.Orch.shape (keccakSteps W)).nLog := ProverAsm.Model.Orch.witness_keccak_nLog hW
  have hk := (leanVmPhases_honest I.honest).keccak _ (trueClaims_append ht.true_ hp.true_) z hhon []
  rw [Claims.keccakPhaseClaims_eq hb.ok.2 hp.memory ht.rows, ← I.layout] at hk
  have hcorr := KeccakGkr.corr_keccakPhase x.prog s q W.cols I.cols _ ev hvirt hlen
  rw [← hτ] at hcorr
  -- the code's script beside the verifier's
  obtain ⟨inputs, hsize, hwr⟩ := column_written hW
  have hL := ProverAsm.Model.KeccakGkr.Stage.layerEnds_of (fun _ ↦ 0) hsize hwr
  have hpt' : (ev.getD opKeccak ([], [])).1.length = (ProverAsm.Model.Orch.shape (keccakSteps W)).nLog := by rw [hlen, ← hτ, hN]
  have hbs := fun zs ↦ ProverAsm.Model.KeccakGkr.Stage.size_inputWeights (ProverAsm.Model.Orch.keccakClaimsAt ev zs).2.1
  have hbw := fun zs o (ho : o < 64) z (hz : z < 64) ↦ ProverAsm.Model.KeccakGkr.Stage.inputWeights_spec (ProverAsm.Model.Orch.keccakClaimsAt ev zs).2.1 o z ho hz
  have hM : FollowsUpTo (fun k o ↦ o = ProverAsm.Model.KeccakGkr.Stage.gkrOpeningOf k) (keccakPhase W.layout ev) ((Script.sampleN keccakWordBits).bind fun zs ↦ keccakScript W (outputAt zs ev)) := by
    rw [ProverAsm.Model.Orch.keccakPhase_eq]
    refine (followsUpTo_of_sim (ProverAsm.Model.Orch.sim_sampleN keccakWordBits)).bind fun zs zs' h ↦ ?_
    obtain ⟨_, rfl, -, -⟩ := h
    unfold keccakScript ProverAsm.Model.Orch.keccakVerifier
    rw [outputAt_eq ht.rows, hN]
    exact ProverAsm.Model.KeccakGkr.Stage.openFollowsUpTo_of hL hpt' (hbs zs) (hbw zs)
  have hH : (((Script.sampleN keccakWordBits).bind fun zs ↦ keccakScript W (outputAt zs ev)).map fun _ ↦ ()) = KeccakGkr.keccakPhaseProve (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev := by
    rw [keccakPhaseProve_eq, Script.map, Script.bind_assoc]
    refine congrArg _ (funext fun zs ↦ ?_)
    unfold keccakScript ProverAsm.Model.Orch.keccakHonest
    rw [outputAt_eq ht.rows, hN]
    exact (ProverAsm.Model.KeccakGkr.Stage.openEnds_of hpt' (hbs zs) (hbw zs)).prove_eq _ (ProverAsm.Model.KeccakGkr.Stage.stageLayer_eq hL)
  have hrun : transcriptRun ((Script.sampleN keccakWordBits).bind fun zs ↦ keccakScript W (outputAt zs ev)) sp = some (op, sp', b1 ++ bs) := by
    rw [ProverAsm.Contract.Bus.transcriptRun_bind, hz, Option.bind_some, hr]
    rfl
  obtain ⟨k, spT', rfl, -, ⟨b', -, -, rfl, h1, h2, h3⟩, h4, h5⟩ := stage hM hH (follows_of_corr _ _ _ _ hcorr (follows_of_bind_ret _ _ _ hk)) hrun hs
  refine ⟨spT', ⟨h2, h1, ?_⟩, h4, h5⟩
  have h6 := hb.good.claims_length
  have h7 := ht.count
  have h8 := hp.count
  simp only [List.length_append, h6, h7, h8] at h3
  unfold stacked maxStackedClaims
  omega

end

#guard_axioms keccak_run

end ProverEnd.Values
