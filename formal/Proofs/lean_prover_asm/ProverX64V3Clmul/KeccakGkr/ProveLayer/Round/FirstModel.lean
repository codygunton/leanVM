module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Model
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PassModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumModel
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverAsm.Model.KeccakGkr.Open.Blocks
public import ProverAsm.Model.KeccakGkr.Layer.Equiv
import ProverAsm.Heavy

/-!
# The first table of `prove_layer` in the model (x86-64)

- `firstL`, `firstPt`, `firstWrite`, `firstPads`, `firstTW`: the table's layout, the point of its weights, its rows, its padding rows, and the loop's state after its pass;
- `tableWr_eq`: what the closure's contract says that a task writes is the model's row;
- `first_core`: that state is the one before round `4` (`RdCore`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView layerAt packLog packRounds)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState TailInv LayoutOK BlocksHold)
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (tableWr mapRow_eq)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs)

@[expose] public section

/-- **The first table's layout**: two rows for each block, in two segments. -/
def firstL (a : LayerArgs) : ProverAsm.Model.KeccakGkr.Layer.Rows := ⟨2 * 2 ^ (packLog a.steps - 5), 2 * a.witness.written, 2⟩

/-- The point of the tasks' weights. -/
def firstPt (a : LayerArgs) : List E := if min (firstL a).m 4 = 4 then (a.claim.point.drop 5).drop 1 else a.claim.point.drop 5

/-- The table's rows, by segment and row. -/
def firstWrite (a : LayerArgs) (d : Nat) (x : LayerState) : ℕ → ℕ → WRow := tableWriteW (basisAt x.s) x.s (layerView a.witness) (roundsOf a d) x.rs

/-- The padding rows that the code leaves in the scratch, where `padsIn` was. -/
def firstPads (a : LayerArgs) (d : Nat) (x : LayerState) (padsIn : Array WRow) : Array WRow := tablePadsW (basisAt x.s) x.s (layerView a.witness) (roundsOf a d) x.rs padsIn

/-- The first table. -/
def firstRows (a : LayerArgs) (d : Nat) (x : LayerState) : Array WRow := Array.ofFn (n := (firstL a).len) fun idx ↦ firstWrite a d x (idx.val / (firstL a).live) (idx.val % (firstL a).live)

/-- The model's sums of the groups that the tasks make. -/
def firstSums (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : SumsW :=
  mainSums (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)

/-- The pass over the first table. -/
def firstPass (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : Array WRow × ProverAsm.Model.KeccakGkr.Layer.PassValues :=
  passW (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)

/-- **The loop's state after the first table's pass.** -/
def firstTW (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : TailStateW :=
  ⟨(firstPass a d x padsW).2.1, (firstPass a d x padsW).2.2, x.value a.claim, x.rs, [], firstL a, (firstPass a d x padsW).1⟩

/-- `RowMaps`' matrices at the point `s` with the challenges `cs`. -/
def firstMats (x : LayerState) : ℕ → ℕ → ℕ := matrixOf (images (fieldOf (basisAt x.s) x.s) (foldWords (basisAt x.s) x.rs))

end

public section

variable {a : LayerArgs} {d : Nat} {x : LayerState} {sp : Sponge} {pf : List UInt8}

theorem firstPass_rows (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : (firstPass a d x padsW).1 = firstRows a d x := by
  unfold firstPass passW firstRows
  dsimp only
  rw [apply_ite Prod.fst, ite_self]

/-- **A row that a task writes is the model's**, where the witness in memory has the block's words. -/
theorem tableWr_eq {V : WitLayer.WitV} {seg r j : ℕ} (hr : 2 ∣ r)
    (hb : ∀ i, WitLayer.blocksOf V ((roundsOf a d).getD seg 0) (r / 2 + j / 2) i = (a.witness.layer ((roundsOf a d).getD seg 0) (r / 2 + j / 2) i).toBitVec) :
    tableWr (firstMats x) V (roundsOf a d) seg r j = firstWrite a d x seg (r + j) := by
  have h1 : r / 2 + j / 2 = (r + j) / 2 := by omega
  have h2 : j % 2 = (r + j) % 2 := by omega
  rw [h1] at hb
  have e : (fun i ↦ (WitLayer.blocksOf V ((roundsOf a d).getD seg 0) ((r + j) / 2) i).toNat) = (layerView a.witness).layer ((roundsOf a d).getD seg 0) ((r + j) / 2) := funext fun i ↦ by
    rw [hb i]
    exact UInt64.toNat_toBitVec _
  unfold tableWr firstWrite tableWriteW firstMats
  rw [h1, h2, e, mapRow_eq]

/-- The state after some rounds of a sumcheck is the fold of the first one by the challenges. -/
theorem drive_sumcheck_state {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ},
    drive (sumcheckBy round fold ms st) sp pf = some (x, sp', pf') → x.2 = x.1.foldl fold st
  | [], _, _, _, _, _, _, h => by cases h; rfl
  | m :: ms, st, sp, sp', pf, pf', x, h => by
    simp only [sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have := drive_sumcheck_state round fold ms _ hy
    cases h
    exact this

theorem at_state {r : Nat} (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) :
    x.st = x.rs.foldl packFold (packStart (layerMasks a.word (packLog a.steps) (11 - d)) (keccakInstanceWeights x.s) a.claim.point) := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have := drive_sumcheck_state _ _ _ _ hy
  cases h
  exact this

open ProverAsm.Model.KeccakGkr.Witness in
/-- **The witness at an entry has the specification's masks.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.blocksHold [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} {m : MachineData} (h : Rows.LayerEntry rt S tb cell off a d m) :
    BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)) := by
  obtain ⟨inputs, hsize, hw⟩ := h.column
  obtain ⟨hP, hn⟩ := ProverAsm.Model.KeccakGkr.Stage.packLog_spec a.steps
  have hsh : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.steps) = ⟨packLog a.steps + 4, 12⟩ := by
    show (⟨(ProverAsm.Model.Orch.shape a.steps).nLog, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = _
    rw [hn]
  have hle : inputs.size ≤ 2 ^ (packLog a.steps + 4) := by rw [hsize, ← hn]; exact ProverAsm.Model.KeccakGkr.Stage.steps_le a.steps
  have hb := blocksHold_fromCommitted hP hle (colOf_of_writtenBy hP hw) a.fresh (step := d) h.step.2
  rw [ofLane_colBuf, hsize] at hb
  unfold LayerArgs.witness ProverAsm.Model.KeccakGkr.Stage.stageWitness
  rw [hsh]
  exact hb

open ProverAsm.Model.KeccakGkr.Layer in
/-- **The first table's state is the one before round `4`.** -/
theorem first_core {padsIn : Array WRow} (hB : BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d))) (hP : 5 ≤ packLog a.steps) (hlen : a.claim.point.length = packLog a.steps + 1)
    (hpads : ∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow)) (h : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)) :
    ∃ ts pads, RdCore a 4 x x.st (firstTW a d x (firstPads a d x padsIn)) ts (firstPads a d x padsIn) pads := by
  have hcs : x.rs.length = 4 := ProverAsm.Model.KeccakGkr.Stage.layerAt_length (by omega) h
  have hst0 := at_state h
  have hb := at_basis h
  set P := packLog a.steps
  set st0 := packStart (layerMasks a.word P (11 - d)) (keccakInstanceWeights x.s) a.claim.point with hst0'
  have hrest : x.st.rest = a.claim.point.drop 4 := by rw [hst0, foldl_packFold_rest, hcs]; rfl
  have hlay := layoutOK_table hP hB
  have hL : tableLayout (layerView a.witness) = firstL a := by
    unfold tableLayout firstL
    rw [hB.nBlocks, segLog_two hB.segments]
    rfl
  have hrl : roundsOf a d = (layerView a.witness).rounds d := rfl
  have hlr : ((layerView a.witness).rounds d).length = 2 := by simp [LayerWitness.rounds, hB.segments]
  have hrows (z : ℕ) (hz : z < 2 ^ (P - 3)) (j : ℕ) (hj : j < 1600) : tableRows (layerMasks a.word P (11 - d)) x.s x.rs z j = x.st.get z j := by
    rw [hst0, foldl_packFold_get st0 x.rs (by rw [hcs]; exact show 4 ≤ a.claim.point.length by omega)
      (by rw [hcs, show st0.rest.length = P + 1 from hlen, show P + 1 - 4 = P - 3 by omega]; exact hz) hj, tableRows, hcs]
    rfl
  have hst : x.st.rest = a.claim.point.getD 4 0 :: a.claim.point.drop 5 := by rw [hrest, drop_four _ (by omega)]
  have hseg {seg : ℕ} (hs : seg < (tableLayout (layerView a.witness)).segments) : seg < 2 := by simpa [tableLayout, segLog_two hB.segments] using hs
  have hT := tablePassW_eq hb (layerView a.witness) (roundsOf a d) (roundData a x.s) x.rs (a.claim.point.drop 5) (firstL a) hpads
  have hd2 : ({ firstL a with segments := (roundsOf a d).length } : ProverAsm.Model.KeccakGkr.Layer.Rows) = firstL a := by rw [hrl, hlr]; rfl
  have eW : tablePassW (basisAt x.s) x.s (layerView a.witness) (roundsOf a d) (roundData a x.s) x.rs (a.claim.point.drop 5) (firstL a) padsIn =
      ((firstPass a d x (firstPads a d x padsIn)).1, firstPads a d x padsIn, (firstPass a d x (firstPads a d x padsIn)).2) := by
    unfold tablePassW
    dsimp only
    rw [hd2]
    rfl
  rw [eW] at hT
  obtain ⟨t1, t2, t3⟩ := hT
  dsimp only at t1 t2 t3
  set T := tablePass (layerView a.witness) (roundsOf a d) (roundData a x.s) x.s x.rs (a.claim.point.drop 5) (firstL a) (readPads x.s padsIn) with hTd
  have hlay' : LayoutOK (firstL a) (P - 3) := hL ▸ hlay
  refine ⟨⟨T.2.2.1, T.2.2.2, x.value a.claim, x.rs, [], firstL a, T.1⟩, T.2.1, ⟨by omega, hcs, hrest, ⟨⟨by rw [← t3]; rfl, by rw [← t3]; rfl, rfl, rfl, rfl, rfl, t1⟩, t2⟩, ?_, fun hq ↦ ?_⟩⟩
  · refine ⟨Nat.zero_le _, rfl, rfl, ?_, ?_, fun _ ↦ ?_, fun h0 ↦ absurd rfl h0, rfl⟩
    · rw [hrest, List.length_drop, hlen, show P + 1 - 4 = P - 3 by omega]
      exact hlay'
    · rw [hTd, ← hL]
      exact (tablePass_repr hP hB _ x.s x.rs _ (readPads x.s padsIn)).congr fun z hz j hj ↦ hrows z (hlay.total ▸ hz) j hj
    · show ValuesOK (kappaOf x.s) a.claim.weights.toArray x.st T.2.2
      rw [hTd, ← hL, hrl, tablePass_values hB.segments]
      have hL5 : LayoutOK (tableLayout (layerView a.witness)) ((a.claim.point.drop 5).length + 1) := by
        rw [List.length_drop, hlen, show P + 1 - 5 + 1 = P - 3 by omega]; exact hlay
      exact pass_valuesOK (roundData a x.s) hst _ _ hL5 (show 2 * (layerView a.witness).written ≤ 2 * (layerView a.witness).shape.nBlocks by have := hB.written_le; omega)
        (fun z hz j hj ↦ hrows z (by rwa [List.length_drop, hlen, show P + 1 - 5 + 1 = P - 3 by omega] at hz) j hj)
        (fun seg hs r hr j hj ↦ tableWrite_eq hP hB x.s x.rs (hseg hs) hr hj)
        (fun seg hs r h1 h2 j hj ↦ tablePads_eq hP hB x.s x.rs (readPads x.s padsIn) (hseg hs) h1 h2 hj)
  · have h4 : 4 ≤ (firstL a).m := by
      by_contra hm
      unfold firstTW firstPass passW at hq
      dsimp only at hq
      rw [ite_eq_left (by omega)] at hq
      exact Bool.noConfusion hq
    have h6 : 6 ≤ P := by
      by_contra h6
      have : P = 5 := by omega
      have e : (firstL a).m = 2 * 2 ^ (P - 5) := rfl
      rw [e, this] at h4
      exact absurd h4 (by decide)
    omega

end

#guard_axioms tableWr_eq
#guard_axioms first_core

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
