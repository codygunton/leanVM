module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverAsm.Model.KeccakGkr.Layer.Local
public import ProverAsm.Model.KeccakGkr.Layer.Equiv
import ProverAsm.Heavy

/-!
# The layer after its rounds over the table, step by step (the model)

What the code does from directive 8263 on is `finishLayer` of the table's last row. `restAt n t cs` is what is left of it after `n` position rounds, which left the tables `t` and gave the challenges `cs`.

- `drive_rest`: the layer's script and the one that is left at 8263 give the same claim and transcript;
- `drive_round`: one position round: three coefficients sent, a challenge drawn, the tables folded;
- `drive_end`: after the last round: three values sent, `β` drawn, the next claim.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerRest layerAt_spec packRounds)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open ProverAsm.Statement.Transcript (observed sampled)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (LayerArgs)

@[expose] public section

/-- The position tables before the first round. -/
def tab0 (w row : Nat → E) : Array LocalEntry :=
  Array.ofFn (n := keccakBits) fun j ↦ ⟨w j.val, row j.val, row (keccakAlong j.val 1), row (keccakAlong j.val 2)⟩

/-- The next claim, from the last tables, the rounds' challenges, `β` and the point. -/
def claimOf (s : E) (point : List E) (e : LocalEntry) (cs : List E) (beta : E) : KeccakClaim :=
  ⟨e.t0 + beta * (e.t1 + beta * e.t2), muAt s, point, linearTranspose (chiWeights (eqTable cs) beta)⟩

/-- **What is left of the layer** after `n` of the `11` position rounds. -/
def restAt (s : E) (point : List E) (n : Nat) (t : Array LocalEntry) (cs : List E) : Script KeccakClaim :=
  (localRounds (sumE (muAt s)) (keccakLocalBits - n) t cs).bind fun (t, cs) ↦
  let e := t.getD 0 ⟨0, 0, 0, 0⟩
  (Script.sendList [e.t0, e.t1, e.t2]).bind fun _ ↦ Script.sampleE.bind fun beta ↦ Script.ret (claimOf s point e cs beta)

/-- The transcript after the scalars `a`, `b`, `c` and a draw: the challenge and the sponge. -/
def sent3 (sp : Sponge) (a b c : E) : E × Sponge := sampled (observed (observed (observed sp a) b) c)

end

public section

theorem rounds_succ (κ : E) (m : Nat) (t : Array LocalEntry) (cs : List E) : localRounds κ (m + 1) t cs =
    (Script.sendList ((localRound (localPad t) κ).headD 0 :: (localRound (localPad t) κ).drop 2)).bind fun _ ↦ Script.sampleE.bind fun c ↦ localRounds κ m (localFold t c) (cs ++ [c]) := rfl

theorem rounds_zero (κ : E) (t : Array LocalEntry) (cs : List E) : localRounds κ 0 t cs = .ret (t, cs) := rfl

attribute [local irreducible] localRounds

/-- `finishLayer` is the script before the first round. -/
theorem finish_rest (claim : KeccakClaim) (s : E) (point : List E) (row : Row) :
    finishLayer claim s point row = restAt s point 0 (Array.ofFn (n := keccakBits) fun j ↦
      ⟨claim.weights.getD j.val 0, row.getD j.val 0, row.getD (keccakAlong j.val 1) 0, row.getD (keccakAlong j.val 2) 0⟩) [] := rfl

/-- … with the tables by the row's values. -/
theorem finish_tab (claim : KeccakClaim) (s : E) (point : List E) (row : Row) (f : Nat → E) (h : ∀ i < keccakBits, row.getD i 0 = f i) :
    finishLayer claim s point row = restAt s point 0 (tab0 (fun j ↦ claim.weights.getD j 0) f) [] := by
  rw [finish_rest]
  refine congrArg (restAt s point 0 · []) (congrArg (Array.ofFn (n := keccakBits)) (funext fun j ↦ ?_))
  rw [h _ j.isLt, h _ (along_lt j.isLt 1), h _ (along_lt j.isLt 2)]

/-- The last row's scalars. -/
theorem row_get (x : LayerState) {j : Nat} (hj : j < keccakBits) : x.row.getD j 0 = x.st.get 0 j := by
  unfold LayerState.row
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

theorem ofFn_get (f : Nat → E) {i : Nat} (hi : i < keccakBits) : (Array.ofFn (n := keccakBits) fun j ↦ f j.val).getD i 0 = f i := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

/-- After all rounds over the table, the position rounds are left. -/
theorem rest_finish (claim : KeccakClaim) (x : LayerState) :
    layerRest claim claim.point.length x = finishLayer claim x.s x.rs (Array.ofFn (n := keccakBits) fun j ↦ x.st.get 0 j.val) := by
  rw [finishLayer_eq claim x.s x.rs (x.st.get 0)]
  have e : packRounds claim x.s [] x.st = .ret ([], x.st) := rfl
  unfold layerRest
  rw [List.drop_length, e, ProverAsm.Script.ret_bind]
  generalize sumcheckBy _ _ _ _ = F
  simp only [List.append_nil]

/-- **The layer's script from 8263 on**: the layer after all rounds over the table, then the position rounds from the table's last row. -/
theorem drive_rest {a : LayerArgs} {d : Nat} {x : LayerState} {sp : Sponge} {pf : List UInt8} (h : drive (a.at_ d a.claim.point.length) a.sponge a.proof = some (x, sp, pf)) :
    drive (layerProve a.word (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d a.claim) a.sponge a.proof =
      drive (restAt x.s x.rs 0 (tab0 (fun j ↦ a.claim.weights.getD j 0) fun j ↦ x.row.getD j 0) []) sp pf := by
  rw [← finish_tab a.claim x.s x.rs _ _ fun i hi ↦ (ofFn_get (x.st.get 0) hi).trans (row_get x hi).symm, ← rest_finish, layerAt_spec a.claim.point.length, drive_bind]
  unfold LayerArgs.at_ at h
  rw [h, Option.bind_some]

/-- The four coefficients of a position round. -/
theorem localRound_length (κ : E) (t : Array LocalEntry) : (localRound t κ).length = 4 :=
  ProverAsm.Model.Gkr.length_sumCoeffs _ _ _ fun _ _ ↦ by simp [localPair]

/-- **A position round.** -/
theorem drive_round {s : E} {point : List E} {n : Nat} (hn : n < 11) {t : Array LocalEntry} {cs : List E} {sp : Sponge} {pf : List UInt8} {c0 c2 c3 : E}
    (h0 : (localRound (localPad t) (sumE (muAt s))).getD 0 0 = c0) (h2 : (localRound (localPad t) (sumE (muAt s))).getD 2 0 = c2) (h3 : (localRound (localPad t) (sumE (muAt s))).getD 3 0 = c3) :
    drive (restAt s point n t cs) sp pf =
      drive (restAt s point (n + 1) (localFold t (sent3 sp c0 c2 c3).1) (cs ++ [(sent3 sp c0 c2 c3).1])) (sent3 sp c0 c2 c3).2 (pf ++ c0.toBytes ++ c2.toBytes ++ c3.toBytes) := by
  have hl := localRound_length (sumE (muAt s)) (localPad t)
  unfold restAt
  rw [show keccakLocalBits - n = (keccakLocalBits - (n + 1)) + 1 by show 11 - n = 11 - (n + 1) + 1; omega]
  rw [rounds_succ]
  generalize localRounds (sumE (muAt s)) (keccakLocalBits - (n + 1)) = R
  generalize localRound (localPad t) (sumE (muAt s)) = L at *
  obtain ⟨a0, a1, a2, a3, rfl⟩ : ∃ a0 a1 a2 a3, L = [a0, a1, a2, a3] := by
    match L, hl with
    | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
  cases h0; cases h2; cases h3
  rfl

/-- **After the last round.** -/
theorem drive_end {s : E} {point : List E} {t : Array LocalEntry} {cs : List E} {sp : Sponge} {pf : List UInt8} {e : LocalEntry} (he : t.getD 0 zeroEntry = e) :
    drive (restAt s point 11 t cs) sp pf =
      some (claimOf s point e cs (sent3 sp e.t0 e.t1 e.t2).1, (sent3 sp e.t0 e.t1 e.t2).2, pf ++ e.t0.toBytes ++ e.t1.toBytes ++ e.t2.toBytes) := by
  subst he
  unfold restAt
  rw [show keccakLocalBits - 11 = 0 from rfl, rounds_zero]
  generalize claimOf s point = F
  rfl

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.drive_rest
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.drive_round
