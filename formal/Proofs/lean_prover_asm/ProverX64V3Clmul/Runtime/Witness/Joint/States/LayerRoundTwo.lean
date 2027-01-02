import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerSkipTwo
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Libs
import ProverAsm.Heavy

/-!
# The premises of the rounds of `prove_layer` hold together, with two threads

`layer_round_two`: at the call of `layer_skip_two`, for each layer, with a ready pool of two threads, all premises of `ProveLayer.Round.roundCtx` hold. So `RoundCtx` holds there, with its parts: the callees' contracts and stacks
(`CoefCtx`), the placed jobs, what the linked file has (`PassFile`), and the library at the two dispatches (`SiteLib`).

The state is built: no run is shown to reach it. Nothing uses where the library's code is.
-/

namespace ProverAsm.Witness.LayerTwo

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues ProverAsm.Witness.ImageWindows
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.Place.All (cellsAt)
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip (LinkedAt)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (RoundLinked RoundCtx)
open ProverX64V3Clmul.Mle.EvalPar (calleeStack)

/-- **The vtables of the two jobs do not wrap around.** -/
theorem round_linked [Kraken.Labels] {G C : Label → Nat} (hF : HostFacts G C) : RoundLinked := by
  have one : ∀ {l : Label}, (addrOf l + BitVec.ofNat 64 0).toNat = idxAddr proveLabels l + 0 ∧ 0x1000000 ≤ idxAddr proveLabels l ∧ idxAddr proveLabels l + 0 + 48 ≤ 0x5000000 → NoWrap (addrOf l) 48 := fun {l} h ↦ by
    have e : (addrOf l).toNat = idxAddr proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
    have := h.2.2
    unfold NoWrap
    omega
  exact ⟨one (part_at hF (l := ProveLayer.foldK.vt) (by decide +kernel) (o := 0) (n := 48) (by decide)), one (part_at hF (l := ProveLayer.tabK.vt) (by decide +kernel) (o := 0) (n := 48) (by decide))⟩

open ProverAsm.Witness.ColdLib

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of the rounds hold together**, with two threads, for each layer, and `RoundCtx` with them. -/
theorem layer_round_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProveLayer.Row.BusCalls rt S0 Sw tb cell off ∧ HoleOff rt ∧ Placed ProveLayer.Row.layerCode k ∧ ProveLayer.Row.layerStack S0 ≤ S ∧
    rt.budget = S0 ∧ RoundLinked ∧ ∀ n < keccakDepth, ∃ (a : ProveLayer.Row.LayerArgs) (m : MachineData), a.X.T = 2 ∧ 640 * a.X.T < 2 ^ 63 ∧ ProveLayer.Row.LayerEntry rt S tb cell off a n m ∧ LinkedAt rt S tb a m ∧
      ∃ Sj, RoundCtx rt S a m k S0 S0 (calleeStack S0) (S0 + 80) S0 Sj := by
  obtain ⟨_⟩ := end_exists
  have hB := States.busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := ProveLayer.ToSkip.placed_in hB.list 6 34 rfl rfl
  obtain ⟨col, -, hcol⟩ := column_exists 5 #[(default : KeccakState)]
  obtain ⟨cl, hp, hw, hmu⟩ := claim_exists
  have hB' : ProveLayer.Row.BusCalls _ _ _ _ _ _ := ⟨hB.list, hB.more, hB.contracts, hB.df, Nat.le_trans (by omega) hB.worker⟩
  refine ⟨_, _, _, _, _, _, k, ProveLayer.Row.layerStack States.holeLib.budget, hB', States.holeOff_lib, hk, Nat.le_refl _, rfl, round_linked hostFacts2, fun n hn ↦ ?_⟩
  obtain ⟨a, m, h1, h2, h3⟩ := layer_linked_two (B := States.libBudget) (S := ProveLayer.Row.layerStack States.holeLib.budget) hostFacts2 ColdFill.threads2 (by decide) (inputs := #[default]) (Nat.le_refl 1) (by decide) hcol hn hp hw hmu
  rw [show cellW = tbP + addrOf workerIdDtpoffLabel from by rw [tb_eq]; rfl] at h2
  have hT : 640 * a.X.T < 2 ^ 63 := by rw [h1]; decide
  exact ⟨a, m, h1, hT, h2, h3, ProveLayer.Round.roundCtx hB' States.holeOff_lib hk (Nat.le_refl _) rfl h2 h3 (round_linked hostFacts2) hT⟩

#guard_axioms layer_round_two

end ProverAsm.Witness.LayerTwo
