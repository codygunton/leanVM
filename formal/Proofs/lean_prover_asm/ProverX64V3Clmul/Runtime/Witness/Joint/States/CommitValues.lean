import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusHonest
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Script
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Opening
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Witness.LayoutHeap
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.SidesOf
import ProverAsm.Heavy

/-!
# What `prove_execution` has at the end of the commitment, as values

For the small honest run of `BusHonest.lean`, without a memory:

- `Vals`: the witness `W`, its stack `q` up to the last lane, the out-of-domain claim `z`, and the prover's transcript `ps` with its sponge `sp`. `vals_exist`: there are such values.
- `layoutMem`: the `Layout` that `layout_of` leaves for the run's sizes is `L1`. `slots_none`: its placements are never the witness's, as it has no place for a column with a slot of `q_keccak`.
-/

namespace ProverAsm.Witness.CommitTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Model.Bus.Stages ProverAsm.Model.Bus.Balance
open ProverAsm.Model.Transcript (ProverState Holds)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Contract.Bus.Balance (sidesOf)
open ProverAsm.Model.Whir.Recursive (play)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput
open ProverAsm.Witness.LayoutHeap (layoutK layoutK_eq)
open ProverAsm.Statement.Commit ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverX64V3Clmul.Shim.ProveJoin.Rows (BusStart)

set_option maxRecDepth 100000

/-! ## The witness -/

theorem rows_of {W : Witness} (h : Honest W) : W.rows = [1, 0, 0, 0, 0, 0] := by
  have hW := h.witness
  unfold witness? at hW
  rw [ite_eq_left replay_small.boundary] at hW
  dsimp only at hW
  rw [show runSteps (powIndex sRun.logMemorySize) (powIndex sInput.prog.logSize) sInput.prog sRun = some #[sStep] from replay_small.replay] at hW
  dsimp only at hW
  split at hW
  · obtain ⟨L, -, rfl⟩ := Option.map_eq_some_iff.1 hW
    exact tabs_small
  · exact absurd hW (by simp)

/-- **The prover's `Layout` of the run's sizes** has the witness's numbers. -/
theorem layoutMem {W : Witness} (h : Honest W) : L1.placements = ProverAsm.Model.Witness.Columns.stackedPlacements W.layout ∧ L1.taus.toList = W.layout.tableLogHeights ∧ L1.rows.toList = W.rows ∧
    L1.shape = ⟨W.layout.stackLog, W.layout.stackLanes⟩ := by
  have e := ProverAsm.Model.Layout.layoutOf_eq (rows := #v[1, 0, 0, 0, 0, 0]) (show buildLayout (bytecodeWords sInput.prog) 2 (#v[1, 0, 0, 0, 0, 0] : Vector Nat 6).toList = some W.layout from h.layout)
  dsimp only at e
  rw [h.code.2, layoutK_eq, show layoutK 1 2 #v[1, 0, 0, 0, 0, 0] = L1 by unfold L1; rfl] at e
  obtain ⟨h1, -, -, -, h2, h3⟩ := e
  exact ⟨h2, h1, by rw [rows_of h]; unfold L1; rfl, h3⟩

theorem shape1 : L1.shape = ⟨16, 50⟩ := by decide +kernel

theorem mu_of {W : Witness} (h : Honest W) : W.layout.stackLog = 16 ∧ W.layout.stackLanes = 50 := by
  have := (layoutMem h).2.2.2.symm.trans shape1
  exact ⟨congrArg (·.mu) this, congrArg (·.nLanes) this⟩

/-- **The placements in the prover's memory are not the witness's**: column 74 has a slot of `q_keccak`, so the specification gives it a place, and the prover's `Layout` has none. -/
theorem slots_none {W : Witness} (h : Honest W) : L1.placements ≠ W.layout.placements := fun e ↦ by
  have h1 : L1.placements.getD 74 none = none := by decide +kernel
  have h2 : (W.layout.placements.getD 74 none).isSome := by
    obtain ⟨-, -, -, -, hP⟩ := ProverAsm.Model.Layout.buildLayout_some h.layout
    rw [← show _ = W.layout.placements from congrArg Prod.fst hP, h.heights, h.code.2]
    obtain ⟨off, ho⟩ := ProverAsm.Model.Orch.placementsOf_getD (columnKappas 2 1 [0, 0, 0, 0, 0, 9])
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (show (keccakSlot 74).isSome by decide +kernel)
    rw [ho 74 (by decide +kernel), hs]
    rfl
  rw [e] at h1
  rw [h1] at h2
  cases h2

/-! ## The transcript -/

theorem duplex_ground (π : KeccakState → KeccakState) (fs : ProverAsm.Model.Transcript.FsState) : (fs.duplex π).2.ground = fs.ground := by
  unfold ProverAsm.Model.Transcript.FsState.duplex
  generalize π fs.state = s
  rfl

theorem sample_ground {π : KeccakState → KeccakState} {ps : ProverState} (h : ps.fs.ground = none) : (ps.sample π).2.fs.ground = none ∧ (ps.sample π).2.proof = ps.proof := by
  constructor
  · rw [ProverAsm.Model.Transcript.sample_fs, ProverAsm.Model.Transcript.FsState.sample, h]
    exact (duplex_ground π _).trans h
  · unfold ProverState.sample
    generalize ps.fs.sample π = r
    rfl

theorem absorb_ground (π : KeccakState → KeccakState) (fs : ProverAsm.Model.Transcript.FsState) (x : E) (t : UInt64) : (fs.absorb π x t).ground = fs.ground := by
  have h : (if fs.nPending = rateScalars then (fs.duplex π).2 else fs).ground = fs.ground := by
    split
    · exact duplex_ground π fs
    · rfl
  unfold ProverAsm.Model.Transcript.FsState.absorb
  exact h

theorem observe_ground {π : KeccakState → KeccakState} {fs : ProverAsm.Model.Transcript.FsState} {x : E} (h : fs.ground = none) : (fs.observe π x).ground = none :=
  (absorb_ground π fs x _).trans h

theorem scalar_proof (π : KeccakState → KeccakState) (ps : ProverState) (x : E) : (ps.addScalar π x).proof = ps.proof ++ x.toBytes ∧ (ps.addScalar π x).fs = ps.fs.observe π x := by
  unfold ProverState.addScalar ProverState.send
  generalize ps.fs.observe π x = f
  exact ⟨rfl, rfl⟩

theorem length_E (x : E) : x.toBytes.length = 24 := rfl

theorem ood_run {π : KeccakState → KeccakState} (stack : Array K) : ∀ (n : Nat) (ps : ProverState) (k : List E → List E) (c : Nat), (∀ z, (k z).length = z.length + c) → ps.fs.ground = none →
    ∀ {r}, play π ((Script.sampleN n).bind fun z ↦ (Script.sendE (mleK stack (k z))).bind fun _ ↦ .ret (k z, mleK stack (k z))) ps = some r →
      r.1.1.length = n + c ∧ r.2.proof.length = ps.proof.length + 24 ∧ r.2.fs.ground = none
  | 0, ps, k, c, hk, hg, r, h => by
    have h' : some ((k [], mleK stack (k [])), ps.addScalar π (mleK stack (k []))) = some r := h
    obtain rfl := Option.some.inj h'
    obtain ⟨e1, e2⟩ := scalar_proof π ps (mleK stack (k []))
    dsimp only
    rw [e1, e2, List.length_append, length_E]
    exact ⟨by rw [Nat.zero_add]; exact (hk []).trans (Nat.zero_add _), rfl, observe_ground hg⟩
  | n + 1, ps, k, c, hk, hg, r, h => by
    rw [Script.sampleN_succ_bind] at h
    obtain ⟨g1, g2⟩ := sample_ground (π := π) hg
    have := ood_run stack n (ps.sample π).2 (fun z ↦ k ((ps.sample π).1 :: z)) (c + 1) (fun z ↦ by rw [hk, List.length_cons]; omega) g1 h
    rw [g2] at this
    exact ⟨by rw [this.1]; omega, this.2⟩

theorem scalars_run {π : KeccakState → KeccakState} : ∀ (xs : List E) (ps : ProverState), ps.fs.ground = none → (ps.addScalars π xs).fs.ground = none ∧ (ps.addScalars π xs).proof.length = ps.proof.length + 24 * xs.length
  | [], _, h => ⟨h, rfl⟩
  | x :: xs, ps, h => by
    obtain ⟨e1, e2⟩ := scalar_proof π ps x
    obtain ⟨h1, h2⟩ := scalars_run xs (ps.addScalar π x) (by rw [e2]; exact observe_ground h)
    have e : ps.addScalars π (x :: xs) = (ps.addScalar π x).addScalars π xs := by unfold ProverState.addScalars; rw [List.foldl_cons]
    rw [e]
    refine ⟨h1, h2.trans ?_⟩
    rw [e1, List.length_append, length_E, List.length_cons]
    omega

/-! ## All values -/

/-- **The values at the end of the commitment.** -/
structure Vals (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : Prop where
  honest : Honest W
  start : BusStart sInput W z ps
  holds : Holds ps.fs sp
  ground : sp.ground = none
  proof : ps.proof.length = 248
  point : z.1.length = 16
  cut : ProverAsm.Model.OrchA.StackCut q.toArray W.stack W.layout.stackLog
  len : q.length = 51200

/-- **There are such values.** -/
theorem vals_exist : ∃ W z ps sp q, Vals W z ps sp q := by
  obtain ⟨W, h⟩ := honest_exists
  obtain ⟨hm, hl⟩ := mu_of h
  obtain ⟨q, hq, hn⟩ := ProverX64V3Clmul.Shim.ProveJoin.Examples.cut_witness h.witness
  obtain ⟨z, ps, ho, -⟩ := opened_run (π := keccakF1600) (α := Unit) (β := Unit) (W.announce sInput.rho) (stackWordFast W.layout.stackLog sInput.rho W.stack) W.stack W.layout.stackLog 0
    (W.layout.stackLog - 6 + sInput.rho) 0 (.new keccakF1600 (fiatShamirIv (bytecodeWords sInput.prog)) (publicInputDigest sInput.input)) (fun _ _ ↦ .ret ()) (fun _ ↦ .ret ()) rfl
  have ho' : opened keccakF1600 W sInput.rho (W.layout.stackLog - 6 + sInput.rho) (.new keccakF1600 (fiatShamirIv (bytecodeWords sInput.prog)) (publicInputDigest sInput.input)) =
      some ((z, mleK W.stack z), ps) := ho
  obtain ⟨sp, hs⟩ := ProverX64V3Clmul.Shim.ProveJoin.Examples.opened_holds ho'
  have hr : ∀ (a : ProverState) (x : Digest256), (a.addRoot keccakF1600 x).fs = (a.fs.observe keccakF1600 (KeccakHash.digestHalves x).1).observe keccakF1600 (KeccakHash.digestHalves x).2 ∧
      (a.addRoot keccakF1600 x).proof = a.proof ++ KeccakHash.digestBytes x := fun a x ↦ ⟨rfl, rfl⟩
  obtain ⟨g1, g2⟩ := scalars_run (π := keccakF1600) (W.announce sInput.rho) (.new keccakF1600 (fiatShamirIv (bytecodeWords sInput.prog)) (publicInputDigest sInput.input)) rfl
  obtain ⟨k1, k2, k3⟩ := ood_run W.stack W.layout.stackLog _ id 0 (fun _ ↦ rfl) (by rw [(hr _ _).1]; exact observe_ground (observe_ground g1)) ho
  have e8 : (W.announce sInput.rho).length = 8 := by unfold Witness.announce; rw [List.length_map, List.length_append, List.length_cons, rows_of h]; rfl
  refine ⟨W, _, ps, sp, q, h, ⟨⟨sRun, execution_small, h.witness⟩, ho'⟩, hs, hs.ground.symm.trans k3, ?_, by rw [k1, hm], hq, ?_⟩
  · refine k2.trans ?_
    rw [(hr _ _).2, List.length_append, g2, e8, ProverAsm.Commit.X64.Finish.length_digestBytes]
    rfl
  · obtain ⟨n, -, hs, -⟩ := hq
    have hs : q.length = n * 2 ^ (W.layout.stackLog - 6) := hs
    rw [hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _), hl] at hn
    rw [hs, hn, hm]
    rfl

#guard_axioms vals_exist
#guard_axioms slots_none

end ProverAsm.Witness.CommitTwo
