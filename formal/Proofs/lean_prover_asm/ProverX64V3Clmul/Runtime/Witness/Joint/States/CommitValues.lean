import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusHonest
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Script
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Opening
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Witness.LayoutHeap
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# What `prove_execution` has at the end of the commitment, as values

For the small honest run of `BusHonest.lean`, without a memory:

- `Vals`: the witness `W`, its stack `q` up to the last lane, the out-of-domain claim `z`, and the prover's transcript `ps` with its sponge `sp`. `vals_exist`: there are such values.
- `layoutMem`: the `Layout` that `layout_of` leaves for the run's sizes is `L1`. `slots_none`: its placements are never the witness's, as it has no place for a column with a slot of `q_keccak`.
- `sides_of`: a `Layout` in memory whose buffers do not wrap has the three sides of the bus as `prove_balance` reads them.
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

/-! ## The sides in a `Layout` -/

section
variable {d : DataMem} {a p : BitVec 64}

/-- A `Vec`'s elements do not wrap, as its buffer does not. -/
theorem vec_wrap {size n : Nat} (hv : VecAt d a p n) (h : ∀ b ∈ vecBuf d size a, NoWrap b.1 b.2) : NoWrap p (size * n) := by
  have hp := bufOf_eq hv
  obtain ⟨cap, h0, -, -, hle, -⟩ := hv
  have hc : fieldOf d a 0 = cap := fieldOf_of_usizeAt (by rwa [show off a (8 * 0) = a from BitVec.add_zero _])
  unfold vecBuf at h
  rw [hc, hp] at h
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · obtain rfl : n = 0 := by omega
    have := p.isLt
    unfold NoWrap
    omega
  · rw [ite_eq_right (by omega)] at h
    have := h _ List.mem_cons_self
    have := Nat.mul_le_mul_left size hle
    unfold NoWrap at *
    dsimp only at *
    omega

mutual

theorem coord_conv : ∀ (c : ProverAsm.Model.Layout.Coord) (a : BitVec 64), LCoordAt d a c → (∀ b ∈ coordBlocks d a c, NoWrap b.1 b.2) → ProverAsm.Contract.Bus.Balance.CoordAt d a (ofLayout c)
  | .const _, _, h, _ | .col _, _, h, _ | .scaled _ _, _, h, _ | .prod _ _ _, _, h, _ | .index, _, h, _ | .pub _, _, h, _ => by
    simpa only [LCoordAt, ofLayout, ProverAsm.Contract.Bus.Balance.CoordAt] using h
  | .sum cs, a, h, hb => by
    simp only [LCoordAt] at h
    obtain ⟨h1, p, h2, h3⟩ := h
    simp only [coordBlocks, bufOf_eq h2] at hb
    simp only [ofLayout, ProverAsm.Contract.Bus.Balance.CoordAt]
    have hl : (ofLayoutList cs).length = cs.length := by rw [ofLayoutList_eq, List.length_map]
    rw [hl]
    exact ⟨h1, p, h2, vec_wrap h2 fun b h ↦ hb b (List.mem_append_right _ h), coords_conv cs p h3 fun b h ↦ hb b (List.mem_append_left _ h)⟩

theorem coords_conv : ∀ (cs : List ProverAsm.Model.Layout.Coord) (p : BitVec 64), LCoordsAt d p cs → (∀ b ∈ coordsBlocks d p cs, NoWrap b.1 b.2) →
    ProverAsm.Contract.Bus.Balance.CoordsAt d p (ofLayoutList cs)
  | [], _, _, _ => by simp only [ofLayoutList, ProverAsm.Contract.Bus.Balance.CoordsAt]
  | c :: cs, p, h, hb => by
    simp only [LCoordsAt] at h
    simp only [coordsBlocks] at hb
    simp only [ofLayoutList, ProverAsm.Contract.Bus.Balance.CoordsAt]
    exact ⟨coord_conv c p h.1 fun b h ↦ hb b (List.mem_append_left _ h), coords_conv cs _ h.2 fun b h ↦ hb b (List.mem_append_right _ h)⟩

end

theorem blocks_mem : ∀ (bs : List ProverAsm.Model.Layout.Block) (p : BitVec 64) (i : Nat) (h : i < bs.length), ∀ b ∈ coordsVecBlocks d (off p (40 * i)) bs[i].coords, b ∈ blocksBlocks d p bs
  | b0 :: bs, p, 0, _, b, hb => by
    rw [blocksBlocks]
    refine List.mem_append_left _ ?_
    rwa [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at hb
  | b0 :: bs, p, i + 1, h, b, hb => by
    rw [blocksBlocks]
    refine List.mem_append_right _ (blocks_mem bs (off p 40) i (Nat.lt_of_succ_lt_succ h) b ?_)
    rwa [show off (off p 40) (40 * i) = off p (40 * (i + 1)) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]

/-- A `Vec<Block>` as `prove_balance` reads it. -/
theorem blocks_conv {bs : List ProverAsm.Model.Layout.Block} (h : LBlocksVecAt d a bs) (hb : ∀ b ∈ blocksVecBlocks d a bs, NoWrap b.1 b.2) :
    ∃ p, VecAt d a p (bs.map ofLayoutBlock).length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (bs.map ofLayoutBlock) := by
  obtain ⟨p, hv, hi⟩ := h
  unfold blocksVecBlocks at hb
  rw [bufOf_eq hv] at hb
  refine ⟨p, by rwa [List.length_map], fun i h ↦ ?_⟩
  have h' : i < bs.length := by rwa [List.length_map] at h
  obtain ⟨⟨q, hq, hc⟩, h2, h3⟩ := hi i h'
  have hb' : ∀ b ∈ coordsVecBlocks d (off p (40 * i)) bs[i].coords, NoWrap b.1 b.2 := fun b hx ↦ hb b (List.mem_append_left _ (blocks_mem bs p i h' b hx))
  unfold coordsVecBlocks at hb'
  rw [bufOf_eq hq] at hb'
  rw [List.getElem_map]
  have hl : (ofLayoutBlock bs[i]).coords.length = bs[i].coords.length := List.length_map _
  have ho : ∀ k, off (off p (40 * i)) k = off p (40 * i + k) := fun k ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨q, by rw [hl]; exact hq, by rw [hl]; exact vec_wrap hq fun b hx ↦ hb' b (List.mem_append_right _ hx), ?_⟩, by rw [ho]; exact h2, by rw [ho]; exact h3⟩
  show ProverAsm.Contract.Bus.Balance.CoordsAt d q (bs[i].coords.map ofLayout)
  rw [← ofLayoutList_eq]
  exact coords_conv _ _ hc fun b hx ↦ hb' b (List.mem_append_left _ hx)

/-- **The three sides of the bus** in a `Layout` whose buffers do not wrap. -/
theorem sides_of {W : Witness} (hW : Honest W) (h : LayoutAt d a L1) (hb : ∀ b ∈ layoutBlocks L1 d a, NoWrap b.1 b.2) :
    (∃ p, VecAt d a p (sidesOf W.layout).1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W.layout).1) ∧
    (∃ p, VecAt d (off a 24) p (sidesOf W.layout).2.1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W.layout).2.1) ∧
    ∃ p, VecAt d (off a 48) p (sidesOf W.layout).2.2.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W.layout).2.2 := by
  rw [hW.sides]
  obtain ⟨h1, h2, h3, -⟩ := h
  unfold layoutBlocks at hb
  exact ⟨blocks_conv h1 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto), blocks_conv h2 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto),
    blocks_conv h3 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto)⟩

end

#guard_axioms vals_exist
#guard_axioms slots_none
#guard_axioms sides_of

end ProverAsm.Witness.CommitTwo
