module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Join
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndIn
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndPost
import ProverAsm.Runtime.X64.FinishGrowKg
import all ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy

/-!
# The last stretch of `prove_layer` (x86-64)

`last_stretch`: from the last row in the standard basis (8263) to the return, or a refused allocation. It joins the eleven rounds over the positions (`to_end`) with the end: the last entry's scalars are sent, the last challenge is drawn, the claim's
value, its instances' weights and its positions' weights are made, and the function returns with its contract.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize addScalarStack duplexStack)
open ProverAsm.Model.KeccakGkr.Stage (packLog layerAt_length)
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round (growSym)
open ProverAsm.Model.KeccakGkr.Layer (zeroEntry)
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor post_abort)
open ProverX64V3Clmul.KeccakGkr.Prove (drive ProveLayerPost)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs layerStack LayerEntry)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Layer.MuAt (muFrame)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (calleeStack claimStack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip Join Start

set_option Elab.async false

public section

/-- **`RawVec<[F192; 4]>::grow_one` ends at its return or at a failed allocation.** -/
theorem f192x4_grow_abort [Host] {rt : Runtime} {S Sr k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne.code k) (hf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 96 ≤ S) : GrowOneAbortFor growSym 96 8 rt S := by
  intro σ0 h m0 ⟨hpre, hfit⟩
  rw [show Kraken.label! growSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (ProverAsm.Runtime.X64.GrowOne.entry_step (Sf := Sr + 48) (al := 8) (Pre := fun σ ↦ ProverAsm.Runtime.X64.FinishGrowKg.FgPreKg rt (Sr + 48) 96 σ) hp
    (ProverAsm.Runtime.X64.GrowOneCopies.f192x4WE.trans (rfl : _ = some [callLeaf ProverAsm.Runtime.X64.GrowOneCopies.kgkrFgSym 96 none 15])) (ProverAsm.Runtime.X64.FinishGrowKg.fg_spec hf hmal hre (Nat.le_refl _)) (by decide) (fun σ m hc h8 _ ↦ ?_) (by omega) (by decide) hpre)
    fun st ⟨g, hA⟩ ↦ post_abort hp (ProverAsm.Runtime.X64.GrowOneCopies.f192x4WP.trans rfl) hpre hfit (by omega) (by decide) (by decide) hA
  obtain ⟨c1, c2, -, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hc
  exact ⟨c1, c2, b1, b2, b3, b4, b5, b6, b7, b8, by rw [h8]; rfl⟩

section
variable [Host] {rt : Runtime} {S0 Sw off k S d : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {rw' : BitVec 64} {y : ProverAsm.Model.KeccakGkr.Stage.LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {σ : RtState} {st : MachineState}

/-- **From the last row in the standard basis to the return**, for a result at a multiple of 8. -/
theorem last_run (R : RowCall rt S0 Sw tb cell off k S a d m0) (ho8 : (reg m0 .rdi).toNat % 8 = 0) (H : RowCut rt S a d m0 lines P rw' y sp pf pv σ st.data) (hp8 : P.point.toNat % 8 = 0) (hpc : st.pc = Host.addrOf (k + 8263)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ProveLayerPost rt S a.σ a.X a.lines (fun _ ↦ layerProve a.word (packLog a.steps)) a.witness a.claim a.table a.pads a.sponge a.proof a.openings a.heap m0 st'.data) st := by
  have h := R.entry
  have hL := R.calls.list
  have hCo := R.calls.contracts
  have hw := R.calls.worker
  have he : LEntry (a.call rt S m0) := h.entry R.stack
  have hS' : 108664 + S0 ≤ S := R.stack
  have hp : NativeRustcX64.Placed code k := R.placed
  obtain ⟨t1, t2, t3⟩ := h.thread
  have hT := entry_threads h
  have fits : ∀ {n}, n ≤ 34112 + S0 → Fits (a.call rt S m0) n := fun {n} hn ↦ by
    show n + 74552 ≤ S
    omega
  have e6 : calleeStack S0 = max S0 24 + 280 := rfl
  have e7 : claimStack S0 = max S0 24 + 152 := rfl
  obtain ⟨h1, -, h3, -, h5, h6, h7, h8, h9, -⟩ := contracts_up hCo.1 (Nat.le_refl S0)
  obtain ⟨_, p1⟩ := placed_in hL 3 12 rfl rfl
  obtain ⟨_, p2⟩ := placed_in hL 11 34 rfl rfl
  obtain ⟨_, p3⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, p4⟩ := placed_in hL 6 28 rfl rfl
  obtain ⟨_, p5⟩ := placed_in hL 3 4 rfl rfl
  have hadd : addScalarStack (S0 + 80) ≤ 34112 + S0 := by
    unfold addScalarStack
    have : duplexStack ≤ 30000 := by decide
    omega
  have hC : ProveLayer.Rows.Round.Callees (a.call rt S m0) S0 (S0 + 96) (S0 + 80) :=
    ⟨h5, h9, fits (by omega), f192x4_grow_abort p1 p2 h5 h7 (Nat.le_refl _), fits (by omega), addScalar_at hL hCo R.hole, fits hadd, ProverAsm.Transcript.X64Tier.Duplex.duplex_spec p3⟩
  have hlen := at_sent H.drive
  have hpr := h.proof
  have N := h.nums
  have hpt := h.point
  have hhi := N.high
  have hrs : y.rs.length = a.claim.point.length := layerAt_length (Nat.le_refl _) H.drive
  have G := to_end (s0 := st) hp he hC h.weights h.ground (by omega) H hpc
  refine ((G.bind fun s1 ⟨gS, v, hG, hK, hn, M, hA⟩ ↦ ?_) (.refl _)).mono fun _ h ↦ h.2
  obtain ⟨T, Q, E1⟩ := end_in H hG hK (by rw [M.size, hn]; rfl) (M.cs.trans hn) hA
  have hsl : v.pf.length + 72 < 2 ^ 61 := by have := M.len; rw [hn] at this; omega
  have hdr := M.model
  rw [hn, drive_end rfl] at hdr
  have hg3 : (sp3 v.sp (v.t.getD 0 zeroEntry)).ground = none := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans M.ground))
  refine sends3 hp he hC.add hC.hSa M.ground hsl E1 fun s2 lines2 pv2 σ2 A2 r15 hd2 sc2 ↦ ?_
  refine draw1 hp he hC.dup hg3 A2 r15 hd2 sc2 fun s3 A3 hd3 sc3 b3 ↦ ?_
  refine value1 hp he A3 hd3 sc3 b3 fun s4 A4 hd4 vp4 am4 ↦ ?_
  refine to_chi hp he (fun σ s ↦ Layer.MuAt.muAt_hole p4 p5 h5 h1 h9 σ s) (fits (by show S0 + 432 + 160 ≤ _; omega)) (eqTable_at (X := a.X) hL hCo (by omega) (entry_block h) t2 t3 (by omega)) (by omega)
    (fits (by show 64 + (240 * (11 / 10 + 1) + calleeStack S0) ≤ _; omega)) h6 (fits (by omega)) (M.cs.trans hn) A4 hd4 vp4 am4 fun s5 Eb C H5 ↦ ?_
  refine ChAt.loop hp he (fun s6 H6 ↦ ?_) (n := 1600) (j := 0) rfl (by decide) H5
  refine lanes hp he h3 (fits (by omega)) H6 fun s7 H7 ↦ ?_
  refine cols hp he h3 (fits (by omega)) H7 fun s8 H8 ↦ ?_
  refine nexts hp he h5 (fits (by omega)) H8 fun s9 w1 H9 hw8 ↦ ?_
  have hptK : (P.point, 24 * a.claim.point.length) ∈ rowBl a P rw' := List.mem_append_left _ (by rw [Round.blocks_split]; simp)
  have hne : (P.point, 24 * y.rs.length) ≠ (w1, 38400) := fun e ↦ by
    obtain ⟨_, _, _, A9⟩ := H9.at_
    rw [hrs] at e
    refine (List.nodup_cons.mp (run_nodup A9.run)).1 (e ▸ ?_)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hptK)))
  refine to_leave hp he h1 h9 (fits (by omega)) rfl H9 fun s10 H10 ↦ ?_
  rw [← hrs] at H10
  have h8d : (reg m0 .r8).toNat = d := by
    rw [h.step.1, BitVec.toNat_ofNat]
    have : d < 12 := h.step.2
    omega
  refine finish hp he (by omega) ho8 hw8 hp8 hne H.words3.rs (pl := fun _ ↦ layerProve a.word (packLog a.steps)) ?_ H10
  show drive (layerProve a.word (packLog a.steps) (reg m0 .r8).toNat a.claim) a.sponge a.proof = _
  rw [h8d, ← hdr]
  refine congrArg some (Prod.ext ?_ rfl)
  show claimOf _ _ _ _ _ = _
  unfold claimOf
  rw [lt_get, ProverAsm.Model.KeccakGkr.Layer.muAt_eq]
  rfl

end

/-- **The claim on the last row** (8263 to the return), or a refused allocation. -/
theorem last_stretch [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} : LastStretch rt S0 Sw tb cell off := fun R H h8 hpc ↦ last_run R R.entry.out H h8 hpc

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.last_stretch
