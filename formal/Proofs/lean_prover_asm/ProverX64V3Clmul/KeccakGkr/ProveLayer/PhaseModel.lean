module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PhaseRun
public import ProverAsm.Model.KeccakGkr.Layer.SkipInit
import ProverAsm.Heavy

/-!
# The skip phase's sums are the model's (x86-64)

`sums_model`: the ternary points' sums that the code leaves (`SumsAt`) are `Layer.skipSums`, the sums that the bit-level
rounds start from (`skipInv_start`: they stand for the statement's first pack state). `skip_phase_placed`: the phase
with Closure1 and its callees placed in the program and the model's words the claim's.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock witFrame)
open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- **The model's words are the claim's**: the weights and the group weights in the power basis of the point `s`, the
layer's blocks, the binary points' sums `binary`. -/
structure SkipClaim (M : SkipModel) (s : F192) (bin : ℕ → F192) (claim : KeccakClaim) (tb : ℕ → ℕ → Limbs)
    (binary : Array E) : Prop where
  basis : PowerBasis.new (toF s.toE) = some tb
  len : 1600 ≤ claim.weights.length
  ws : M.ws = weightPolys tb claim
  gs : M.gs = groupPolys tb claim
  blocks : ∀ r g, M.W.layer r g = blockNat (M.blocks r g)
  binary : ∀ q < 16, binary.getD q 0 = (bin q).toE

/-- The `81` sums at `Z` are `xs`. -/
def SumsE (d : DataMem) (Z : BitVec 64) (xs : Array E) : Prop :=
  ∀ p < 81, ∃ e : F192, F192At d (Z + BitVec.ofNat 64 (24 * p)) e ∧ e.toE = xs.getD p 0

end

public section

/-- `skipSums` at its points. -/
theorem skipSums_getD (W : Layer.LayerWitness) (step : ℕ) (claim : KeccakClaim) (x : E) (binary : Array E) :
    (∀ i < 65, (Layer.skipSums W step claim x binary).getD (mixP i) 0 = (Layer.mixedSums W step claim x).getD i 0) ∧
      ∀ q < 16, (Layer.skipSums W step claim x binary).getD (binP q) 0 = binary.getD q 0 := by
  have hnd1 : ((List.range Layer.mixedCount).map fun i ↦ Layer.mixedPoints.getD i 0).Nodup := by decide +kernel
  have hnd2 : ((List.range Layer.groupPacks).map Layer.ternary).Nodup := by decide +kernel
  have hA : ((List.range Layer.mixedCount).foldl (fun (acc : Array E) i ↦ acc.setIfInBounds
      (Layer.mixedPoints.getD i 0) ((Layer.mixedSums W step claim x).getD i 0)) (Array.replicate Layer.ternaryPoints 0)).size = 81 := by
    rw [Layer.size_foldl_set, Array.size_replicate]; rfl
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Layer.skipSums]
    show Array.getD _ (Layer.mixedPoints.getD i 0) 0 = _
    exact (Layer.getD_foldl_set_miss _ _ _ _ (Layer.mixedPoints.getD i 0) fun q hq he ↦ mix_bin i hi q (List.mem_range.mp hq) he.symm).trans
      (Layer.getD_foldl_set_hit _ _ (List.range Layer.mixedCount) _ i hnd1 (List.mem_range.mpr hi)
        (by rw [Array.size_replicate]; exact mixP_lt i hi))
  · rw [Layer.skipSums]
    show Array.getD _ (Layer.ternary q) 0 = _
    rw [Layer.getD_foldl_set_hit _ _ (List.range Layer.groupPacks) _ q hnd2 (List.mem_range.mpr hq)
      (by rw [hA]; exact binP_lt q hq)]

/-- **The sums are `Layer.skipSums`.** -/
theorem sums_model {M : SkipModel} {s : F192} {bin : ℕ → F192} {claim : KeccakClaim} {tb : ℕ → ℕ → Limbs} {binary : Array E}
    (C : SkipClaim M s bin claim tb binary) {d : DataMem} {Z : BitVec 64}
    (h : SumsAt d Z s (mixedTotals M.W M.step M.blocks M.ws M.gs) bin) :
    SumsE d Z (Layer.skipSums M.W M.step claim s.toE binary) := by
  obtain ⟨h1, h2⟩ := skipSums_getD M.W M.step claim s.toE binary
  intro p hp
  rcases point_cases p hp with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨e, he, hv⟩ := h.1 i hi
    refine ⟨e, he, hv.trans ?_⟩
    have := mixedSums_eq_skip C.basis M.W M.step claim C.len M.blocks C.blocks hi
    rw [← C.ws, ← C.gs] at this
    exact (h1 i hi).symm ▸ this.symm
  · exact ⟨bin q, h.2 q hq, by rw [h2 q hq, C.binary q hq]⟩

section
variable [Host] {k k1 kl kn kp : Nat} {c : DispCtx} {M : SkipModel} {W R q G : BitVec 64} {lg gcap : Nat} {s : F192}
  {bin : ℕ → F192} {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **The skip phase on the inline path, its code placed**: from the caller's state at `2425` to `2952`, with
`Layer.skipSums` at `Z`; or a refused allocation, one of the phase (`layerStage`) or one of its claim (`SkipStop`); or `drain`'s entry. The hypotheses on the host are placements and the C library's
contracts. -/
theorem skip_phase_placed (hp : Placed ProverProveLayer.code k) (hp1 : Placed SkipClmulSkipBlockClosure1.code k1)
    (hpl : Placed WitnessLayer.code kl) (hpn : Placed PolyEvalNew.code kn)
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) {S' Sp Sd : Nat} (h16 : 16 ≤ S')
    (hS : closure1Frame + S' + 8 ≤ c.S) (hSd : Sd + drainFrame + 8 ≤ c.S) (hSp : Sp + 6760 ≤ c.S)
    (hC : Contracts c.rt S' (c.X.tbs 0) c.X.cell c.X.off) (hC' : Contracts c.rt Sp (c.X.tbs 0) c.X.cell c.X.off)
    {V : WitV} (hV : M.blocks = blocksOf V)
    (hhas : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, HasBlock V ((M.W.rounds M.step).getD s 0) g) {claim : KeccakClaim} {tb : ℕ → ℕ → Limbs} {binary : Array E}
    (C : SkipClaim M s bin claim tb binary) {st : MachineState}
    (H : SkipPhase c M (WitAt q V) (WitFp q V) W R q G lg gcap s bin σ lines st.data) (hpc : st.pc = Host.addrOf (k + 2425)) :
    Eventually (step1 Host.exe) (fun st' ↦ (StageStop (layerStage k) st st' ∨ SkipStop k1 st') ∨
      (st'.pc = Host.addrOf (k + 2952) ∧ ∃ Z σ', PhaseOut c M G gcap s bin σ lines st.data Z σ' st'.data ∧
        SumsE st'.data.dmem Z (Layer.skipSums M.W M.step claim s.toE binary)) ∨
      ∃ p σ1 s1, AtStart k c (Plain c σ st.data) M (WitAt q V) (WitFp q V) W R q G σ lines st.data p σ1 s1 ∧
        AtDrain skipK k c M.tasks Sd s1.data st') st := by
  have hrun := fun p ↦ closure1_run_placed (rt := c.rt) (S := closure1Frame + S') (tbs := c.X.tbs) (off := c.X.off)
    (E := skipE c p W R q G) (M := M) (vt := addrOf skipK.vt) hp1 hpl (Nat.le_refl _) hC h16 rfl V hV hhas (fun _ ↦ False) fun _ _ ↦ True
  obtain ⟨-, -, hmc, hmv, hms, -, hmal, hca, -, hpm, hfree, hwake, -⟩ := hC'
  refine (skip_phase hp hpn hpp (Si := closure1Frame + S') hS hSd (by omega) hSp hwake hpm hmal hca hfree hms hmv hmc
    (witFrame q V) hrun H hpc).mono fun st' h ↦ h.imp_right fun h ↦ h.imp_left fun ⟨h1, Z, σ', h2⟩ ↦
      ⟨h1, Z, σ', h2, sums_model C h2.sums⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.skip_phase_placed
