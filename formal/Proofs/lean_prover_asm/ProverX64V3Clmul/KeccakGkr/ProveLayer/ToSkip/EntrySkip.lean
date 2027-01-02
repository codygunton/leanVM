module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.RoundFold
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Entry
import ProverAsm.Heavy

/-!
# `prove_layer` from its entry to the end of the skip rounds (x86-64)

`entry_skipCut`: from the entry to `SkipCut` (`3418`), or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Model.KeccakGkr.Stage (packLog)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open Layer.Bind (bindStack)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry)

public section

/-- The stack of a small table of `eq` fits where that of a larger one does. -/
theorem eq_fits {c : LCall} {n Sc : Nat} (h : Fits c (frameSize + stackFor n Sc)) : ∀ j ≤ 3, Fits c (frameSize + stackFor j Sc) := fun j hj ↦ by
  have : stackFor j Sc ≤ stackFor n Sc := by
    unfold stackFor
    have : j / 10 + 1 ≤ n / 10 + 1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _
  unfold Fits at h ⊢
  omega

variable [Host] {rt : Runtime} {S off d k kf kJ kL ku kn kp kJ' kL' S0 Sc Si Sa Sj Sj' Sq Sm St St' Sb : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- **From the entry to the end of the skip rounds**: `SkipCut` at `3418`, or an allocation was refused. -/
theorem entry_skipCut (hp : Placed Rows.layerCode k) (h : LayerEntry rt S tb cell off a d m0) (he : LEntry (a.call rt S m0)) (L : ProductLib (a.call rt S m0) (packLog a.steps) kf kJ kL S0 Sc Si Sa Sj Sj')
    (L' : SkipLib (a.call rt S m0) (packLog a.steps) ku kn kp S0 Sc Sq Sm) (M : PhaseLib (a.call rt S m0) kJ' kL' St St') (hbind : BindAt rt Sb) (hSb : Fits (a.call rt S m0) (bindStack Sb)) (hT : 640 * a.X.T < 2 ^ 63) {s0 : MachineState}
    (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 3418) ∧ ∃ lines P x sp pf pv σ', SkipCut rt S a d m0 lines P x sp pf pv σ' st.data ∧ P.point.toNat % 8 = 0) s0 := by
  obtain ⟨V, W⟩ := h.witM
  have N := h.nums
  refine bindR (entry_groups hp h he L L' hT h0 hpc) fun s1 ⟨p1, _, _, _, _, _, _, _, _, _, _, _, H1⟩ _ ↦ ?_
  refine bindR (groups_to_sums hp he N L.file W L.lib L' M (by show a.X.T < 2 ^ 56; omega) p1 H1) fun s2 ⟨p2, _, _, _, H2⟩ _ ↦ ?_
  refine bindR (sums_to_head hp L.lib he N h.masks N.point p2 H2) fun s3 ⟨p3, _, _, H3, hal⟩ _ ↦ ?_
  exact (skip_rounds hp L.lib he N L.eq L.eqS (eq_fits L'.eqFits) hbind hSb (h.short he) p3 H3).mono fun _ h ↦ h.imp_left fun ⟨p4, _, _, _, _, _, _, _, H4, e⟩ ↦ ⟨p4, _, _, _, _, _, _, _, H4, e ▸ hal⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.entry_skipCut
