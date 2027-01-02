module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Value
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Polys
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Point
import ProverAsm.Heavy

/-!
# `prove_layer` from the claim's value at the point to the skip phase (x86-64)

`to_groups`: from the claim's value (`ValueCut`, the call of `calloc` before `1417`) to the weights that the skip phase reads (`GroupsCut`, `2425`), or a refused allocation of a call that the code names.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym ProverStateAt)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Bus.X64.LayoutTables (ESquareSpec eSquareLabel EMulSpec eMulLabel)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Model.KeccakGkr.Stage (layerSent layerAt packLog)
open LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.Runtime (wroteAt AllocAbort)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open Layer.MuAt (muAtLabel muFrame)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverAsm.Model.KeccakGkr.Stage (layerView packLog)

set_option Elab.async false

public section

variable [Host] {k S Sl Sc Si T : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState}

/-- **From the claim's value to the skip phase.** -/
theorem to_groups (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hev : PolyEvalAt rt Si) (hSi : Fits (a.call rt S m0) (Si + PolyEval.frameBytes + powersFrame))
    (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor (T - 3) Sc)) (hpc : st.pc = Kraken.label! "calloc") (hret : retOf st.data = Host.addrOf (k + 1417))
    (V : ValueCut rt S a d m0 lines P x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2425) ∧ ∃ Q e p g lines' σ', GroupsCut rt S a d m0 lines' P Q e p g x sp pf pv σ' st'.data) st := by
  have hlen : 4 < a.claim.point.length := by have h1 : a.claim.point.length = T + 1 := N.point; have := N.low; omega
  refine bindR (basis_run hp L he hpc hret V) fun s1 ⟨p1, Q, σ1, C1⟩ _ ↦ ?_
  refine bindR (field_run hp he hev hSi p1 C1) fun s2 ⟨p2, e, σ2, C2⟩ _ ↦ ?_
  refine bindR ((binary_run hp L he hlen p2 C2).mono fun _ h ↦ .inl h) fun s3 ⟨p3, r3, C3⟩ _ ↦ ?_
  refine bindR (polys_run hp L he N p3 r3 C3) fun s4 ⟨p4, p, σ4, C4⟩ _ ↦ ?_
  exact (groups_run hp L he N heq hSc hSe p4 C4).mono fun _ h ↦ h.imp_left fun ⟨h1, g, l', σ5, h2⟩ ↦ ⟨h1, Q, e, p, g, l', σ5, h2⟩

/-- **From the product polynomial in the transcript (`1239`) to the skip phase (`2425`).** Conditions not shown together: no example state yet. -/
theorem product_to_groups {Sq Sm Sw : Nat} (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hdup : DuplexSpec) (hsq : ESquareSpec Sq) (hSq : Fits (a.call rt S m0) Sq) (hmul : EMulSpec Sm)
    (hSm : Fits (a.call rt S m0) Sm) (hmu : MuAtAt rt Sw) (hSw : Fits (a.call rt S m0) (Sw + muFrame + powersFrame)) (hg0 : a.sponge.ground = none) (hlen : a.claim.point.length = packLog a.steps + 1)
    (hb : 5 ≤ packLog a.steps ∧ ProverAsm.Model.KeccakGkr.Layer.BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)))
    (hev : PolyEvalAt rt Si) (hSi : Fits (a.call rt S m0) (Si + PolyEval.frameBytes + powersFrame)) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor (T - 3) Sc))
    (hpc : st.pc = Host.addrOf (k + 1239)) (H : ProductCut rt S a d m0 lines P sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2425) ∧ ∃ x sp' Q e p g lines' σ', GroupsCut rt S a d m0 lines' P Q e p g x sp' pf pv σ' st'.data) st := by
  refine bindR (point_run hp he hdup hsq hSq hmul hSm hmu hSw hg0 hpc H) fun s1 ⟨p1, x, sp1, σ1, C1⟩ _ ↦ ?_
  have V : Eventually (step1 Host.exe) (fun s2 ↦ s2.pc = Kraken.label! "calloc" ∧ retOf s2.data = Host.addrOf (k + 1417) ∧ ValueCut rt S a d m0 lines P x sp1 pf pv σ1 s2.data) s1 :=
    value_run hp he hlen hb p1 C1 fun _ h1 h2 h3 ↦ .done _ ⟨h1, h2, h3⟩
  refine bindR (V.mono fun _ h ↦ .inl h) fun s2 ⟨p2, r2, C2⟩ _ ↦ ?_
  exact (to_groups hp L he N hev hSi heq hSc hSe p2 r2 C2).mono fun _ h ↦ h.imp_left fun ⟨h1, h2⟩ ↦ ⟨h1, x, sp1, h2⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.to_groups
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.product_to_groups
