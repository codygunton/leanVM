module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackCopy
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent

/-!
# `prove_layer`: from its start to the product polynomial sent (x86-64)

- `part_stop`: a claim of `pack_products_buckets` that stops at a refused `calloc` is an end of `prove_layer` (`LayerRefused`);
- `layer_product`: from directive `19` to `1239`: the layer's product polynomial is in the frame and in the transcript, or an allocation was refused;
- `productCut`: that state is `ProductCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.Cut (allocsOf RefusedExit)
open ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage (layerView layerSent packLog stageWitness packLog_spec)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.KeccakGkr.Prove (drive f192At_of_eAt)
open Row (LayerArgs LayerEntry LayerRefused layerJobAllocs lf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

set_option Elab.async false

@[expose] public section

/-- **The sums of products per pack**, of the specification's model. -/
def packG (c : LCall) (d : Nat) (q j : Nat) : E := ((Layer.packProducts (layerView c.w) d c.cl).getD q #[]).getD j 0

/-- **What the code from `19` to `1239` uses of the program and the C library**: the placed callees, their contracts, and the stacks that fit below the frame. -/
structure ProductLib [Host] (c : LCall) (P kf kJ kL S Sc Si Sa Sj Sj' : Nat) : Prop where
  fill : Placed Field.MultilinearFillEqDoubling.code kf
  lib : Lib c S
  eq : EqTableAbort c.rt Sc c.X
  eqS : 160 ≤ Sc
  eqFits : Fits c (frameSize + stackFor (P - 4) Sc)
  tls : TlsGetAddrSpec c.rt Si c.X.tb
  tlsFits : Fits c Si
  plt : PltJmp "__tls_get_addr"
  job : JobLib c kJ kL Sj Sj'
  file : JobFile c
  fillFits : Fits c 152
  add : AddScalarAt c.rt Sa
  addFits : Fits c (addScalarStack Sa)
  /-- The other three jobs of `prove_layer` are in the program. -/
  jobs : ∃ k2 k3 k4, Placed SkipClmulSkipBlockClosure1.code k2 ∧ Placed ProverSumsClosure1.code k3 ∧ Placed ProverSumsClosure12.code k4

end

public section

theorem part_calls : (42, some "calloc@GOTPCREL") ∈ callsIn ProverPartClosure1.code 0 ProverPartClosure1.code.length ∧ (48, some "calloc@GOTPCREL") ∈ callsIn ProverPartClosure1.code 0 ProverPartClosure1.code.length ∧
    (59, some "calloc@GOTPCREL") ∈ callsIn ProverPartClosure1.code 0 ProverPartClosure1.code.length := by decide +kernel

/-- **A stop of the job is an end of `prove_layer`.** -/
theorem part_stop [Host] {k kJ k2 k3 k4 : Nat} (h1 : Placed ProverPartClosure1.code kJ) (h2 : Placed SkipClmulSkipBlockClosure1.code k2) (h3 : Placed ProverSumsClosure1.code k3) (h4 : Placed ProverSumsClosure12.code k4) {s0 s : MachineState}
    (h : ClaimNull (partCalls kJ) s) : LayerRefused k s0 s := by
  refine .inr ⟨_, ⟨[kJ, k2, k3, k4], .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), rfl⟩, ?_⟩
  obtain ⟨x, hx, r, r1, r2, r3, r4⟩ := h
  have key : ∀ i, (i, some "calloc@GOTPCREL") ∈ callsIn ProverPartClosure1.code 0 ProverPartClosure1.code.length → x = .c "calloc" (Host.addrOf (kJ + (i + 1))) VecExit →
      ClaimNull ((List.zip Row.layerJobCodes [kJ, k2, k3, k4]).flatMap fun (F, k) ↦ allocsOf F k 0 F.length) s := fun i hi e ↦ by
    subst e
    exact ⟨⟨"calloc", Host.addrOf (kJ + (i + 1)), (· = 0), RefusedExit, fun _ _ ↦ True⟩, List.mem_flatMap.mpr ⟨(ProverPartClosure1.code, kJ), List.mem_cons_self .., mem_libs hi rfl⟩, r, r1, r2, r3, .inl r4⟩
  simp only [partCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e | e | e
  · exact key 42 part_calls.1 e
  · exact key 48 part_calls.2.1 e
  · exact key 59 part_calls.2.2 e

section
variable [Host] {k kf kJ kL S Sc Si Sa Sj Sj' : Nat} {c : LCall} {P d : Nat} {V : WitLayer.WitV} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {sp2 : Sponge} {pf2 : List UInt8}

/-- **From the start to the product polynomial sent.** -/
theorem layer_product (hp : Placed Row.layerCode k) (L : ProductLib c P kf kJ kL S Sc Si Sa Sj Sj') (he : LEntry c) (N : Nums c P d) (W : WitM c P V) (hT : 640 * c.X.T < 2 ^ 63) (hg : c.sp.ground = none) (hl : c.pf.length + 1128 < 2 ^ 61)
    (hd : drive (Script.sendList ((List.range 47).map fun j ↦ cfF (packW c) (packG c d) j 32)) c.sp c.pf = some ((), sp2, pf2)) (H : AtL k c c.lines [] c.sp c.pf c.h.proof c.σ 19 st) (ha : ∀ r ∈ argRegs, reg st.data r = reg c.m0 r) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ rounds pp Wp pv' lines' σ', At1239 k c P d rounds pp Wp (packG c d) sp2 pf2 pv' lines' σ' st') st := by
  obtain ⟨k2, k3, k4, p2, p3, p4⟩ := L.jobs
  have htk : BitVec.ofNat 64 (c.tk P) ≠ 0 := fun h ↦ by
    have h := congrArg BitVec.toNat h
    have h0 := held_pos N.written (Nat.pow_pos (show 0 < 2 by decide) (n := P - 5))
    have h1 := held_le N.written
    have h2 := nb_lt N.high
    rw [BitVec.toNat_ofNat, show c.tk P = 2 * heldOf c.w.written (2 ^ (P - 5)) from rfl, Nat.mod_eq_of_lt (by omega)] at h
    simp at h
    omega
  refine bindR (head_run hp L.lib L.eq L.eqS L.eqFits he N H ha) fun s1 ⟨rounds, eqb, l1, σ1, Q1⟩ _ ↦ bindR (weights_run hp L.lib he N Q1) fun s2 ⟨wt, σ2, Q2⟩ _ ↦ bindR (groups_run hp L.lib he N Q2) fun s3 ⟨ob, sb, σ3, Q3⟩ _ ↦
    bindR (slots_run hp L.lib L.tls L.plt L.tlsFits he N hT Q3) fun s4 ⟨q, σ4, Q4⟩ _ ↦ bindR ((part_run hp he N L.file L.job W Q4).mono fun s h ↦ h.elim (fun h ↦ .inr (part_stop L.job.code p2 p3 p4 h)) .inl) fun s5 ⟨σ5, l5, cs, Q5⟩ _ ↦
    bindR (sums_total hp L.lib he (by omega) Q5) fun s6 ⟨tot, σ6, Q6⟩ _ ↦ bindR (packs_reduced hp L.lib he htk Q6) fun s7 ⟨pp, σ7, Q7⟩ _ ↦ ?_
  have Q8 : At959 k c P d rounds pp (packG c d) l5 σ7 s7 := ⟨Q7.at_, Q7.words, Q7.r15, Q7.rounds, fun q' hq' j hj ↦ by
    have := Q7.perPack q' hq' j hj
    rwa [show redE _ q' j = packG c d q' j from pack_sums N W _ Q5.tiles hq' hj] at this⟩
  exact (product_run hp L.fill L.lib L.fillFits L.add L.addFits he N hg hl hd Q8).mono fun s h ↦ h.imp_left fun ⟨Wp, pv', σ', h⟩ ↦ ⟨rounds, pp, Wp, pv', l5, σ', h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.layer_product
