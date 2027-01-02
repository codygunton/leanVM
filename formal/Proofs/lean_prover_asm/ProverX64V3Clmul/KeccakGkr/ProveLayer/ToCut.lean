module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackCopy
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent

/-!
# `prove_layer`: from its start to the product polynomial sent (x86-64)

- `part_stop`: a claim of `pack_products_buckets` that stops at a refused `calloc` is an end of `prove_layer` (`Refused`);
- `layer_product`: from directive `19` to `1239`: the layer's product polynomial is in the frame and in the transcript, or an allocation was refused;
- `productCut`: that state is `ProductCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.Cut (stageOf RefusedExit)
open ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Stage (layerView layerSent packLog stageWitness packLog_spec)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry layerJobAllocs lf)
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

/-- A call of one of the jobs. -/
theorem jobs_mem [Host] {ks : List Nat} (h : List.Forall₂ (fun F k ↦ Placed F k) Rows.layerJobCodes ks) {x : LibSite} {F : List Directive} {k : Nat} (hp : (F, k) ∈ List.zip Rows.layerJobCodes ks) (hx : x ∈ (stageOf F k 0 F.length).libs) :
    ∃ calls, layerJobAllocs calls ∧ x ∈ calls := ⟨_, ⟨ks, h, rfl⟩, List.mem_flatMap.mpr ⟨_, hp, hx⟩⟩

/-- **A stop of the job is an end of `prove_layer`.** -/
theorem part_stop [Host] {k kJ k2 k3 k4 : Nat} (h1 : Placed ProverPartClosure1.code kJ) (h2 : Placed SkipClmulSkipBlockClosure1.code k2) (h3 : Placed ProverSumsClosure1.code k3) (h4 : Placed ProverSumsClosure12.code k4) {s0 s : MachineState}
    (h : ClaimNull (partCalls kJ) s) : Refused k s0 s := by
  obtain ⟨x, hx, r, r1, r2, r3, r4⟩ := h
  have key : ∀ i, (i, some "calloc@GOTPCREL") ∈ callsIn ProverPartClosure1.code 0 ProverPartClosure1.code.length → x = .c "calloc" (Host.addrOf (kJ + (i + 1))) VecExit → Refused k s0 s := fun i hi e ↦ by
    subst e
    have hm := mem_libs (k := kJ) hi (f := "calloc") (fails := (· = 0)) rfl
    obtain ⟨calls, hc, hm⟩ := jobs_mem (ks := [kJ, k2, k3, k4]) (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) (List.mem_cons_self ..) hm
    exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, ⟨.inl r4.1, r4.2⟩⟩
  simp only [partCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e | e | e
  · exact key 42 part_calls.1 e
  · exact key 48 part_calls.2.1 e
  · exact key 59 part_calls.2.2 e

section
variable [Host] {k kf kJ kL S Sc Si Sa Sj Sj' : Nat} {c : LCall} {P d : Nat} {V : WitLayer.WitV} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {sp2 : Sponge} {pf2 : List UInt8}

/-- **From the start to the product polynomial sent.** -/
theorem layer_product (hp : Placed Rows.layerCode k) (L : ProductLib c P kf kJ kL S Sc Si Sa Sj Sj') (he : LEntry c) (N : Nums c P d) (W : WitM c P V) (hT : 640 * c.X.T < 2 ^ 63) (hg : c.sp.ground = none) (hl : c.pf.length + 1128 < 2 ^ 61)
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
    have e : redE (accF (slotV (partE c rounds wt ob sb q) (partM c P d V) cs) c.X.T) q' j = packG c d q' j := pack_sums N W _ Q5.tiles hq' hj
    rwa [e] at this⟩
  exact (product_run hp L.fill L.lib L.fillFits L.add L.addFits he N hg hl hd Q8).mono fun s h ↦ h.imp_left fun ⟨Wp, pv', σ', h⟩ ↦ ⟨rounds, pp, Wp, pv', l5, σ', h⟩

end

/-! ## The cut -/

/-- An element, as the cuts state it. -/
theorem elem_of_eAt {d : DataMem} {p : BitVec 64} {x : E} (h : EAt d p x) : ElemAt d p x := ⟨Round.word_kw h.1, Round.word_kw h.2.1, Round.word_kw h.2.2⟩

/-- Sending always comes to an end. -/
theorem drive_list : ∀ (xs : List E) (sp : Sponge) (pf : List UInt8), ∃ sp' pf', drive (Script.sendList xs) sp pf = some ((), sp', pf')
  | [], sp, pf => ⟨sp, pf, rfl⟩
  | _ :: xs, _, _ => drive_list xs _ _

/-- **The product polynomial's coefficients** as the code adds them up. -/
theorem coeffs_eq {c : LCall} {d : Nat} (h5 : 5 ≤ c.cl.point.length) : (List.range 47).map (fun j ↦ cfF (packW c) (packG c d) j 32) = Layer.productCoeffs c.cl (Layer.packProducts (layerView c.w) d c.cl) := by
  have hl : (c.cl.point.take 5).length = 5 := by rw [List.length_take]; omega
  unfold Layer.productCoeffs
  dsimp only
  refine List.map_congr_left fun j _ ↦ ?_
  unfold cfF sumF
  rw [Layer.sumRange_eq, Layer.sumRange_eq]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Nat.zero_add]
  refine congrArg (· * packG c d q j) (ProverAsm.Mle.eqTable_getD _ ?_).symm
  rw [hl]
  exact Finset.mem_range.mp hq

section
variable [Host] {rt : Runtime} {S off d : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- The code's coefficients are those that the specification sends. -/
theorem sent_eq (h : LayerEntry rt S tb cell off a d m0) : (List.range 47).map (fun j ↦ cfF (packW (a.call rt S m0)) (packG (a.call rt S m0) d) j 32) = gCoeffs (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)) a.claim.point a.claim.weights := by
  obtain ⟨inputs, hs, hw⟩ := h.column
  obtain ⟨hP, hn⟩ := packLog_spec a.steps
  have hsh : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.steps) = ⟨packLog a.steps + 4, 12⟩ := by
    show (⟨(ProverAsm.Model.Orch.shape a.steps).nLog, 12⟩ : Witness.Shape) = _
    rw [hn]
  have hle : inputs.size ≤ 2 ^ (packLog a.steps + 4) := by rw [hs, ← hn]; exact ProverAsm.Model.KeccakGkr.Stage.steps_le a.steps
  have hb := Witness.blocksHold_fromCommitted hP hle (Witness.colOf_of_writtenBy hP hw) a.fresh (step := d) h.step.2
  rw [Witness.ofLane_colBuf, hs] at hb
  refine (coeffs_eq (c := a.call rt S m0) (d := d) (by rw [show (a.call rt S m0).cl = a.claim from rfl, h.point]; omega)).trans ?_
  show Layer.productCoeffs a.claim (Layer.packProducts (layerView (stageWitness a.steps a.col a.fresh)) d a.claim) = _
  unfold stageWitness
  rw [hsh]
  exact Layer.productCoeffs_eq hP hb a.claim h.point

/-- The witness in memory as the jobs read it. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.witM (h : LayerEntry rt S tb cell off a d m0) : ∃ V, WitM (a.call rt S m0) (packLog a.steps) V := by
  obtain ⟨-, V, h1, h2, h3⟩ := h.blocks
  exact ⟨V, h1, h2, fun r hr g hg ↦ h3 r hr g (by
    have := view_nBlocks h.nums
    rw [show a.witness.shape.nBlocks = (layerView (a.call rt S m0).w).shape.nBlocks from rfl, this]
    exact hg)⟩

end

section
variable [Host] {rt : Runtime} {S off d k : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData} {rounds pp Wp : BitVec 64} {sp2 : Sponge} {pf2 : List UInt8} {pv : VecHdr} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState}

/-- **The state at `1239` is the cut.** -/
theorem productCut (h : LayerEntry rt S tb cell off a d m0) (Q : At1239 k (a.call rt S m0) (packLog a.steps) d rounds pp Wp (packG (a.call rt S m0) d) sp2 pf2 pv lines σc st)
    (hd : drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp2, pf2)) : ProductCut rt S a d m0 lines ⟨rounds, Wp, pp⟩ sp2 pf2 pv σc st.data := by
  have N := h.nums
  have hP := N.low
  have hP' := N.high
  have fw : ∀ {o : Nat} {x : BitVec 64} {v : Nat}, (o + 16, x) ∈ W1239 (a.call rt S m0) (packLog a.steps) rounds pp → x.toNat = v → FW m0 st.data o v := fun {o x v} hm e ↦ by
    have := Q.words _ hm
    rw [← e]
    show WordAt _ (lf (a.call rt S m0).m0 o) 8 _
    rw [lf_eq]
    exact this
  have n64' : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hl := h.point
  refine ⟨⟨Q.at_.rsp.trans (lf_eq (a.call rt S m0) 0).symm, Q.at_.rbp, Q.at_.df, Q.at_.saved, Q.at_.run.perm ?_⟩, Q.r14, Q.r15,
    ⟨fw (x := (a.call rt S m0).out) (by simp [W1239]) rfl, fw (x := (a.call rt S m0).ps) (by simp [W1239]) rfl, fw (x := pp) (by simp [W1239]) rfl, fw (x := (a.call rt S m0).wb.1) (by simp [W1239]) rfl, fw (x := 1600#64) (by simp [W1239]) rfl, fw (x := 2#64) (by simp [W1239]) rfl, fw (x := rounds) (by simp [W1239]) rfl⟩,
    ⟨fw (x := (a.call rt S m0).X.it) (by simp [W1239]) rfl, fw (x := BitVec.ofNat 64 (packLog a.steps + 1)) (by simp [W1239]) (by rw [n64' (by omega), hl]), fw (x := (a.call rt S m0).pb.1) (by simp [W1239]) rfl⟩,
    ⟨⟨fw (x := (a.call rt S m0).wit) (by simp [W1239]) rfl, fw (x := (a.call rt S m0).wit) (by simp [W1239]) rfl⟩, fw (x := 12#64) (by simp [W1239]) rfl, ?_, fw (x := (a.call rt S m0).scr) (by simp [W1239]) rfl, fw (x := 2#64) (by simp [W1239]) rfl,
      fw (x := BitVec.ofNat 64 (packLog a.steps - 4)) (by simp [W1239]) (by rw [n64' (by omega), hl]; omega), fw (x := (a.call rt S m0).pb.1 + 120#64) (by simp [W1239]) rfl, ?_⟩,
    fw (x := 9223372036854775680#64) (by simp [W1239]) rfl, fun q hq i hi ↦ ?_, fun j hj ↦ ?_, hd⟩
  · exact (List.perm_append_comm (l₁ := [((Wp, 768) : Region), (pp, 36096)]) (l₂ := [(rounds, 16)]))
  · have h8 : FW m0 st.data 1392 (packLog a.steps + 4) := fw (x := BitVec.ofNat 64 (packLog a.steps + 4)) (by simp [W1239]) (n64' (by omega))
    exact wordAt_of_digits (by show packLog a.steps + 4 < 256 ^ 1; omega) fun i hi ↦ h8.byte (by omega)
  · have e : roundsOf a d = [12 - d, 24 - d] := view_rounds N
    obtain ⟨r0, r1⟩ := Q.rounds
    have hd := N.step.2
    rw [e]
    refine ⟨rfl, fun j hj ↦ ?_⟩
    interval_cases j
    · show WordAt _ (rounds + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (12 - d)).toNat
      rw [n64' (by omega), BitVec.add_zero]; exact r0
    · show WordAt _ (rounds + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 (24 - d)).toNat
      rw [n64' (by omega)]; exact r1
  · exact elem_of_eAt (Q.perPack q hq i hi)
  · have := Q.product j hj
    have e : cfF (packW (a.call rt S m0)) (packG (a.call rt S m0) d) j 32 = (Layer.productCoeffs a.claim (Layer.packProducts (layerView a.witness) d a.claim)).getD j 0 := by
      have h1 : ((List.range 47).map fun j ↦ cfF (packW (a.call rt S m0)) (packG (a.call rt S m0) d) j 32).getD j 0 = cfF (packW (a.call rt S m0)) (packG (a.call rt S m0) d) j 32 := by simp [List.getD_eq_getElem?_getD, hj]
      rw [← h1, coeffs_eq (c := a.call rt S m0) (d := d) (by rw [show (a.call rt S m0).cl = a.claim from rfl, hl]; omega)]
      rfl
    dsimp only at this ⊢
    rw [e] at this
    show ElemAt _ (lf (a.call rt S m0).m0 3800 + _) _
    rw [lf_eq]
    exact elem_of_eAt this

variable {kf kJ kL S0 Sc Si Sa Sj Sj' : Nat}

/-- **From the entry to the product polynomial sent**: `ProductCut` at `1239`, or an allocation was refused. -/
theorem entry_productCut (hp : Placed Rows.layerCode k) (h : LayerEntry rt S tb cell off a d m0) (he : LEntry (a.call rt S m0)) (L : ProductLib (a.call rt S m0) (packLog a.steps) kf kJ kL S0 Sc Si Sa Sj Sj') (hT : 640 * a.X.T < 2 ^ 63) {s0 : MachineState}
    (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 1239) ∧ ∃ lines P sp pf pv σ', ProductCut rt S a d m0 lines P sp pf pv σ' st.data) s0 := by
  obtain ⟨V, W⟩ := h.witM
  obtain ⟨sp2, pf2, hd⟩ := drive_list ((List.range 47).map fun j ↦ cfF (packW (a.call rt S m0)) (packG (a.call rt S m0) d) j 32) a.sponge a.proof
  have hd' : drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp2, pf2) := by
    rw [sent_eq h] at hd
    exact hd
  refine bindR ((prologue (c := a.call rt S m0) hp he h0 hpc).mono fun _ h ↦ .inl h) fun s1 ⟨g1, g2, g3, g4, g5, g6, g7⟩ _ ↦ ?_
  refine (layer_product hp L he h.nums W hT h.ground (by have := h.proof; show a.proof.length + 1128 < 2 ^ 61; omega) hd ⟨⟨g3, g6, g4, g5, g2⟩, g1⟩ g7).mono fun s2 h2 ↦ h2.imp_left fun ⟨rounds, pp, Wp, pv', lines', σ', Q⟩ ↦ ⟨Q.at_.pc, _, _, _, _, _, _, productCut h Q hd'⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.layer_product
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.entry_productCut
