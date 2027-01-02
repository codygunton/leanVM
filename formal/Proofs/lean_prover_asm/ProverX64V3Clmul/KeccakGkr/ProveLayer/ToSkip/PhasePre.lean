module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PhaseModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldCalls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartData
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumModel
import ProverAsm.Heavy
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# What the skip phase asks holds at the groups' weights (x86-64)

`GroupsCut.phase`: at directive `2425` the state of the stretch (`GroupsCut`) has all that the skip phase asks of `prove_layer` (`SkipPhase`): the kit's context, the words of the frame, the job's bytes, the
constants. `GroupsCut.claim`: the phase's model `skipM` is the claim's.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF weightPolys groupPolys basisAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.Prove (Used used_shared eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.KeccakGkr.Skip (SkipModel SkipConstsAt SkipConstFp lcpi lcpiBytes lcpiNs skipJt skipJtTargets)
open ProverX64V3Clmul.Field.Powers (oneLabel spillLabel spillBytes F192At)
open ProverAsm.FieldE (F192)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- The layer's witness as the phase reads it: its blocks are those in memory. -/
def skipW (a : LayerArgs) (V : WitLayer.WitV) : ProverAsm.Model.KeccakGkr.Layer.LayerWitness :=
  { layerView a.witness with layer := fun r g ↦ ProverAsm.Model.KeccakGkr.Clmul.blockNat (WitLayer.blocksOf V r g) }

/-- **The phase's inputs**: the layer's witness with its blocks in memory `V`, the claim's weights and the groups' in the power basis of `s`. -/
def skipM (a : LayerArgs) (d : Nat) (V : WitLayer.WitV) (s : E) : SkipModel where
  T := a.X.T
  W := skipW a V
  step := d
  blocks := WitLayer.blocksOf V
  ws := weightPolys (basisAt s) a.claim
  gs := groupPolys (basisAt s) a.claim
  nGroups := nGroups a

/-- The binary points' sums, as the phase reads them. -/
def skipBin (a : LayerArgs) (d : Nat) (s : E) (q : Nat) : F192 := toF ((ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) s).getD q 0)

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {q : BitVec 64}

theorem plain_shared (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hq : c.X.Shared lines d.dmem q) : Plain c.dc σc d q :=
  ⟨h.disp.mapped q hq, (h.disp.own q hq).1, fun hs ↦ h.stackX q (.inl (he.stk_ret hs)) hq⟩

theorem plain_ro (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hq : RoB c q) : Plain c.dc σc d q :=
  ⟨by rw [(h.ro_get he hq).1]; exact hq.map, (h.ro_get he hq).2.1, fun hs ↦ hq.stk (he.stk_ret hs)⟩

/-- A byte that only the call reads is in no block of the run. -/
theorem ro_block (h : LRun c lines bl sp' pf' pv σc d) (hq : RoB c q) {b : Region} (hb : b ∈ bl) : ¬InRange b.1 b.2 q := fun hx ↦ hq.prov ((h.blocks b hb).2.2 q hx)

omit [Kraken.Labels] in
theorem skip_image : (∀ n ∈ lcpiNs, (lcpi n, lcpiBytes n) ∈ proveImageAll.tables ∧ ((lcpiBytes n).length = 32 → (lcpi n, 32) ∈ proveImageAll.aligns)) ∧
    (∀ t < 2, (skipJt t, (skipJtTargets t).map fun n ↦ ".LSkipClmulSkipBlockClosure1_" ++ toString n) ∈ proveImageAll.jumps) ∧ (spillLabel, 16) ∈ proveImageAll.aligns :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

omit [Kraken.Labels] in
theorem index_image : ∃ hi lo, (lowLbl, hi) ∈ proveImageAll.tables ∧ (higLbl, lo) ∈ proveImageAll.tables ∧ hi.length = 144 ∧ lo.length = 64 ∧
    (∀ i < 18, ∀ j < 8, hi[8 * i + j]? = some (UInt8.ofNat (highW.getD i 0 / 256 ^ j)) ∧ highW.getD i 0 < 256 ^ 8) ∧
    ∀ i < 8, ∀ j < 8, lo[8 * i + j]? = some (UInt8.ofNat (lowW.getD i 0 / 256 ^ j)) ∧ lowW.getD i 0 < 256 ^ 8 :=
  ⟨highW.flatMap fun w ↦ [UInt8.ofNat w, 0, 0, 0, 0, 0, 0, 0], lowW.flatMap fun w ↦ [UInt8.ofNat w, 0, 0, 0, 0, 0, 0, 0], by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A table of the linked file is only read. -/
theorem ro_table (he : LEntry c) (hf : ImgFree c) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (hq : InRange (addrOf t.1) t.2.length q) : RoB c q :=
  .of_img he hf ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))), hq⟩

theorem ro_jump (he : LEntry c) (hf : ImgFree c) {t : Nat} (ht : t < 2) (hq : InRange (addrOf (skipJt t)) 16 q) : RoB c q :=
  .of_img he hf ⟨(addrOf (skipJt t), 16), List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, skip_image.2.1 t ht, by
    have : (skipJtTargets t).length = 4 := by interval_cases t <;> rfl
    simp [this]⟩)))), hq⟩

theorem ro_const (he : LEntry c) (hf : ImgFree c) (hq : SkipConstFp q) : RoB c q := by
  rcases hq with ⟨n, hn, hq⟩ | ⟨t, ht, hq⟩
  · exact ro_table he hf (skip_image.1 n hn).1 hq
  · exact ro_jump he hf ht hq

theorem table_bytes (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) : BytesAt d.dmem (addrOf t.1) t.2 := fun i hi ↦
  (h.ro_get he (ro_table he hf ht (inRange_of_lt _ hi))).1.trans ((he.image.1.table t ht).1 i hi)

theorem table_nw (he : LEntry c) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) : NoWrap (addrOf t.1) t.2.length :=
  he.link.noWrap _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))))

/-- **Closure1's constants along the run.** -/
theorem skip_consts (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) : SkipConstsAt d.dmem := by
  refine ⟨fun n hn ↦ ⟨table_bytes he hf h (skip_image.1 n hn).1, table_nw he (skip_image.1 n hn).1, fun h32 ↦ he.link.align _ ((skip_image.1 n hn).2 h32)⟩, fun t ht j hj ↦ ?_, fun t ht ↦ ?_⟩
  · have hl : j < ((skipJtTargets t).map fun n ↦ ".LSkipClmulSkipBlockClosure1_" ++ toString n).length := by
      rw [List.length_map]; have : (skipJtTargets t).length = 4 := by interval_cases t <;> rfl
      omega
    obtain ⟨v, h1, h2⟩ := he.image.1.jump _ (skip_image.2.1 t ht) j hl
    refine ⟨v, h1.of_agree fun i hi ↦ (h.ro_get he (ro_jump he hf ht ?_)).1, h2.trans ?_⟩
    · show InRange (addrOf (skipJt t)) 16 (addrOf (skipJt t) + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i)
      rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    · rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hl), Option.getD_some]
  · refine he.link.noWrap (addrOf (skipJt t), 16) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, skip_image.2.1 t ht, ?_⟩))))))
    have : (skipJtTargets t).length = 4 := by interval_cases t <;> rfl
    simp [this]

/-- The constants that the phase reads after the dispatch are only read. -/
theorem ro_constB (he : LEntry c) (hf : ImgFree c) (hq : ConstB q) : RoB c q := by
  obtain ⟨hi, lo, i1, i2, i3, i4, -⟩ := index_image
  rcases hq with hq | hq | hq | hq
  · exact ro_table he hf (t := (oneLabel, [1, 0, 0, 0])) (powers_image (by simp)) hq
  · exact ro_table he hf (t := (spillLabel, spillBytes)) (powers_image (by simp)) hq
  · exact ro_table he hf i1 (by rw [i3]; exact hq)
  · exact ro_table he hf i2 (by rw [i4]; exact hq)

/-- The constants of `powers` along the run, in any bytes `X` that hold what is only read. -/
theorem eval_consts (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) {X : BitVec 64 → Prop} (hX : ∀ q, RoB c q → X q) : EvalConsts X d.dmem := by
  have o1 : (oneLabel, [1, 0, 0, 0]) ∈ proveImageAll.tables := powers_image (List.mem_cons_self ..)
  have o2 : (spillLabel, spillBytes) ∈ proveImageAll.tables := powers_image (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨fun q hq ↦ hX q (ro_constB he hf (.inl hq)), fun q hq ↦ hX q (ro_constB he hf (.inr (.inl hq))), table_nw he o1, table_nw he o2, table_bytes he hf h o1, table_bytes he hf h o2, he.link.align (spillLabel, 16) skip_image.2.2⟩

/-- A word of a table of the linked file along the run. -/
theorem table_word (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) {l : Label} {bs : List UInt8} {i v : Nat} (hl : (l, bs) ∈ proveImageAll.tables)
    (hb : ∀ j < 8, bs[8 * i + j]? = some (UInt8.ofNat (v / 256 ^ j)) ∧ v < 256 ^ 8) : WordAt d.dmem (addrOf l + BitVec.ofNat 64 (8 * i)) 8 v :=
  wordAt_of_digits (hb 0 (by decide)).2 fun j hj ↦ by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp (hb j hj).1
    rw [add_add_ofNat, ← h2]
    exact table_bytes he hf h hl _ h1

/-- The constants of `mixed_points` along the run. -/
theorem index_consts (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) {X : BitVec 64 → Prop} (hX : ∀ q, RoB c q → X q) : IndexConsts X d.dmem := by
  obtain ⟨hi, lo, i1, i2, i3, i4, i5, i6⟩ := index_image
  refine ⟨fun q hq ↦ hX q (ro_constB he hf (.inr (.inr (.inl hq)))), fun q hq ↦ hX q (ro_constB he hf (.inr (.inr (.inr hq)))), ?_, ?_, fun i hi ↦ table_word he hf h i1 (i5 i hi), fun i hi ↦ table_word he hf h i2 (i6 i hi)⟩
  · have := table_nw he i1; rw [i3] at this; exact this
  · have := table_nw he i2; rw [i4] at this; exact this

/-- `WORKER_ID` of the thread, as the phase's start asks it. -/
theorem cell_start (h : LRun c lines bl sp' pf' pv σc d) (hq : InRange c.X.cell 8 q) :
    q ≠ c.X.it ∧ ¬PoolMem c.X.p c.X.wp c.X.T d.dmem q ∧ GotApart q 1 ∧ ∀ i < c.X.T, ¬InScratch (scratchCell (c.X.tbs i) c.X.off) (lines i) q := by
  have hP : ProverX64V3Clmul.Runtime.PubBytes c.X.it c.X.cell q := .inr (.inr hq)
  have hcl := fun i hi hs ↦ (h.disp.cellsApart i hi q hs).1 hP
  exact ⟨fun e ↦ h.disp.pub.itCell (e ▸ hq), fun hm ↦ (h.disp.apart q (.inl ⟨hm.1, .inl hm⟩)).2.1 hq, (h.disp.own q (.inr (.inl hP))).2 hcl,
    fun i hi hs ↦ hs.elim (hcl i hi) fun hs ↦ (h.disp.apart q (.inr (.inr ⟨i, hi, hs⟩))).2.1 hq⟩

end

section
variable [Host] {rt : Runtime} {S d P : Nat} {a : LayerArgs} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {Q : Ptrs1} {t e p g : BitVec 64} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {V : WitLayer.WitV}

/-- A byte of the job outside the frame, as the phase's start asks it. -/
theorem SiteByte.start {K : DispSite} {c : LCall} {d : MachineData} {q : BitVec 64} (hq : SiteByte K c lines σc d q) :
    q ≠ c.X.it ∧ ¬PoolMem c.X.p c.X.wp c.X.T d.dmem q ∧ GotApart q 1 ∧ ∀ i < c.X.T, ¬InScratch (scratchCell (c.X.tbs i) c.X.off) (lines i) q :=
  ⟨fun e ↦ hq.used (.inr (.inl (.inr (.inl (by rw [e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))), fun hm ↦ hq.used (.inl (.inl ⟨hm.1, .inl hm⟩)), hq.got,
    fun i hi hs ↦ hs.elim (fun hs ↦ hq.used (.inr (.inr (.inl ⟨i, hi, hs⟩)))) fun hs ↦ hq.used (.inl (.inr (.inr ⟨i, hi, hs⟩)))⟩

omit [Host] in
/-- The phase's model is the claim's. -/
theorem skip_claim (N : a.claim.weights.length = 1600) (hb : (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.new (toF x.s)).isSome) :
    SkipClaim (skipM a d V x.s) (toF x.s) (skipBin a d x.s) a.claim (basisAt x.s) (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) x.s) := by
  refine ⟨ProverAsm.Model.KeccakGkr.Callees.basisAt_spec hb, Nat.le_of_eq N.symm, ?_, ?_, fun r g ↦ ?_, fun q _ ↦ ?_⟩
  · unfold skipM; with_reducible rfl
  · unfold skipM; with_reducible rfl
  · unfold skipM skipW; with_reducible rfl
  · unfold skipBin; exact (ProverAsm.Model.KeccakGkr.Callees.toE_toF _).symm

omit [Host] in
/-- **The phase's sums are those of the layer**: the tasks read only blocks that the witness has. -/
theorem skipSums_view [Kraken.Labels] (N : Nums (a.call rt S m0) P d) (W : WitM (a.call rt S m0) P V) (s : E) (b : Array E) :
    ProverAsm.Model.KeccakGkr.Layer.skipSums (skipW a V) d a.claim s b = ProverAsm.Model.KeccakGkr.Layer.skipSums (layerView a.witness) d a.claim s b := by
  have hr : (layerView a.witness).rounds d = [12 - d, 24 - d] := view_rounds N
  have hw : a.witness.written ≤ 2 ^ (P - 5) := N.written
  have h : ProverAsm.Model.KeccakGkr.Layer.mixedSums (skipW a V) d a.claim s = ProverAsm.Model.KeccakGkr.Layer.mixedSums (layerView a.witness) d a.claim s := by
    unfold ProverAsm.Model.KeccakGkr.Layer.mixedSums
    refine congrArg Array.ofFn (funext fun i ↦ ?_)
    refine (ProverAsm.Model.KeccakGkr.Layer.sumRange_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun t ht ↦ ?_) (ProverAsm.Model.KeccakGkr.Layer.sumRange_eq _ _).symm)
    have ht := Finset.mem_range.mp ht
    have ht' : t < 2 * a.witness.written := by
      have e : ((skipW a V).rounds d).length = 2 := by rw [show (skipW a V).rounds d = (layerView a.witness).rounds d from rfl, hr]; rfl
      rw [e] at ht; exact ht
    have h0 : 0 < a.witness.written := by omega
    have hs : t / a.witness.written < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht')
    have hl : (skipW a V).layer (((layerView a.witness).rounds d).getD (t / a.witness.written) 0) (t % a.witness.written) = (layerView a.witness).layer (((layerView a.witness).rounds d).getD (t / a.witness.written) 0) (t % a.witness.written) := by
      funext j
      show (WitLayer.blocksOf V _ _ j).toNat = (a.witness.layer _ _ j).toNat
      have h24 : ((layerView a.witness).rounds d).getD (t / a.witness.written) 0 ≤ 24 := by
        rw [hr]
        generalize t / a.witness.written = n at hs
        interval_cases n
        · show 12 - d ≤ 24; omega
        · show 24 - d ≤ 24; omega
      rw [(W.has _ h24 _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ h0) hw)).2 j]
      rfl
    exact congrArg (fun B ↦ LeanVM.Prover.sumRange 2 fun half ↦ ProverAsm.Model.KeccakGkr.Layer.skipBlock a.claim.weights.toArray s B half i.val *
      (eqTable (a.claim.point.drop ProverAsm.Model.KeccakGkr.Layer.skipVars)).getD (2 * (t % a.witness.written + (layerView a.witness).shape.nBlocks * (t / a.witness.written)) + half) 0) hl
  unfold ProverAsm.Model.KeccakGkr.Layer.skipSums
  rw [h]

/-- **What the phase's start asks holds at `2425`.** -/
theorem GroupsCut.start (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (hvt : NoWrap (addrOf skipK.vt) (vtableCall + 8)) (W : WitM (a.call rt S m0) P V)
    (hT : a.X.T < 2 ^ 56) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc m) :
    SkipStart (a.call rt S m0).dc (Plain (a.call rt S m0).dc σc m) (skipM a d V x.s) (WitLayer.WitAt (a.call rt S m0).wit V) (WitLayer.WitFp (a.call rt S m0).wit V) p Q.rounds (a.call rt S m0).wit g (P + 4) σc lines m := by
  have R := H.run
  have hK : SiteFit skipK := ⟨rfl, by decide, by decide +kernel, hvt⟩
  have hI := R.headInv hK he J.free
  have hD := R.disp
  have fw : ∀ {o v : Nat}, WordAt m.dmem (lf m0 o) 8 v → WordAt m.dmem ((a.call rt S m0).dc.base + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ (show lf m0 o = _ from lf_eq (a.call rt S m0) o) ▸ h
  have hgb : (g, 24 * nGroups a) ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p := List.mem_cons_self ..
  have hpb : (p, 38400) ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p := by simp [polyBlocks]
  have hrb : (Q.rounds, 16) ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p := by simp [polyBlocks, fieldBlocks, Ptrs1.blocks]
  have nb := fun b h ↦ (R.blockReg he (b := b) h).2.2.1
  have hws : (skipM a d V x.s).ws.size = 1600 := by
    show (weightPolys (basisAt x.s) a.claim).size = 1600
    unfold weightPolys
    rw [Array.size_map, List.size_toArray]; exact N.weights
  have hnr : ((skipM a d V x.s).W.rounds (skipM a d V x.s).step).length = 2 := H.words2.list.1
  have hlen : a.claim.point.length = P + 1 := N.point
  have hP := N.low
  have hP' := N.high
  have hwr : a.witness.written ≤ 2 ^ (P - 5) := N.written
  have hnB : (skipM a d V x.s).W.shape.nBlocks = 2 ^ (P + 4) / 512 := by
    show 2 ^ a.witness.shape.nLog / 512 = _
    rw [show a.witness.shape.nLog = P + 4 from N.nLog]
  have hnB' : 2 ^ (P + 4) / 512 = 2 ^ (P - 5) := by
    rw [show P + 4 = P - 5 + 9 by omega, Nat.pow_add]; exact Nat.mul_div_cancel _ (by decide)
  have h46 : 2 ^ (P - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnG : nGroups a = 4 * 2 ^ (P - 5) := by
    show 2 ^ (a.claim.point.length - 4) = _
    rw [hlen, show P + 1 - 4 = P - 5 + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (P - 5) := Nat.pow_pos (by decide)
  have witB : ∀ q, WitLayer.WitFp (a.call rt S m0).wit V q → RoB (a.call rt S m0) q := fun q hq ↦ .of_rd he N.rd (W.rd q hq)
  have ps := fun q hq ↦ plain_shared (q := q) he R hq
  have pr := fun q hq ↦ plain_ro (q := q) he R hq
  have pb : ∀ {b : Region} {q}, b ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p → InRange b.1 b.2 q → Plain (a.call rt S m0).dc σc m q := fun hb hq ↦ R.blockKeep he hb hq
  have jb : ∀ {b : Region} {q}, b ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p → InRange b.1 b.2 q → _ := fun {b q} hb hq ↦ SiteByte.start (site_block hK he R hb hq)
  have jr : ∀ {q}, RoB (a.call rt S m0) q → _ := fun {q} hq ↦ SiteByte.start (site_ro hK he R hq)
  have hix : ∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → RoB (a.call rt S m0) q := fun q hq ↦ .of_img he J.free ⟨_, idx_img, hq⟩
  have hvr : ∀ i < 8, RoB (a.call rt S m0) (addrOf skipK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ hK.vtRo he J.free (inRange_of_lt _ hi)
  have hcells : ∀ i < a.X.T, ∀ q, InRange (scratchCell (a.X.tbs i) a.X.off) scratchCellBytes q → Used (a.call rt S m0).X lines m.dmem q := fun i hi q hq ↦ .inr (.inr (.inl ⟨i, hi, hq⟩))
  obtain ⟨w1, -, w3⟩ := R.wit_words he N
  refine
    { head := hI
      rsp := by rw [H.rsp]; exact lf_eq (a.call rt S m0) 0
      df := H.df
      xOff := fun q hq ↦ ⟨hq.2.2, hq.1, hq.2.1⟩
      shX := fun q hq ↦ ps q (used_shared (shared_used hq))
      cellX := fun i hi q hq ↦ ps q (used_shared (hcells i hi q hq))
      wordX := fun i hi q hq ↦ ps q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_thread hi hq)
      cellOff := fun i hi q hq ↦ ⟨fun h ↦ (hD.apart q (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq, fun hm ↦ (hD.apart q (.inl ⟨hm.1, .inl hm⟩)).2.2.2.1 i hi hq⟩
      idOff := fun q hq ↦ hD.id_off (by obtain ⟨i, h0, hi, hq⟩ := hq; exact ⟨i, h0, hi, by rw [(hD.tls i hi).2.2.2.2.1]; exact hq⟩)
      vtX := fun i hi ↦ pr _ (hvr i hi)
      itW := fw H.words1.inTask
      pre := ?_
      roundsW := fw H.words0.rounds
      groupsW := ⟨fw H.groupsVec.2.1, ?_⟩
      jobX := ?_
      tls := J.idx.of_agree fun i hi ↦ (R.ro_get he (hix _ (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]; exact inRange_of_lt _ (by omega)))).1
      weights := fun j hj ↦ H.polys j (by rwa [hws] at hj)
      rounds := by rw [hnr]; exact H.words2.list.2
      groups := H.groups
      wit := WitLayer.witFrame _ V _ _ W.at_ fun q hq ↦ (R.ro_get he (witB q hq)).1
      consts := skip_consts he J.free R
      noWrap := ⟨he.link.noWrap _ (List.mem_append_left _ idx_img), by rw [hws]; exact nb _ hpb, by rw [hnr]; exact nb _ hrb, nb _ hgb, J.cellNw⟩
      threads := rfl
      nBlocks := hnB
      tasks := ⟨by show _ * a.witness.written < _; rw [hnr]; omega, by show a.witness.written < _; omega⟩
      enough := Nat.le_of_eq hws.symm
      writtenLe := by rw [hnB, hnB']; exact hwr
      rowsIn := by rw [hnB, hnB', hnr]; show _ ≤ nGroups a; omega }
  · refine ⟨fw H.words2.witness.2, ⟨fun q hq ↦ ?_, N.wit.1⟩, ⟨?_, by omega⟩, w3, ?_, fw H.polysPtr, by rw [hws]; exact H.r13, by rw [H.r14]; exact lf_eq (a.call rt S m0) 49856, ⟨hD.pub.topo, Nat.lt_trans hT (by decide)⟩, ⟨fun q hq ↦ ?_, ?_⟩, hT, fw H.wordsV.limit⟩
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact pr _ (.of_rd he N.rd (N.wit.2 i hi))
    · refine wordAt_of_digits (by omega) fun i hi ↦ w1.byte (by omega)
    · rw [hnr]; exact fw H.words2.nRounds
    · exact ps q (.inr (.inl (.inl (.inl hq))))
    · have hs : (topologyLabel, 24) ∈ proveImageAll.statics := by decide +kernel
      have h := he.link.noWrap (addrOf topologyLabel, 24) (List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, rfl⟩))
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 20 ≤ 24) _) h
  · have h := fw H.groupsVec.2.2
    show WordAt _ _ 8 (BitVec.ofNat 64 (nGroups a)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h
  · rintro q (hq | hq | hq | hq | hq | hq | hq)
    · exact ⟨pr q (hix q hq), jr (hix q hq)⟩
    · exact ⟨ps q (.inr (.inl (.inr (.inr hq)))), cell_start R hq⟩
    · rw [hws] at hq; exact ⟨pb hpb hq, jb hpb hq⟩
    · rw [hnr] at hq; exact ⟨pb hrb hq, jb hrb hq⟩
    · exact ⟨pb hgb hq, jb hgb hq⟩
    · exact ⟨pr q (ro_const he J.free hq), jr (ro_const he J.free hq)⟩
    · exact ⟨pr q (witB q hq), jr (witB q hq)⟩

/-- **What the code after the dispatch reads holds at `2425`.** -/
theorem GroupsCut.tail (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc m) :
    TailWords (a.call rt S m0).dc (Plain (a.call rt S m0).dc σc m) g (nGroups a) (toF x.s) (skipBin a d x.s) σc m.dmem := by
  have R := H.run
  have fw : ∀ {o v : Nat}, WordAt m.dmem (lf m0 o) 8 v → WordAt m.dmem ((a.call rt S m0).dc.base + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ (show lf m0 o = _ from lf_eq (a.call rt S m0) o) ▸ h
  have hgb : (g, 24 * nGroups a) ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p := List.mem_cons_self ..
  have hlen : a.claim.point.length = P + 1 := N.point
  have hP := N.low
  have hP' := N.high
  have h46 : 2 ^ (P - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnG : nGroups a = 4 * 2 ^ (P - 5) := by
    show 2 ^ (a.claim.point.length - 4) = _
    rw [hlen, show P + 1 - 4 = P - 5 + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (P - 5) := Nat.pow_pos (by decide)
  have pr := fun q hq ↦ plain_ro (q := q) he R hq
  have pb : ∀ {b : Region} {q}, b ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p → InRange b.1 b.2 q → Plain (a.call rt S m0).dc σc m q := fun hb hq ↦ R.blockKeep he hb hq
  have offg : ∀ q, RoB (a.call rt S m0) q → OffG (Plain (a.call rt S m0).dc σc m) g (24 * nGroups a) q := fun q hq ↦ ⟨pr q hq, ro_block R hq hgb⟩
  have hb : ∀ k < 16, F192At m.dmem ((a.call rt S m0).dc.base + BitVec.ofNat 64 (4944 + 24 * k)) (skipBin a d x.s k) := fun k hk ↦ by
    have h := H.binary k hk
    rw [show lf m0 4928 = (a.call rt S m0).l + BitVec.ofNat 64 (4928 + 16) from lf_eq (a.call rt S m0) 4928, add_add_ofNat] at h
    unfold skipBin
    exact h
  have hs : F192At m.dmem ((a.call rt S m0).dc.base + BitVec.ofNat 64 2000) (toF x.s) := by
    have h := H.sAt
    rw [show lf m0 1984 = (a.call rt S m0).l + BitVec.ofNat 64 (1984 + 16) from lf_eq (a.call rt S m0) 1984] at h
    exact h
  have h1 := fw H.groupsVec.1
  have h2 := fw H.groupsVec.2.1
  exact ⟨eval_consts he J.free R offg, index_consts he J.free R offg, hs, hb, h1, h2, ⟨by omega, by omega⟩, (R.blocks _ hgb).1, fun q hq ↦ pb hgb hq⟩

/-- **What the skip phase asks holds at `2425`.** -/
theorem GroupsCut.phase (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) P d) (J : JobFile (a.call rt S m0)) (hvt : NoWrap (addrOf skipK.vt) (vtableCall + 8)) (W : WitM (a.call rt S m0) P V)
    (hT : a.X.T < 2 ^ 56) (H : GroupsCut rt S a d m0 lines Q t e p g x sp pf pv σc m) :
    SkipPhase (a.call rt S m0).dc (skipM a d V x.s) (WitLayer.WitAt (a.call rt S m0).wit V) (WitLayer.WitFp (a.call rt S m0).wit V) p Q.rounds (a.call rt S m0).wit g (P + 4) (nGroups a) (toF x.s) (skipBin a d x.s) σc lines m := by
  have R := H.run
  have hK : SiteFit skipK := ⟨rfl, by decide, by decide +kernel, hvt⟩
  have hD := R.disp
  have hgb : (g, 24 * nGroups a) ∈ (g, 24 * nGroups a) :: polyBlocks Q t e p := List.mem_cons_self ..
  have hvr : ∀ i < 8, RoB (a.call rt S m0) (addrOf skipK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦ hK.vtRo he J.free (inRange_of_lt _ hi)
  have hcells : ∀ i < a.X.T, ∀ q, InRange (scratchCell (a.X.tbs i) a.X.off) scratchCellBytes q → Used (a.call rt S m0).X lines m.dmem q := fun i hi q hq ↦ .inr (.inr (.inl ⟨i, hi, hq⟩))
  refine ⟨H.start he N J hvt W hT, H.tail (P := P) he N J, fun q hq hs ↦ (R.ro_get he (ro_constB he J.free hq)).2.2 (shared_used hs), fun q hq ↦ ?_⟩
  have hu := (site_block hK he R hgb hq).used
  refine ⟨fun hs ↦ hu (shared_used hs), fun i hi ↦ ⟨fun hc ↦ hu (hcells i hi q hc), fun hw ↦ (hD.tls i hi).2.2.2.2.2.2 q (.inr hw) _ (R.blocks _ hgb).1 hq⟩, fun i hi e ↦ ro_block R (hvr i hi) hgb (e ▸ hq)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.GroupsCut.phase
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.skip_claim
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.skipSums_view
