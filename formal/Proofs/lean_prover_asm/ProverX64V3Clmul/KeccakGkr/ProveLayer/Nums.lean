module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Vars
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.EqCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy

/-!
# The numbers and the data of a call of `prove_layer` (x86-64)

- `Nums`: the witness's shape, the claim's shape, the layer, and the bound on the packs' variables that the scratch's size gives;
- `LRun.wit_word`, `LRun.claim_word`, `LRun.point_at`, `LRun.weights_at`: the witness's and the claim's words along the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt wordAt_of_natAt eAt_of_f192At claimBlocks vecBlock WitnessMAt)
open ProverAsm.Model.KeccakGkr.Stage (packLog)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry)

@[expose] public section

/-- **The numbers of a call**: `2 ^ (P + 4)` instances, in `2 ^ (P - 5)` blocks; layer `d`. -/
structure Nums [Kraken.Labels] (c : LCall) (P d : Nat) : Prop where
  low : 5 ≤ P
  high : P ≤ 51
  nLog : c.w.shape.nLog = P + 4
  depth : c.w.shape.depth = 12
  written : c.w.written ≤ 2 ^ (P - 5)
  step : reg c.m0 .r8 = BitVec.ofNat 64 d ∧ d < 12
  point : c.cl.point.length = P + 1
  weights : c.cl.weights.length = 1600
  wit : NoWrap c.wit 88 ∧ ∀ i < 88, c.Rd (c.wit + BitVec.ofNat 64 i)
  rd : ∀ q, c.Rd q → (c.m0.dmem.get? q).isSome

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S off dd : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

/-- **The entry's numbers.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.nums (h : LayerEntry rt S tb cell off a dd m0) : Nums (a.call rt S m0) (packLog a.steps) dd := by
  obtain ⟨h5, hn⟩ := ProverAsm.Model.KeccakGkr.Stage.packLog_spec a.steps
  have hs : a.witness.shape = ⟨packLog a.steps + 4, 12⟩ := ProverAsm.Model.KeccakGkr.Stage.stageWitness_shape a.steps a.col a.fresh
  have hw := h.blocks.1
  have hH : packLog a.steps ≤ 51 := by
    have hl : (a.table.1, 8 * a.table.2) ∈ a.σ.live := h.pre.2.2.2.2.2.2.2 _ (List.mem_append_left _ (List.mem_cons_self ..))
    have hnw : NoWrap a.table.1 (8 * a.table.2) := (h.pre.1.1.2.2.1.2.2 _ hl).2.1
    unfold NoWrap at hnw
    rw [h.scratch.1] at hnw
    refine Classical.byContradiction fun hc ↦ ?_
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 49 ≤ packLog a.steps - 3 by omega)
    omega
  refine ⟨h5, hH, congrArg (·.nLog) hs, congrArg (·.depth) hs, ?_, h.step, h.point, h.weights, h.reads.2, h.reads.1⟩
  show a.witness.written ≤ _
  refine Nat.le_trans hw (Nat.le_of_eq ?_)
  rw [hs]
  show 2 ^ (packLog a.steps + 4) / 512 = _
  rw [show packLog a.steps + 4 = (packLog a.steps - 5) + 9 by omega, Nat.pow_add]
  exact Nat.mul_div_cancel _ (by decide)

end

section
variable [Kraken.Labels] {c : LCall} {P d : Nat} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {m : MachineData}

/-- A byte that the call only reads is as at the entry. -/
theorem LRun.rd_word (he : LEntry c) (N : Nums c P d) (h : LRun c lines bl sp' pf' pv σc m) {a : BitVec 64} {n v : Nat} (hr : ∀ i < n, c.Rd (a + BitVec.ofNat 64 i)) (hw : WordAt c.m0.dmem a n v) :
    WordAt m.dmem a n v := hw.of_agree fun i hi ↦ h.rd_get he (hr i hi) (N.rd _ (hr i hi))

theorem LRun.wit_word (he : LEntry c) (N : Nums c P d) (h : LRun c lines bl sp' pf' pv σc m) {o n v : Nat} (ho : o + n ≤ 88) (hw : WordAt c.m0.dmem (c.wit + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.wit + BitVec.ofNat 64 o) n v := h.rd_word he N (fun i hi ↦ by rw [Prove.add_add_ofNat]; exact N.wit.2 _ (by omega)) hw

/-- **The witness's words**: `n_log`, the depth, the blocks written. -/
theorem LRun.wit_words (he : LEntry c) (N : Nums c P d) (h : LRun c lines bl sp' pf' pv σc m) :
    WordAt m.dmem (c.wit + BitVec.ofNat 64 64) 8 (P + 4) ∧ WordAt m.dmem (c.wit + BitVec.ofNat 64 72) 8 12 ∧ WordAt m.dmem (c.wit + BitVec.ofNat 64 80) 8 c.w.written := by
  obtain ⟨-, -, h1, h2, h3⟩ := he.witAt
  rw [N.nLog] at h1
  rw [N.depth] at h2
  exact ⟨h.wit_word he N (by decide) (wordAt_of_natAt h1), h.wit_word he N (by decide) (wordAt_of_natAt h2), h.wit_word he N (by decide) (wordAt_of_natAt h3)⟩

/-- The witness as a region of a walk. -/
theorem LRun.wit_reg (he : LEntry c) (N : Nums c P d) (h : LRun c lines bl sp' pf' pv σc m) : Reg1 c.dc m (c.wit, 88) :=
  ⟨by show 0 < 88; decide, fun i hi ↦ by rw [h.rd_get he (N.wit.2 i hi) (N.rd _ (N.wit.2 i hi))]; exact N.rd _ (N.wit.2 i hi), N.wit.1, fun q hq hin ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact (he.rd _ (N.wit.2 i hi)).2.1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

theorem LRun.claim_word (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc m) {o n v : Nat} (ho : o + n ≤ 456) (hw : WordAt c.m0.dmem (c.ca + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.ca + BitVec.ofNat 64 o) n v := hw.of_agree fun i hi ↦ by
  rw [Prove.add_add_ofNat]
  exact h.claim_get he ⟨_, List.mem_cons_self .., inRange_of_lt _ (by omega)⟩

/-- The claim as a region of a walk. -/
theorem LRun.claim_reg (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc m) : Reg1 c.dc m (c.ca, 456) :=
  h.clb_reg he (by decide) (he.rsOk (c.ca, 456) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1 fun _ hq ↦ ⟨_, List.mem_cons_self .., hq⟩

omit [Kraken.Labels] in
/-- A `Vec` of the claim: its words and its elements. -/
theorem vec_of {R : BitVec 64 → Prop} {dm : DataMem} {a : BitVec 64} {xs : List E} {b : BitVec 64 × Nat} (h : ProverAsm.Statement.VecEAt R dm a xs) (hc : WordAt dm a 8 b.2)
    (hp : WordAt dm (a + 8#64) 8 b.1.toNat) : WordAt dm (a + BitVec.ofNat 64 16) 8 xs.length ∧ xs.length ≤ b.2 ∧ b.1.toNat % 8 = 0 ∧ NoWrap b.1 (24 * xs.length) ∧ EsAt dm b.1 xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, -, -, h6, h7, h8⟩ := h
  have e1 : cap = b.2 := (wordAt_of_natAt h1).2.symm.trans hc.2
  have e2 : ptr = b.1.toNat := (wordAt_of_natAt h2).2.symm.trans hp.2
  subst e1 e2
  refine ⟨wordAt_of_natAt h3, h4, h6, h7, fun i hi ↦ ?_⟩
  have := eAt_of_f192At (h8 i hi)
  rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- **The claim's words**: the point's and the weights' buffers and lengths. -/
theorem LRun.claim_words (he : LEntry c) (N : Nums c P d) (h : LRun c lines bl sp' pf' pv σc m) :
    WordAt m.dmem (c.ca + BitVec.ofNat 64 8) 8 c.pb.1.toNat ∧ WordAt m.dmem (c.ca + BitVec.ofNat 64 16) 8 (P + 1) ∧ WordAt m.dmem (c.ca + BitVec.ofNat 64 32) 8 c.wb.1.toNat ∧
      WordAt m.dmem (c.ca + BitVec.ofNat 64 40) 8 1600 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := he.claimAt
  have v1 := (vec_of h1 h2 h3).1
  have v2 := (vec_of h4 h5 (by rw [Prove.add_add_ofNat]; exact h6)).1
  rw [N.point] at v1
  rw [N.weights, Prove.add_add_ofNat] at v2
  exact ⟨h.claim_word he (by decide) h3, h.claim_word he (by decide) v1, h.claim_word he (by decide) h6, h.claim_word he (by decide) v2⟩

omit [Kraken.Labels] in
/-- The claim's blocks have their elements' bytes. -/
theorem claim_bytes {b : BitVec 64 × Nat} (hb : b = c.pb ∨ b = c.wb) {n : Nat} (hn : n ≤ b.2) {q : BitVec 64} (hq : InRange b.1 (24 * n) q) : ClB c q := by
  have h0 : b.2 ≠ 0 := fun h0 ↦ by
    have : n = 0 := by omega
    subst this
    exact absurd hq (Nat.not_lt_zero _)
  refine ⟨vecBlock b, List.mem_cons_of_mem _ ?_, Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ hn)⟩
  rcases hb with rfl | rfl
  · exact List.mem_append_left _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _)
  · exact List.mem_append_right _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _)

/-- **A vector of the claim along the run**: its elements, and its bytes are the claim's. -/
theorem LRun.claim_vec (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc m) {b : BitVec 64 × Nat} {xs : List E} (hb : b = c.pb ∧ xs = c.cl.point ∨ b = c.wb ∧ xs = c.cl.weights) :
    b.1.toNat % 8 = 0 ∧ NoWrap b.1 (24 * xs.length) ∧ EsAt m.dmem b.1 xs ∧ ∀ q, InRange b.1 (24 * xs.length) q → ClB c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := he.claimAt
  have v : xs.length ≤ b.2 ∧ b.1.toNat % 8 = 0 ∧ NoWrap b.1 (24 * xs.length) ∧ EsAt c.m0.dmem b.1 xs := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (vec_of h1 h2 h3).2
    · exact (vec_of h4 h5 (by rw [Prove.add_add_ofNat]; exact h6)).2
  obtain ⟨v1, v2, v3, v4⟩ := v
  have hq : ∀ q, InRange b.1 (24 * xs.length) q → ClB c q := fun q hq ↦ claim_bytes (hb.imp (·.1) (·.1)) v1 hq
  refine ⟨v2, v3, fun i hi ↦ ?_, hq⟩
  obtain ⟨e1, e2, e3⟩ := v4 i hi
  have hg : ∀ j < 24, m.dmem.get? (b.1 + BitVec.ofNat 64 (24 * i + j)) = c.m0.dmem.get? (b.1 + BitVec.ofNat 64 (24 * i + j)) := fun j hj ↦ h.claim_get he (hq _ (inRange_of_lt _ (by omega)))
  refine ⟨e1.of_agree fun j hj ↦ by rw [Prove.add_add_ofNat]; exact hg j (by omega), e2.of_agree fun j hj ↦ ?_, e3.of_agree fun j hj ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat, Prove.add_add_ofNat]; exact hg _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat, Prove.add_add_ofNat]; exact hg _ (by omega)

/-- **The bytes of a block of the run stay** across what takes or writes none of them. -/
theorem LRun.block_keep (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc m) {b : Region} (hb : b ∈ bl) {m' : MachineData} {σ2 : RtState} {r : Nat} {G D : BitVec 64 → Prop} {dr : List (Nat × Nat)}
    (L : LSt c.dc r (KeepBut c σc m.dmem G D) dr m σ2 m') {q : BitVec 64} (hq : InRange b.1 b.2 q) (hG : ¬G q) (hD : ¬D q) : m'.dmem.get? q = m.dmem.get? q := by
  have hoff := h.live_off (h.blocks b hb).1 hq
  refine (L.keep q ⟨⟨?_, fun ho ↦ hoff (.inl ho), fun hs ↦ (h.block_off he hb hq).1 (he.stk_ret hs)⟩, hG, hD⟩).1
  refine Classical.byContradiction fun hn ↦ hoff (.inr ?_)
  cases hq' : m.dmem.get? q <;> simp_all

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.nums
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.claim_vec
