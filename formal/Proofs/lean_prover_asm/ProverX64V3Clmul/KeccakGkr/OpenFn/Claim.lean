module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc

/-!
# What `open` reads of the claim (x86-64)

`ORun.claim_words`, `ORun.claim_vec`: the claim's words, its point and its weights, along the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt wordAt_of_natAt eAt_of_f192At claimBlocks vecBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

public section

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {m : MachineData}

theorem ORun.claim_word (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) {o n v : Nat} (ho : o + n ≤ 456) (hw : WordAt c.m0.dmem (c.ca + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.ca + BitVec.ofNat 64 o) n v := hw.of_agree fun i hi ↦ by
  rw [Prove.add_add_ofNat]
  exact h.claim_get he ⟨_, List.mem_cons_self .., inRange_of_lt _ (by omega)⟩

/-- The claim as a region of a walk. -/
theorem ORun.claim_reg (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) : Reg1 c.dc m (c.ca, 456) :=
  h.clb_reg he (by decide) (he.rsOk (c.ca, 456) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 fun _ hq ↦ ⟨_, List.mem_cons_self .., hq⟩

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
theorem ORun.claim_words (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) :
    WordAt m.dmem (c.ca + BitVec.ofNat 64 8) 8 c.pb.1.toNat ∧ WordAt m.dmem (c.ca + BitVec.ofNat 64 16) 8 (c.P + 1) ∧ WordAt m.dmem (c.ca + BitVec.ofNat 64 32) 8 c.wb.1.toNat ∧
      WordAt m.dmem (c.ca + BitVec.ofNat 64 40) 8 1600 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := he.claimAt
  have v1 := (vec_of h1 h2 h3).1
  have v2 := (vec_of h4 h5 (by rw [Prove.add_add_ofNat]; exact h6)).1
  rw [he.facts.point] at v1
  rw [he.facts.weights, Prove.add_add_ofNat] at v2
  exact ⟨h.claim_word he (by decide) h3, h.claim_word he (by decide) v1, h.claim_word he (by decide) h6, h.claim_word he (by decide) v2⟩

omit [Kraken.Labels] in
/-- The claim's blocks have their elements' bytes. -/
theorem claim_bytes {b : BitVec 64 × Nat} (hb : b = c.pb ∨ b = c.wb) {n : Nat} (hn : n ≤ b.2) {q : BitVec 64} (hq : InRange b.1 (24 * n) q) : ClB c q := by
  have h0 : b.2 ≠ 0 := fun h0 ↦ by
    have : n = 0 := by omega
    subst this
    exact absurd hq (Nat.not_lt_zero _)
  refine ⟨vecBlock b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)), Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ hn)⟩
  rcases hb with rfl | rfl
  · exact List.mem_append_left _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _)
  · exact List.mem_append_right _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _)

/-- **A vector of the claim along the run**: its elements, and its bytes are the claim's. -/
theorem ORun.claim_vec (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc m) {b : BitVec 64 × Nat} {xs : List E} (hb : b = c.pb ∧ xs = c.cl.point ∨ b = c.wb ∧ xs = c.cl.weights) :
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

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.claim_vec
