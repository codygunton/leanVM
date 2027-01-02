module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Tab
import ProverAsm.Heavy

/-!
# The claim's point along `prove_layer` (x86-64)

`LRun.pointAt`: a coordinate of the claim's point, which the caller gave, is the same all along the run, and a walk may read it as a region of its own.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks claimBlocks vecBlock not_unm_of_isSome)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {r : Nat} {m : MachineData}

/-- **The claim's blocks keep their bytes** along the run, and a stretch keeps them. -/
theorem LRun.claim_same (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {q : BitVec 64} (hq : InRegions (claimBlocks c.pb c.wb) q) : m.dmem.get? q = c.m0.dmem.get? q ∧ Keep c σ m.dmem q := by
  obtain ⟨b, hb, hin⟩ := hq
  have hmem : b ∈ c.rs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
  have hrs : InRegions c.rs q := ⟨b, hmem, hin⟩
  obtain ⟨o1, -, o3, o4, o5, -⟩ := he.rsOff q hrs
  have hsh := he.shared q (.inr (.inr (.inr (.inl hrs))))
  have hm : (c.m0.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hin
    exact (he.rsOk b hmem).2 i hi
  have hap : ∀ b' ∈ (c.out, 456) :: scratchBlocks c.tb c.pdb, ¬InRange b'.1 b'.2 q := fun b' hb' hq' ↦ by
    have hmem' : b' ∈ c.rs := (List.mem_cons.mp hb').elim (fun e ↦ e ▸ List.mem_cons_self ..)
      fun hb' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb')))
    have hA : Apart b'.1 b'.2 b.1 b.2 := by
      have hp := he.rsApart
      unfold LCall.rs at hp
      simp only [List.cons_append, List.pairwise_cons, List.pairwise_append] at hp
      obtain ⟨p1, -, -, p2⟩ := hp
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact p1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
      · exact p2.2.2 b' hb' b hb
    exact apart_not (he.rsOk b' hmem').1 (he.rsOk b hmem).1 hA hq' hin
  have hW : ¬Wr c q := by
    rintro (h' | h' | ⟨b', hb', h'⟩ | h' | h')
    · exact o1 (scratch_ret h')
    · exact hap _ (List.mem_cons_self ..) h'
    · exact hap b' (List.mem_cons_of_mem _ hb') h'
    · exact o3 h'
    · exact hsh (.inl h')
  have hG : ¬(oldLine c q ∨ ProofB c q) := by
    rintro (h' | h')
    · exact hsh (oldLine_shared h')
    · exact o4 (block_blocks h')
  have e := h.frame.get_eq o5 hW hG hm
  have hf := h.fix_off he (.inr (.inr hrs))
  exact ⟨e, by rw [e]; exact hm, fun hown ↦ hf (.inl hown), fun hs ↦ o1 (he.stk_ret hs)⟩

omit [Kraken.Labels] in
/-- A word given by its bytes. -/
theorem word_of_leBytes {d : DataMem} {p : BitVec 64} {v : BitVec 64} (h : BytesAt d p (ProverAsm.Statement.leBytes 8 v.toNat)) : KeccakF.WordAt d p v := fun i hi ↦ by
  have hi : i < 8 := by simpa using hi
  refine (h i (by simpa [ProverAsm.Statement.leBytes] using hi)).trans (congrArg some ?_)
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range, NativeRustcX64.Sym.byteOf]
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod, Nat.pow_mul]

/-- The point's buffer does not wrap. -/
theorem LEntry.point_lt (he : LEntry c) : 24 * c.cl.point.length ≤ 2 ^ 64 := by
  obtain ⟨⟨_, ptr, -, -, -, -, -, -, -, hnw, -⟩, -⟩ := he.claimAt
  omega

/-- **Coordinate `i` of the claim's point**, along the run. -/
theorem LRun.pointAt (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) {i : Nat} (hi : i < c.cl.point.length) :
    ElemAt m.dmem (c.pb.1 + BitVec.ofNat 64 (24 * i)) (c.cl.point.getD i 0) ∧ Reg1 c.dc m (c.pb.1 + BitVec.ofNat 64 (24 * i), 24) := by
  obtain ⟨⟨cap, ptr, ⟨w1l, w1⟩, ⟨w2l, w2⟩, -, hle, -, -, -, hnw, hel⟩, w3, w4, -⟩ := he.claimAt
  have hcap : cap = c.pb.2 := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (word_of_leBytes (v := BitVec.ofNat 64 cap) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w1l]; exact w1.1))
    have := this.2.symm.trans w3.2
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w1l] at this
  have hptr : ptr = c.pb.1.toNat := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (word_of_leBytes (v := BitVec.ofNat 64 ptr) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w2l]; exact w2.1))
    have := this.2.symm.trans w4.2
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w2l] at this
  subst hcap hptr
  have hb : vecBlock c.pb ∈ claimBlocks c.pb c.wb := by
    unfold claimBlocks
    rw [ite_eq_right (by omega)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hin : ∀ j < 24, InRange c.pb.1 (24 * c.pb.2) (c.pb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
    have := (he.rsOk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))))).1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ (show _ < 24 * c.pb.2 by omega)
  have key := fun j hj ↦ h.claim_same he ⟨_, hb, hin j hj⟩
  have hnw' : NoWrap (c.pb.1 + BitVec.ofNat 64 (24 * i)) 24 := by
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, (h.lst he hr hdf).regX (by decide) hnw' fun q hq ↦ ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hel i hi
    have ep : BitVec.ofNat 64 (c.pb.1.toNat + 24 * i) = c.pb.1 + BitVec.ofNat 64 (24 * i) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ep] at e0 e1 e2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have mv : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 24 → KeccakF.WordAt c.m0.dmem (c.pb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) v → KeccakF.WordAt m.dmem (c.pb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) v :=
      fun {o v} ho hw j hj ↦ by
        have hj' : j < 8 := by simpa using hj
        refine Eq.trans ?_ (hw j hj)
        have := (key (o + j) (by omega)).1
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    refine ⟨?_, mv (by decide) (word_of_leBytes e1.2.1), mv (by decide) (word_of_leBytes e2.2.1)⟩
    have := mv (o := 0) (by decide) (v := (toF (c.cl.point[i])).c0) (by rw [BitVec.add_zero]; exact word_of_leBytes e0.2.1)
    rwa [BitVec.add_zero] at this
  · obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
    exact (key j hj).2

end

end

#guard_axioms LRun.pointAt

end ProverX64V3Clmul.KeccakGkr.ProveLayer
