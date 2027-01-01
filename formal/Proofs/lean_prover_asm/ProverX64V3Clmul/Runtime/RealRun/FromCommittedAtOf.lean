module

public import ProverX64V3Clmul.Runtime.RealRun.FromCommittedAt
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverAsm.Heavy

/-!
# The checks at the entry of `from_committed` give `FromCommittedPre`

- **`fromCommittedPre_of`**: `fcParts` gives `FromCommittedPre` for `Stop.σP`, the shape in RSI and RDX, and the column `fcCol s` at R8.
- `sliceAt_of`, `column_eq`, `shape_eq`: `keccakCallParts` gives the slice of the committed stack at the call, that the column at the entry is the window of this slice, and the shape.

This module is not in the program `realrun`: its imports are proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.KeccakGkr

public section

/-- The column: the words at R8. -/
@[expose] def fcCol (s : Stop) : Array LeanVM.Parameters.K := (ksOf s (s.reg .r8) (s.reg .r9).toNat).toArray

theorem fcCol_size (s : Stop) : (fcCol s).size = (s.reg .r9).toNat := by simp [fcCol, ksOf]

/-- **`fcParts` gives `FromCommittedPre`**, for a runtime whose invariant holds. -/
theorem fromCommittedPre_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rt : Runtime} (h : (fcParts R s S).all (·.2 ()) = true) (hinv : rt.Inv (s.σP R) s.data.dmem) :
    FromCommittedPre rt S (s.σP R) s.threadCount s.pool s.workers s.workerIdCell s.scratches ⟨(s.reg .rsi).toNat, (s.reg .rdx).toNat⟩ (s.reg .rcx).toNat (fcCol s) s.data := by
  simp only [fcParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, ⟨⟨a5, a6⟩, a7⟩, ⟨-, a8⟩, a9, ⟨-, b1⟩, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, ⟨hf, c6⟩, c7, ⟨-, c8⟩⟩ := h
  have hr : fromCommittedRegions s.data (fcCol s) = [(s.reg .rdi, 88), (s.reg .r8, 8 * (s.reg .r9).toNat)] := by
    unfold fromCommittedRegions
    rw [fcCol_size, Stop.reg_data, Stop.reg_data]
  unfold FromCommittedPre
  dsimp only
  rw [hr]
  simp only [Stop.reg_data]
  refine ⟨df_of a1, by rw [Stop.rsp_data]; exact a2, rtPreP_of a3 hinv, poolReady_of a4, trivial, trivial, ⟨a5, a6, a7⟩, trivial, a8, (fcCol_size s).symm, ?_, by rw [fcCol_size]; exact b1, b2, mappedAt_of b3, tablesAt_of b4, fun a ha ↦ ?_,
    vtablesAt_of b6, rcAt_of b7, mappedAt_of b8, wordAt_of b9, wordAt_of c1, regionsRo_of c2, scratchPre_of c3, panicFree_of c4, rodataSafe_of c5, sharedApart_of hf c6, offStack_of c7, hole_of hf c8⟩
  · show ProverAsm.Statement.Commit.KsAt s.data.dmem (s.reg .r8) (ksOf s (s.reg .r8) (s.reg .r9).toNat)
    exact ksMem_of a9
  · exact of_decide_eq_true (List.all_eq_true.mp b5 a ha)

section
variable {s c e : Stop}

theorem ksOf_length (s : Stop) (a : BitVec 64) (n : Nat) : (ksOf s a n).length = n := by simp [ksOf]

/-- The words at `a`, as the slice of the statement. -/
theorem sliceAt_of {a : BitVec 64} {n : Nat} (h0 : a ≠ 0) (h8 : a.toNat % 8 = 0) (h : ksMemB s a n = true) :
    SliceAt 8 8 (KAt fun _ ↦ True) s.data.dmem a.toNat (ksOf s a n) := by
  simp only [ksMemB, Bool.and_eq_true] at h
  have hw := noWrap_of h.1
  have hm := mappedAt_of h.2
  have hf := fits_of_mapped h.2
  unfold NoWrap at hw
  refine ⟨fun hz ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using hz)), h8, by rw [ksOf_length]; exact hw, fun i hi ↦ ?_⟩
  rw [ksOf_length] at hi
  have hx : (ksOf s a n)[i]'(by rw [ksOf_length]; exact hi) = LeanVM.Parameters.K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8)) := by simp [ksOf]
  have ha : BitVec.ofNat 64 (a.toNat + 8 * i) = a + BitVec.ofNat 64 (8 * i) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hx, ha]
  have hmi : Mapped s.data.dmem (a + BitVec.ofNat 64 (8 * i)) 8 := fun j hj ↦ by
    have := hm (8 * i + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact ProverX64V3Clmul.KeccakGkr.Prove.natAt_of_wordAt (laneAt_val hf hmi) (UInt64.toNat_lt _)

theorem wordVal_same {a : BitVec 64} {n i : Nat} (h : sameBytesB c e a (8 * n) = true) (hi : i < n) :
    wordVal e (a + BitVec.ofNat 64 (8 * i)) 8 = wordVal c (a + BitVec.ofNat 64 (8 * i)) 8 := by
  have hs := h
  simp only [sameBytesB, sameOffBy, Bool.and_eq_true] at hs
  rw [← wordOf_data hs.1.2, ← wordOf_data hs.1.1]
  unfold ProverAsm.Runtime.wordOf
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have := (same_of h (i := 8 * i + j) (by have := List.mem_range.mp hj; omega)).resolve_right Bool.false_ne_true
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  rw [this.1]

/-- **The column at the entry is the window `i, n` of the stack at the call.** -/
theorem column_eq {a : BitVec 64} {N i n : Nat} (hi : i + n ≤ N) (h8 : e.reg .r8 = a + BitVec.ofNat 64 (8 * i)) (h9 : (e.reg .r9).toNat = n) (h : sameBytesB c e (e.reg .r8) (8 * (e.reg .r9).toNat) = true) :
    fcCol e = (ksOf c a N).toArray.extract i (i + n) := by
  refine Array.ext (by rw [fcCol_size, Array.size_extract, List.size_toArray, ksOf_length]; omega) fun j h1 h2 ↦ ?_
  rw [fcCol_size] at h1
  simp only [fcCol, ksOf, List.getElem_toArray, List.getElem_map, List.getElem_range, Array.getElem_extract]
  rw [wordVal_same h h1, h8, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The shape of the registers is the one of `instances` rows. -/
theorem shape_eq {n : Nat} (h1 : (e.reg .rsi).toNat = (ProverAsm.Model.Orch.shape n).nLog) (h2 : (e.reg .rdx).toNat = (ProverAsm.Model.Orch.shape n).depth) :
    (⟨(e.reg .rsi).toNat, (e.reg .rdx).toNat⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape n) := by rw [h1, h2]; rfl

end

end

#guard_axioms fromCommittedPre_of
#guard_axioms sliceAt_of
#guard_axioms column_eq
#guard_axioms shape_eq

end ProverX64V3Clmul.Runtime.RealRun
