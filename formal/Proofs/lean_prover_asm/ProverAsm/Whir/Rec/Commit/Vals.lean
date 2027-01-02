module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Commit.X64.Ood.Point
public import ProverAsm.Mle.Eq

/-!
# Scalars in the two layouts

`eq_table`'s contract states a scalar by its three words, the cuts by its bytes. `eAt_words`, `eAt_bytes`: one from the other. `vec_words`: a drawn `Vec`. `eqTable_bytes`: the equality table.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover
open ProverX64V3Clmul.Mle

public section

variable {d : DataMem} {a : BitVec 64} {x : E}

theorem kBytes_length (x : K) : x.toBytes.length = 8 := by simp [K.toBytes, KeccakHash.wordBytes]

theorem eBytes_length (x : E) : x.toBytes.length = 24 := by simp [E.toBytes, kBytes_length]

theorem kAt_word {x : K} (h : BytesAt d a x.toBytes) : WordAt d a 8 x.lane.toNat :=
  ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨x.lane.toNat_lt, by rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]; exact h⟩

theorem kAt_bytes {x : K} (h : WordAt d a 8 x.lane.toNat) : BytesAt d a x.toBytes := by
  have := (ProverAsm.Bus.X64.usizeAt_of_wordAt h x.lane.toNat_lt).2
  rwa [Nat.toUInt64_eq, UInt64.ofNat_toNat] at this

/-- **A scalar's words from its bytes.** -/
theorem eAt_words (h : BytesAt d a x.toBytes) : EqEval.EAt d a x := by
  have hb : ∀ i (hi : i < x.toBytes.length), d.get? (a + BitVec.ofNat 64 i) = some x.toBytes[i] := h
  refine ⟨kAt_word (x := x.c0) fun i hi ↦ ?_, kAt_word (x := x.c1) fun i hi ↦ ?_, kAt_word (x := x.c2) fun i hi ↦ ?_⟩
  all_goals rw [kBytes_length] at hi
  · rw [hb i (by rw [eBytes_length]; omega)]
    simp only [E.toBytes]
    rw [List.getElem_append_left (by simp [kBytes_length]; omega), List.getElem_append_left (by simp [kBytes_length]; omega)]
    rfl
  · rw [show a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc], hb (8 + i) (by rw [eBytes_length]; omega)]
    simp only [E.toBytes]
    rw [List.getElem_append_left (by simp [kBytes_length]; omega), List.getElem_append_right (by simp [kBytes_length])]
    simp only [kBytes_length, Nat.add_sub_cancel_left]
    rfl
  · rw [show a + 16#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (16 + i) by rw [BitVec.ofNat_add, ← BitVec.add_assoc], hb (16 + i) (by rw [eBytes_length]; omega)]
    simp only [E.toBytes]
    rw [List.getElem_append_right (by simp [kBytes_length])]
    simp only [List.length_append, kBytes_length, Nat.reduceAdd, Nat.add_sub_cancel_left]
    rfl

/-- **A scalar's bytes from its words.** -/
theorem eAt_bytes (h : EqEval.EAt d a x) : BytesAt d a x.toBytes := by
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : BytesAt d a (x.limb 0).toBytes := kAt_bytes (x := x.c0) h0
  have e1 : BytesAt d (a + 8#64) (x.limb 1).toBytes := kAt_bytes (x := x.c1) h1
  have e2 : BytesAt d (a + 16#64) (x.limb 2).toBytes := kAt_bytes (x := x.c2) h2
  refine ProverAsm.Transcript.X64Tier.BytesAt.append (ProverAsm.Transcript.X64Tier.BytesAt.append e0 ?_) ?_
  · rw [kBytes_length]; exact e1
  · rw [List.length_append, kBytes_length, kBytes_length]; exact e2

/-- **A `Vec` of scalars, drawn by `sample_vec`**: its length, its buffer, its scalars by words. -/
theorem vec_words {xs : List E} (h : ProverAsm.Statement.VecEAt (fun _ ↦ True) d a xs) :
    ∃ cap ptr, UsizeAt d a cap ∧ UsizeAt d (off a 8) ptr ∧ UsizeAt d (off a 16) xs.length ∧ xs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr + 24 * xs.length ≤ 2 ^ 64 ∧ EqEval.EsAt d (BitVec.ofNat 64 ptr) xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, -, -, h6, h7⟩ := ProverAsm.Commit.X64.Ood.vecEAt_bytes h
  refine ⟨cap, ptr, h1, h2, h3, h4, h5, h6, fun i hi ↦ eAt_words fun j hj ↦ ?_⟩
  rw [eBytes_length] at hj
  have hl : ∀ l : List E, (l.flatMap E.toBytes).length = 24 * l.length := ProverAsm.Whir.Rec.Kit.length_flatMap eBytes_length
  have e : xs.flatMap E.toBytes = (xs.take i).flatMap E.toBytes ++ (xs[i].toBytes ++ (xs.drop (i + 1)).flatMap E.toBytes) := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons]
  have ht : ((xs.take i).flatMap E.toBytes).length = 24 * i := by rw [hl, List.length_take, Nat.min_eq_left (by omega)]
  rw [e] at h7
  have h8 := h7 (24 * i + j) (by rw [List.length_append, List.length_append, ht, eBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h8, List.getElem_append_right (by omega)]
  simp only [ht, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by rw [eBytes_length]; omega)]

/-- **The equality table's bytes** from its scalars by words. -/
theorem eqTable_bytes {z : List E} (h : ∀ i < 2 ^ z.length, EqEval.EAt d (a + BitVec.ofNat 64 (24 * i)) (ProverAsm.Mle.eqWeight z i)) : BytesAt d a ((eqTable z).toList.flatMap E.toBytes) := by
  refine ProverAsm.Keccak.X64.HashMany.bytesAt_flatMap eBytes_length _ _ fun j hj ↦ ?_
  have hj' : j < 2 ^ z.length := by rwa [Array.length_toList, ProverAsm.Mle.eqTable_size] at hj
  have h1 := eAt_bytes (h j hj')
  have hs : j < (eqTable z).size := by rwa [Array.length_toList] at hj
  rw [← ProverAsm.Mle.eqTable_getD z hj'] at h1
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some, ← Array.getElem_toList] at h1

end

end ProverAsm.Whir.Rec.Commit
