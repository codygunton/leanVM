import ProverX64V3Clmul.Runtime.Witness.Joint.States.Kit
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Values
import ProverX64V3Clmul.Runtime.Witness.Joint.MlePre
import ProverAsm.Commit.X64.Ood.Point
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Runtime.LibcWitness.HoleLib
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy

/-!
# The memory of a call of the Keccak prover, with two threads

`entK` has the values of `Values.lean` in `Area` beside the state with two threads (`TwoState.dT`): the witness with its extent of 2560000 bytes, the output claim, the committed column, and a `ProverState` of zero bytes.
The bytes stay terms: no proof evaluates them.

- `witness_at`, `output_at`, `column_at`, `state_at`: each value is there, as the contracts lay it out;
- `disp_two`: the memory of a dispatch (`DispAt`, `Disp.There`), for any data of a call, and `shared_kinds`: where its bytes are;
- `ObjK`: the bytes that the call only reads: its objects in `Area`, and the windows of the constants and vtables `constsK` of the image.

This is the two-thread model host: the library is code, and the second thread and the ready pool are in the runtime's state.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters XmssAsm.Witness
open ProverAsm.Runtime hiding Disp
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE σ2)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap)
open ProverX64V3Clmul.Mle.FillTab (mleDisp DispAt Disp vtLabel vtSlot)
open ProverX64V3Clmul.KeccakGkr

/-! ## Values as bytes -/

/-- A scalar's 24 bytes. -/
def bytesE (x : E) : List UInt8 := leBytes 8 x.c0.lane.toNat ++ leBytes 8 x.c1.lane.toNat ++ leBytes 8 x.c2.lane.toNat

theorem length_le (v : Nat) : (leBytes 8 v).length = 8 := by simp [leBytes]

theorem length_bytesE (x : E) : (bytesE x).length = 24 := by simp [bytesE, length_le]

theorem length_bytesK (x : K) : (K.toBytes x).length = 8 := by
  unfold K.toBytes
  rw [← ProverAsm.Commit.X64.Ood.leBytes_lane]
  exact length_le _

theorem length_flat {α : Type} {f : α → List UInt8} {n : Nat} (hf : ∀ x, (f x).length = n) : ∀ xs : List α, (xs.flatMap f).length = n * xs.length
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, List.length_append, hf, length_flat hf xs, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Element `i` of values that are laid out one after the other. -/
theorem at_flat {α : Type} {f : α → List UInt8} {n : Nat} (hf : ∀ x, (f x).length = n) {d : DataMem} : ∀ {xs : List α} {a : BitVec 64}, HoldsAt d a (xs.flatMap f) → ∀ i (hi : i < xs.length),
    HoldsAt d (a + BitVec.ofNat 64 (n * i)) (f xs[i])
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, a, h, i, hi => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := ProverAsm.Witness.BusEntry.holdsAt_append h
    rcases i with _ | i
    · rw [Nat.mul_zero]
      simpa using h1
    · rw [hf] at h2
      have := at_flat hf h2 i (by simpa using hi)
      rw [add_ofNat_add, show n + n * i = n * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]] at this
      exact this

section layouts
variable {R : BitVec 64 → Prop} {d : DataMem}

/-- The bytes of a region are in `R`. -/
def AllIn (R : BitVec 64 → Prop) (A n : Nat) : Prop := ∀ q : BitVec 64, A ≤ q.toNat → q.toNat < A + n → R q

theorem AllIn.at {A n o i : Nat} (h : AllIn R A n) (hA : A + n ≤ 2 ^ 64) (hi : o + i < n) : R (BitVec.ofNat 64 A + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add]
  exact h _ (by rw [nat_add (by omega)]; omega) (by rw [nat_add (by omega)]; omega)

theorem nat_at {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64) (h : HoldsAt d a (leBytes 8 v)) (hR : ∀ i < 8, R (a + BitVec.ofNat 64 i)) : NatAt R d a 8 v :=
  ⟨hv, h, fun i hi ↦ hR i (by rwa [length_le] at hi)⟩

/-- Word `i` of a region of words. -/
theorem word_at {A : Nat} {ws : List Nat} (h : HoldsAt d (BitVec.ofNat 64 A) (ws.flatMap (leBytes 8))) {n : Nat} (hn : 8 * ws.length ≤ n) (hn' : A + n ≤ 2 ^ 64) (hR : AllIn R A n) (i : Nat)
    (hi : i < ws.length) (hv : ws[i] < 2 ^ 64) : NatAt R d (BitVec.ofNat 64 A + BitVec.ofNat 64 (8 * i)) 8 ws[i] :=
  nat_at hv (at_flat length_le h i hi) fun _ hj ↦ hR.at hn' (by omega)

theorem f192_at {a : BitVec 64} {x : E} (h : HoldsAt d a (bytesE x)) (hR : ∀ i < 24, R (a + BitVec.ofNat 64 i)) : F192At R d a x := by
  obtain ⟨h12, h3⟩ := ProverAsm.Witness.BusEntry.holdsAt_append h
  obtain ⟨h1, h2⟩ := ProverAsm.Witness.BusEntry.holdsAt_append h12
  rw [List.length_append, length_le, length_le] at h3
  rw [length_le] at h2
  refine ⟨nat_at x.c0.lane.toNat_lt h1 fun i hi ↦ hR i (by omega), nat_at x.c1.lane.toNat_lt h2 fun i hi ↦ ?_, nat_at x.c2.lane.toNat_lt h3 fun i hi ↦ ?_⟩
  · rw [add_ofNat_add]
    exact hR _ (by omega)
  · rw [add_ofNat_add]
    exact hR _ (by omega)

/-- A `Vec` from its header's words and its elements. -/
theorem vec_of {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop} {a : BitVec 64} {ptr : Nat} {xs : List α} (h0 : NatAt R d a 8 xs.length) (h1 : NatAt R d (at' a 8) 8 ptr)
    (h2 : NatAt R d (at' a 16) 8 xs.length) (hc : xs.length < 2 ^ 63) (hp : ptr ≠ 0 ∧ ptr % 8 = 0 ∧ ptr + size * xs.length ≤ 2 ^ 64) (he : ∀ i (h : i < xs.length), elem d (BitVec.ofNat 64 (ptr + size * i)) xs[i]) :
    ProverAsm.Statement.VecAt R size 8 elem d a xs := ⟨_, ptr, h0, h1, h2, Nat.le_refl _, hc, hp.1, hp.2.1, hp.2.2, he⟩

/-- A `Vec` of scalars. -/
theorem vecE_of {a : BitVec 64} {ptr : Nat} {xs : List E} (h0 : NatAt R d a 8 xs.length) (h1 : NatAt R d (at' a 8) 8 ptr) (h2 : NatAt R d (at' a 16) 8 xs.length) (hc : xs.length < 2 ^ 63)
    (hp : ptr ≠ 0 ∧ ptr % 8 = 0 ∧ ptr + 24 * xs.length ≤ 2 ^ 64) (he : HoldsAt d (BitVec.ofNat 64 ptr) (xs.flatMap bytesE)) (hR : AllIn R ptr (24 * xs.length)) : ProverAsm.Statement.VecEAt R d a xs :=
  vec_of h0 h1 h2 hc hp fun i hi ↦ by
    rw [BitVec.ofNat_add]
    exact f192_at (at_flat length_bytesE he i hi) fun j hj ↦ hR.at hp.2.2 (by omega)

end layouts

/-! ## The data -/

/-- The words of the witness, of its extent's header and of the output claim's three `Vec`s. -/
def witWs : List Nat := [1, 0x20003000, 1, vecNoneTag, 0, 0, 0, 0, 9, 12, 1]
def extWs : List Nat := [320000, 0x21000000, 320000, 0, 1]
def outWs : List Nat := [9, 0x20005000, 9, 1600, 0x20006000, 1600, 4096, 0x20010000, 4096]

/-- The extent's words. -/
@[irreducible] def extVals : List UInt64 := (List.range (Prove.blockWords * 1)).map wordsV

theorem extVals_eq : extVals = (List.range (Prove.blockWords * 1)).map wordsV := by unfold extVals; rfl

/-- A word's 8 bytes. -/
def bytesW (w : UInt64) : List UInt8 := leBytes 8 w.toNat

theorem length_bytesW (w : UInt64) : (bytesW w).length = 8 := length_le _

/-- **The call's data.** -/
def entK : List Ent := [
  (BitVec.ofNat 64 0x20002000, 88, witWs.flatMap (leBytes 8)),
  (BitVec.ofNat 64 0x20003000, 40, extWs.flatMap (leBytes 8)),
  (BitVec.ofNat 64 0x20004000, 96, outWs.flatMap (leBytes 8) ++ bytesE 1),
  (BitVec.ofNat 64 0x20005000, 216, outV.instance.flatMap bytesE),
  (BitVec.ofNat 64 0x20006000, 38400, outV.weights.flatMap bytesE),
  (BitVec.ofNat 64 0x20010000, 98304, outV.blockWeights.toList.flatMap bytesE),
  (BitVec.ofNat 64 0x20040000, 262144, colV.toList.flatMap K.toBytes),
  (BitVec.ofNat 64 0x20090000, 288, List.replicate 288 0),
  (BitVec.ofNat 64 0x21000000, 2560000, extVals.flatMap bytesW)]

theorem length_extVals : extVals.length = 320000 := by
  unfold extVals
  rw [List.length_map, List.length_range]
  rfl

theorem length_blockW : outV.blockWeights.toList.length = 4096 := by
  show (Array.replicate 4096 (1 : E)).toList.length = 4096
  rw [Array.length_toList, Array.size_replicate]

theorem length_inst : outV.instance.length = 9 := List.length_replicate
theorem length_weights : outV.weights.length = 1600 := List.length_replicate

theorem data_keccak : Data entK where
  len := by
    simp only [entK, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨length_flat length_le _, length_flat length_le _, ?_, ?_, ?_, ?_, ?_, List.length_replicate, ?_⟩
    · rw [List.length_append, length_flat length_le, length_bytesE]
      rfl
    · rw [length_flat length_bytesE, length_inst]
    · rw [length_flat length_bytesE, length_weights]
    · rw [length_flat length_bytesE, length_blockW]
    · rw [length_flat length_bytesK, Array.length_toList, colV_size]
      decide
    · rw [length_flat length_bytesW, length_extVals]
  lay := by
    show Commit.LayOk [(BitVec.ofNat 64 0x20002000, 88), (BitVec.ofNat 64 0x20003000, 40), (BitVec.ofNat 64 0x20004000, 96), (BitVec.ofNat 64 0x20005000, 216), (BitVec.ofNat 64 0x20006000, 38400),
      (BitVec.ofNat 64 0x20010000, 98304), (BitVec.ofNat 64 0x20040000, 262144), (BitVec.ofNat 64 0x20090000, 288), (BitVec.ofNat 64 0x21000000, 2560000)]
    decide
  area := by
    simp only [entK, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {R : BitVec 64 → Prop}

theorem wit_words : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20002000) (witWs.flatMap (leBytes 8)) := dT_holds data_keccak (BitVec.ofNat 64 0x20002000, 88, witWs.flatMap (leBytes 8)) (.head _)
theorem ext_words : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20003000) (extWs.flatMap (leBytes 8)) := dT_holds data_keccak (BitVec.ofNat 64 0x20003000, 40, extWs.flatMap (leBytes 8)) (.tail _ (.head _))
theorem out_words : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20004000) (outWs.flatMap (leBytes 8) ++ bytesE 1) := dT_holds data_keccak (BitVec.ofNat 64 0x20004000, 96, outWs.flatMap (leBytes 8) ++ bytesE 1) (.tail _ (.tail _ (.head _)))
theorem inst_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20005000) (outV.instance.flatMap bytesE) := dT_holds data_keccak (BitVec.ofNat 64 0x20005000, 216, outV.instance.flatMap bytesE) (.tail _ (.tail _ (.tail _ (.head _))))
theorem weights_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20006000) (outV.weights.flatMap bytesE) := dT_holds data_keccak (BitVec.ofNat 64 0x20006000, 38400, outV.weights.flatMap bytesE) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem blockW_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20010000) (outV.blockWeights.toList.flatMap bytesE) := dT_holds data_keccak (BitVec.ofNat 64 0x20010000, 98304, outV.blockWeights.toList.flatMap bytesE) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
theorem col_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20040000) (colV.toList.flatMap K.toBytes) := dT_holds data_keccak (BitVec.ofNat 64 0x20040000, 262144, colV.toList.flatMap K.toBytes) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
theorem ps_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20090000) (List.replicate 288 0) := dT_holds data_keccak (BitVec.ofNat 64 0x20090000, 288, List.replicate 288 0) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
theorem vals_holds : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x21000000) (extVals.flatMap bytesW) := dT_holds data_keccak (BitVec.ofNat 64 0x21000000, 2560000, extVals.flatMap bytesW) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

/-- **The witness is in memory**, its bytes in `R`. -/
theorem witness_at (h1 : AllIn R 0x20002000 88) (h2 : AllIn R 0x20003000 40) (h3 : AllIn R 0x21000000 2560000) : Prove.WitnessMAt R (dT G C entK) (BitVec.ofNat 64 0x20002000) wV := by
  have hw : ∀ i (hi : i < witWs.length), NatAt R (dT G C entK) (BitVec.ofNat 64 0x20002000 + BitVec.ofNat 64 (8 * i)) 8 witWs[i] := fun i hi ↦
    word_at wit_words (n := 88) (by decide) (by decide) h1 i hi (by revert i; decide)
  have hx : ∀ i (hi : i < extWs.length), NatAt R (dT G C entK) (BitVec.ofNat 64 0x20003000 + BitVec.ofNat 64 (8 * i)) 8 extWs[i] := fun i hi ↦
    word_at ext_words (n := 40) (by decide) (by decide) h2 i hi (by revert i; decide)
  have w0 := hw 0 (by decide)
  have x0 := hx 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at w0 x0
  have hext : Prove.ExtentAt R (dT G C entK) (BitVec.ofNat 64 0x20003000) ⟨0, 1, wordsV⟩ := by
    have hl := length_extVals
    show ProverAsm.Statement.VecAt R 8 8 (fun d p (w : UInt64) ↦ NatAt R d p 8 w.toNat) (dT G C entK) (BitVec.ofNat 64 0x20003000) ((List.range (Prove.blockWords * 1)).map wordsV) ∧ _ ∧ _
    rw [← extVals_eq]
    refine ⟨vec_of (ptr := 0x21000000) (by rw [hl]; exact x0) (hx 1 (by decide)) (by rw [hl]; exact hx 2 (by decide)) (by rw [hl]; decide) (by rw [hl]; decide) fun i hi ↦ ?_, hx 3 (by decide), hx 4 (by decide)⟩
    rw [hl] at hi
    rw [BitVec.ofNat_add]
    exact nat_at (UInt64.toNat_lt _) (at_flat length_bytesW vals_holds i (by rw [length_extVals]; exact hi)) fun j hj ↦ h3.at (by decide) (by omega)
  unfold Prove.WitnessMAt
  rw [wV_extents, wV_padding, wV_shape, wV_written]
  exact ⟨vec_of (ptr := 0x20003000) w0 (hw 1 (by decide)) (hw 2 (by decide)) (by decide) (by decide) fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    exact hext, hw 3 (by decide), hw 8 (by decide), hw 9 (by decide), hw 10 (by decide)⟩

/-- **The output claim is in memory.** -/
theorem output_at (h1 : AllIn R 0x20004000 96) (h2 : AllIn R 0x20005000 216) (h3 : AllIn R 0x20006000 38400) (h4 : AllIn R 0x20010000 98304) :
    OutputClaimAt R (dT G C entK) (BitVec.ofNat 64 0x20004000) outV.instance outV.weights outV.blockWeights.toList outV.value := by
  obtain ⟨hws, hv⟩ := ProverAsm.Witness.BusEntry.holdsAt_append (out_words (G := G) (C := C))
  have hw : ∀ i (hi : i < outWs.length), NatAt R (dT G C entK) (BitVec.ofNat 64 0x20004000 + BitVec.ofNat 64 (8 * i)) 8 outWs[i] := fun i hi ↦
    word_at hws (n := 96) (by decide) (by decide) h1 i hi (by revert i; decide)
  have w0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at w0
  rw [length_flat length_le] at hv
  have e : ∀ a b, at' (at' (BitVec.ofNat 64 0x20004000) a) b = BitVec.ofNat 64 0x20004000 + BitVec.ofNat 64 (a + b) := fun a b ↦ add_ofNat_add _ _ _
  refine ⟨vecE_of (ptr := 0x20005000) (by rw [length_inst]; exact w0) (hw 1 (by decide)) (by rw [length_inst]; exact hw 2 (by decide)) (by rw [length_inst]; decide) (by rw [length_inst]; decide) inst_holds (by rw [length_inst]; exact h2),
    vecE_of (ptr := 0x20006000) (by rw [length_weights]; exact hw 3 (by decide)) (by rw [e]; exact hw 4 (by decide)) (by rw [length_weights, e]; exact hw 5 (by decide)) (by rw [length_weights]; decide) (by rw [length_weights]; decide)
      weights_holds (by rw [length_weights]; exact h3),
    vecE_of (ptr := 0x20010000) (by rw [length_blockW]; exact hw 6 (by decide)) (by rw [e]; exact hw 7 (by decide)) (by rw [length_blockW, e]; exact hw 8 (by decide)) (by rw [length_blockW]; decide) (by rw [length_blockW]; decide)
      blockW_holds (by rw [length_blockW]; exact h4), f192_at hv fun i hi ↦ ?_⟩
  exact h1.at (o := 8 * outWs.length) (by decide) (by show 8 * 9 + i < 96; omega)

/-- **The committed column is in memory**, for any data of a call that have it. -/
theorem column_of {es : List Ent} (hc : HoldsAt (dT G C es) (BitVec.ofNat 64 0x20040000) (colV.toList.flatMap K.toBytes)) (h : AllIn R 0x20040000 262144) : SliceAt 8 8 (KAt R) (dT G C es) 0x20040000 colV.toList := by
  have hl : colV.toList.length = 2 ^ 15 := by rw [Array.length_toList, colV_size]
  refine ⟨by decide, by decide, by rw [hl]; decide, fun i hi ↦ ?_⟩
  have hx := at_flat length_bytesK hc i hi
  rw [hl] at hi
  rw [BitVec.ofNat_add]
  refine nat_at (UInt64.toNat_lt _) ?_ fun j hj ↦ h.at (by decide) (by omega)
  rw [ProverAsm.Commit.X64.Ood.leBytes_lane]
  exact hx

/-- The same for the call's own data. -/
theorem column_at (h : AllIn R 0x20040000 262144) : SliceAt 8 8 (KAt R) (dT G C entK) 0x20040000 colV.toList := column_of col_holds h

theorem ps_zero {k n : Nat} (h : k + n ≤ 288) : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20090000 + BitVec.ofNat 64 k) (List.replicate n 0) := fun i hi ↦ by
  rw [List.length_replicate] at hi
  rw [add_ofNat_add, ps_holds (k + i) (by rw [List.length_replicate]; omega), List.getElem_replicate, List.getElem_replicate]

theorem ps_word {k : Nat} (h : k + 8 ≤ 288) : ProverAsm.Runtime.WordAt (dT G C entK) (BitVec.ofNat 64 0x20090000 + BitVec.ofNat 64 k) 8 0 :=
  ProverAsm.Witness.TranscriptTier.wordAt8 (w := 0) (by
    rw [show LeanVM.Protocol.KeccakHash.wordBytes 0 = List.replicate 8 0 by decide +kernel]
    exact ps_zero h)

/-- **The transcript**: a sponge with no scalar and no grind waiting, an empty proof, no opening. -/
theorem state_at {σ : RtState} : ProverStateAt σ (dT G C entK) (BitVec.ofNat 64 0x20090000) spongeZ [] [] ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩ := by
  have e : ∀ k j, BitVec.ofNat 64 0x20090000 + BitVec.ofNat 64 k + BitVec.ofNat 64 j = BitVec.ofNat 64 0x20090000 + BitVec.ofNat 64 (k + j) := fun k j ↦ add_ofNat_add _ _ _
  have h0 : HoldsAt (dT G C entK) (BitVec.ofNat 64 0x20090000) (List.replicate 240 0) := by
    have := ps_zero (G := G) (C := C) (k := 0) (n := 240) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨⟨_, state_zero, h0⟩, ⟨⟨ps_word (k := 240) (by decide), ?_, ?_, Nat.le_refl _⟩, fun b hb ↦ absurd hb List.not_mem_nil, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩,
    ⟨ps_word (k := 264) (by decide), ?_, ?_, Nat.le_refl _⟩, fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
  · exact (e 240 8).symm ▸ ps_word (by decide)
  · exact (e 240 16).symm ▸ ps_word (by decide)
  · exact (e 264 8).symm ▸ ps_word (by decide)
  · exact (e 264 16).symm ▸ ps_word (by decide)
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(BitVec.ofNat 64 0x20090000, 288)]
    refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    unfold NoWrap
    decide

end

/-! ## A dispatch's memory -/

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {es es' : List Ent}

/-- The dispatch of the pool of two threads. -/
abbrev dispK (C : Label → Nat) : Disp := mleDisp 2 pE wE cellW (scW C) sT.thr

/-- The labels of the objects that a dispatch or a worker's start reads. -/
def readLabels : List Label := roLabels ++ [inTaskTlsIndexLabel, vtLabel, fillConst]

omit [Kraken.Labels] [End] in
theorem fillConst_label : fillConst ∈ proveLabels := by decide +kernel
omit [Kraken.Labels] [End] in
theorem vt_label : vtLabel ∈ proveLabels := by decide +kernel

omit [Kraken.Labels] [End] in
/-- The round constants' label is none of these. -/
theorem rc_apart : (∀ s ∈ busyStatics, s.1 ≠ ProverAsm.Statement.Keccak.rcLabel) ∧ ProverAsm.Statement.Keccak.rcLabel ∉ readLabels := by decide +kernel

/-- **Where the bytes of a dispatch are.** -/
theorem shared_kinds (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64} (h : (dispK C).Shared (scW C).lines (dT G C es) q) :
    Busy q ∨ q = itT ∨ q.toNat < 4744 ∨ ∃ l ∈ readLabels, Win l q := by
  obtain ⟨m1, m2, m3⟩ := dispatch_mem
  have ro : ∀ {q}, ThreadRo q → q.toNat < 4744 ∨ ∃ l ∈ readLabels, Win l q := fun h ↦ (ro_at hF h).imp id fun ⟨l, hl, h⟩ ↦ ⟨l, List.mem_append_left _ hl, h⟩
  have it : ∀ {q}, InRange (dispK C).it 1 q → q = itT := fun h ↦ by
    rw [ProverX64V3Clmul.Mle.FillTab.mleDisp_it] at h
    exact byte_one h
  rcases h with (⟨-, h | h⟩ | h | ⟨i, -, h⟩) | (h | h | h) | h | ⟨i, hi, h⟩ | h | h | h | ⟨-, h⟩
  · exact .inl (reads_busy hF hT hD (.inl h))
  · exact .inl (late_busy hF hT h)
  · exact .inr (.inl (it h))
  · exact absurd h (no_line (i := i))
  · rcases h with h | h | h
    · exact .inl (.inr (.inr (static_win hF m1 (Nat.lt_of_lt_of_le h (by decide)))))
    · exact .inl (.inr (.inr (static_win hF m2 (Nat.lt_of_lt_of_le h (by decide)))))
    · exact .inl (.inr (.inr (static_win hF m3 h)))
  · exact .inr (.inl (it h))
  · exact .inl (reads_busy hF hT hD (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, win_of0 hF (tls_label inTask_index) (n := 16) (by decide) h⟩))
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT i] at h
    exact .inl (word_busy hT hi scratch_mem h)
  · exact .inr (.inr (.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), win_of hF vt_label (by decide) h⟩))
  · exact .inr (.inr (.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), win_of0 hF fillConst_label (by decide) h⟩))
  · exact .inl (worker_busy hF hT hD h)
  · exact .inr (.inr (ro h))

/-- None of them is the call's. -/
theorem area_shared (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64} (ha : Area q) : ¬ (dispK C).Shared (scW C).lines (dT G C es) q := fun h ↦ by
  rcases shared_kinds hF hT hD h with h | rfl | h | ⟨l, -, h⟩
  · exact busy_area (fun _ h ↦ (win_low hF h).2) h ha
  · have := it_at hT
    unfold Area at ha
    omega
  · unfold Area at ha
    omega
  · have := win_low hF h
    unfold Area at ha
    omega

/-- None is in the window of a label that is none of theirs. -/
theorem win_shared (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {l : Label} (hl : (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ readLabels) {q : BitVec 64} (hw : Win l q) :
    ¬ (dispK C).Shared (scW C).lines (dT G C es) q := fun h ↦ by
  have hq := win_low hF hw
  rcases shared_kinds hF hT hD h with h | rfl | h | ⟨l', hl', h⟩
  · exact busy_win hl.1 hw hq.2 h
  · have := it_at hT
    omega
  · omega
  · exact hl.2 (win_one hw h ▸ hl')

/-- The memory of a dispatch for the model's own state. -/
theorem disp_model (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : DispAt (dispK C) sT (scW C).lines (dT G C es) ∧ (dispK C).There sT (scW C).lines (dT G C es) := by
  have h := TwoState.fillTab_pre_two (S := 1024) (Sc := 160) (G := G) hF hT (by decide) (Nat.le_refl _) (by decide)
  have ht := h.there (Nat.le_refl 2)
  refine ⟨h.disp.of_kept (fun q hq ↦ dT_some hD ?_) fun q hq ↦ ?_, ⟨ht.itE, pool_readyT hF hT hD, start_ready hF hT hD, ht.itRo, ht.cellRo, ht.constRo⟩⟩
  · refine Nat.lt_of_not_le fun hl ↦ ?_
    have hq : ((dT G C esM).get? q).isSome := hq
    rw [dT_none data_mle hl] at hq
    exact absurd hq (by decide)
  · have ha : ¬ Area q := fun ha ↦ area_shared hF hT data_mle ha hq
    exact (dT_heap hD ha).trans (dT_heap data_mle ha).symm

/-! ## The library that owns the hole -/

/-- **The runtime's state**: the two-thread state, which also owns the hole (`Runtime.unmapped`). -/
def sK : RtState := sT.addOwn InHole

omit [Kraken.Labels] [End] in
theorem own_kinds {q : BitVec 64} (h : sK.own q) : (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∨ 2 ^ 62 ≤ q.toNat := h.imp (fun h ↦ (own_at h).1) fun h ↦ h.1

theorem none_hole (hD : Data es) : NoneOf InHole (dT G C es) := fun q hq ↦ dT_none hD (by have : 2 ^ 62 ≤ q.toNat := hq.1; omega)

/-- **The pool is ready**, with two threads. -/
theorem ready_two (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : PoolReady sK 2 pE wE cellW (scW C) (dT G C es) :=
  ProverAsm.Runtime.PoolReady.of_agree_lines (pool_readyT hF hT hD) ⟨rfl, rfl⟩ ((rtAt hF hD).2.1.addOwn (none_hole hD)) (fun i hi q hq ↦ (((disp_model hF hT hD).1.tls i hi).2.2.2.2.2.1 q hq).1) (fun _ _ _ ↦ rfl)
    (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0)) (fun _ hb _ ↦ hb) (fun q _ h ↦ h.imp_right fun h ↦ by rw [none_hole hD q h]; rfl) (fun _ hb ↦ .inl hb) fun _ _ ↦ rfl

/-- **The memory of a dispatch**, whatever the call's data are. -/
theorem disp_two (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) : DispAt (dispK C) sK (scW C).lines (dT G C es) ∧ (dispK C).There sK (scW C).lines (dT G C es) := by
  obtain ⟨h, ht⟩ := disp_model (G := G) hF hT hD
  have hU := none_hole (G := G) (C := C) hD
  exact ⟨h.of_agree (fun _ _ ↦ rfl) (fun q hq ho ↦ ho.elim (h.own q hq).1 (hU.absurd (h.mapped q hq))) (fun i hi ↦ (h.tls i hi).2.1) ⟨rfl, rfl⟩
    (fun i hi q hq ↦ have hx := (h.tls i hi).2.2.2.2.2.1 q hq; ⟨hx.1, fun ho ↦ ho.elim hx.2.1 (hU.absurd hx.1)⟩) fun _ hb ↦ .inl hb, ⟨ht.itE, ready_two hF hT hD, ht.start, ht.itRo, ht.cellRo, ht.constRo⟩⟩

/-- **What a dispatch writes is off what the image fixes.** -/
theorem fixed_write (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ (dispK C).W (scW C).lines (dT G C es) q := fun h ↦ by
  obtain ⟨hlt, hst⟩ := fixed_off hF hr hq
  rcases h with ⟨-, h | h⟩ | h | ⟨i, -, h⟩
  · have := pool_at hD h
    omega
  · rcases late_at hT (show LateMem σ2 2 tbE q from h) with h | ⟨l, hl, h⟩
    · omega
    · exact hst _ (start_statics l hl) h
  · rw [ProverX64V3Clmul.Mle.FillTab.mleDisp_it] at h
    obtain rfl := byte_one h
    have : 0x30000000 ≤ ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat := (it_at hT).1
    omega
  · exact absurd h (no_line (i := i))

end

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.witness_at
#guard_axioms ProverAsm.Witness.KeccakTwo.output_at
#guard_axioms ProverAsm.Witness.KeccakTwo.column_at
#guard_axioms ProverAsm.Witness.KeccakTwo.disp_two
