module

public import ProverX64V3Clmul.Shim.ProgramOf
import ProverAsm.Heavy

/-!
# When areas can spell an input

`Spelled x` asks for areas that spell `x`. **`spelled_of_program`** makes them for each input that has a program with its content (`ProgramOf`), if

- each hint's fields are below `2 ^ 32` (`smallHint`) and the hints' `pc`s ascend;
- the counts of the hints, of the sizes of the frames that a call selects, and of the names of the hints' streams are below their bounds (`HintsCount`);
- the witness streams are not too many or too long (`StreamsCount`).

These are bounds on numbers alone: no record and no area is left in them.
-/

namespace ProverX64V3Clmul.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.Exec
open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-- The fields that a hint's record holds as words below `2 ^ 32`. -/
def hintWords : Hint → List Nat
  | .frameAddress a => [a]
  | .allocFrames a b c _ d => [a, b, c, d]
  | .alloc a b | .allocDyn a b | .cellAddress a b | .inverse a b => [a, b]
  | .allocArm a b sizes => a :: b :: sizes.length :: sizes
  | .witnessStack _ a b => [a, b]
  | .witnessHeap _ a b c => [a, b, c]
  | .log2Ceil d a b c => bitsDestWords d ++ [a, b, c]
  | .bitDecompose a d b | .bitDecomposeExp a d b => a :: bitsDestWords d ++ [b]
  | .digitDecomposeExp a d b c e f s => a :: bitsDestWords d ++ [b, c, e, f] ++ s.toList
  | .windowsExp a d b c e f => a :: bitsDestWords d ++ [b, c, e, f]
  | .fieldLimbs a b c => [a, b, c]

/-- The stream that a hint names. -/
def hintNames : Hint → List String
  | .witnessStack s _ _ | .witnessHeap s _ _ _ => [s]
  | _ => []

/-- Each field of the hint is below `2 ^ 32`. -/
def smallHint (h : Hint) : Bool := (hintWords h).all (Nat.blt · (2 ^ 32))

/-- **The counts of a table of hints**: its hints, its frame sizes, its names and their bytes. -/
structure HintsCount (hs : List (Nat × List Hint)) : Prop where
  hints : (hintList hs).length < 2 ^ 32
  sizes : ((hintList hs).flatMap (hintArmSizes ·.2)).length < 2 ^ 32
  names : ((hintList hs).flatMap (hintNames ·.2)).length ≤ 2 ^ 31
  bytes : (nameBytes ((hintList hs).flatMap (hintNames ·.2))).length ≤ 2 ^ 31

/-- **The counts of the witness streams**: the streams, their names' bytes, all entries and all values. -/
structure StreamsCount (ss : List (String × List (List E))) : Prop where
  streams : ss.length < 2 ^ 31
  bytes : (nameBytes (ss.map (·.1))).length < 2 ^ 31
  entries : (ss.flatMap (·.2.map List.length)).length < 2 ^ 32
  values : (ss.flatMap (·.2.flatten)).length < 2 ^ 32

end

theorem forall₂_exists {α β : Type} {r : α → β → Prop} : ∀ {bs : List β}, (∀ b ∈ bs, ∃ a, r a b) → ∃ as : List α, List.Forall₂ r as bs
  | [], _ => ⟨[], .nil⟩
  | b :: bs, h => by
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨as, has⟩ := forall₂_exists (bs := bs) fun b hb ↦ h b (by simp [hb])
    exact ⟨a :: as, .cons ha has⟩

theorem off_word {n : Nat} (h : n < 2 ^ 28) : OffWord n (g ^ n : K) := ⟨by omega, rfl⟩

/-- An instruction that fits has a record. -/
theorem opRec_exists {op : ProverAsm.Model.Execute.Op} (h : op.Fits) : ∃ rec, OpRec rec op.toIsa := by
  cases op with
  | xor a b c => exact ⟨_, a, b, c, off_word h.1, off_word h.2.1, off_word h.2.2, rfl⟩
  | mul a b c => exact ⟨_, a, b, c, off_word h.1, off_word h.2.1, off_word h.2.2, rfl⟩
  | set o k => exact ⟨_, o, off_word h, rfl⟩
  | deref a b c mode => exact ⟨_, a, b, c, off_word h.1, off_word h.2.1, off_word h.2.2, rfl⟩
  | jump a b c => exact ⟨_, a, b, c, off_word h.1, off_word h.2.1, off_word h.2.2, rfl⟩
  | keccak m t b8 c o y f =>
    obtain ⟨hm, ht, hb8, hc, ho, hy0, hy1⟩ := h
    refine ⟨_, fun j ↦ m[j], t, b8, c, o, fun j ↦ y[j], fun j ↦ ?_, off_word (by omega), off_word hb8, off_word (by omega), off_word ho, fun j ↦ ?_, rfl⟩
    · have := off_word (hm j)
      match j with
      | 0 => exact this
      | 1 => exact this
      | 2 => exact this
      | 3 => exact this
    · match j with
      | 0 => exact off_word (show y[0] < 2 ^ 28 by omega)
      | 1 => exact off_word (show y[1] < 2 ^ 28 by omega)

theorem hintRec_of {N : List String} {pc : Nat} {h : Hint} {p : List Nat} (hp : HintFields N p h) (hl : p.length ≤ 9) (hs : ∀ v ∈ p, v < 2 ^ 32) : ∃ rec, HintRec N rec pc h :=
  ⟨_, p, hp, hl, fun _ hj ↦ .inr (hs _ (List.getElem_mem hj)), rfl⟩

/-- A hint with small fields has a record, over names that have its stream. -/
theorem hintRec_exists {N : List String} (hN : N.length < 2 ^ 32) {pc : Nat} {h : Hint} (hs : smallHint h = true) (hn : ∀ s ∈ hintNames h, s ∈ N) : ∃ rec, HintRec N rec pc h := by
  have hs : ∀ v ∈ hintWords h, v < 2 ^ 32 := fun v hv ↦ Nat.le_of_ble_eq_true (List.all_eq_true.1 hs v hv)
  cases h with
  | allocFrames a b c k d =>
    simp only [hintWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
    refine ⟨_, [a, b, c, k.lane.toNat, d], rfl, by simp, fun j hj ↦ ?_, rfl⟩
    match j, hj with
    | 0, _ => exact .inr hs.1
    | 1, _ => exact .inr hs.2.1
    | 2, _ => exact .inr hs.2.2.1
    | 3, _ => exact .inl rfl
    | 4, _ => exact .inr hs.2.2.2
  | witnessStack s a b =>
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hn s (by simp [hintNames]))
    refine hintRec_of (p := [i, a, b]) ⟨i, by rw [List.getElem?_eq_getElem hi, he], rfl⟩ (by simp) fun v hv ↦ ?_
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · exact hs v hv
  | witnessHeap s a b c =>
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hn s (by simp [hintNames]))
    refine hintRec_of (p := [i, a, b, c]) ⟨i, by rw [List.getElem?_eq_getElem hi, he], rfl⟩ (by simp) fun v hv ↦ ?_
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · exact hs v hv
  | allocArm a b sizes => exact hintRec_of (p := [a, b, sizes.length]) rfl (by simp) fun v hv ↦ hs v (by simp only [hintWords, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto)
  | frameAddress a => exact hintRec_of (p := [a]) rfl (by simp) hs
  | alloc a b => exact hintRec_of (p := [a, b]) rfl (by simp) hs
  | allocDyn a b => exact hintRec_of (p := [a, b]) rfl (by simp) hs
  | cellAddress a b => exact hintRec_of (p := [a, b]) rfl (by simp) hs
  | inverse a b => exact hintRec_of (p := [a, b]) rfl (by simp) hs
  | fieldLimbs a b c => exact hintRec_of (p := [a, b, c]) rfl (by simp) hs
  | log2Ceil d a b c => cases d <;> exact hintRec_of rfl (by simp [bitsDestWords]) hs
  | bitDecompose a d b => cases d <;> exact hintRec_of rfl (by simp [bitsDestWords]) hs
  | bitDecomposeExp a d b => cases d <;> exact hintRec_of rfl (by simp [bitsDestWords]) hs
  | windowsExp a d b c e f => cases d <;> exact hintRec_of rfl (by simp [bitsDestWords]) hs
  | digitDecomposeExp a d b c e f s =>
    cases d <;> cases s <;> exact hintRec_of rfl (by simp [bitsDestWords]) fun v hv ↦ by
      simp only [hintWords, bitsDestWords, Option.toList, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs hv
      omega

theorem hintList_sub {hs hs' : List (Nat × List Hint)} (h : hs'.Sublist hs) : (hintList hs').Sublist (hintList hs) := h.flatMap _

theorem flatMap_len {α β : Type} {f : α → List β} {l l' : List α} (h : l'.Sublist l) : (l'.flatMap f).length ≤ (l.flatMap f).length := (h.flatMap f).length_le

public section

/-- **Areas can spell an input that has a program with its content**, within these bounds. -/
theorem spelled_of_program {x : Input} {p : ProverAsm.Model.Shim.Program} (hv : ValidInput x) (hP : ProgramOf x p) (hf : x.adv.mainFrame < 2 ^ 32) (hpc : (x.adv.hints.map (·.1)).Pairwise (· < ·))
    (hsm : ∀ e ∈ x.adv.hints, ∀ h ∈ e.2, smallHint h = true) (hc : HintsCount x.adv.hints) (hs : StreamsCount x.adv.streams) : Spelled x := by
  have hsub : (x.adv.hints.filter (!·.2.isEmpty)).Sublist x.adv.hints := List.filter_sublist
  have hl := hintList_sub hsub
  have hmem : ∀ q ∈ hintList (x.adv.hints.filter (!·.2.isEmpty)), smallHint q.2 = true := fun q hq ↦ by
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.1 (hl.mem hq)
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hq
    exact hsm e he h hh
  let N := (hintList x.adv.hints).flatMap (hintNames ·.2) ++ x.adv.streams.map (·.1)
  have hN : N.length < 2 ^ 32 := by
    have := hc.names
    have := hs.streams
    simp only [N, List.length_append, List.length_map]
    omega
  have hB : (nameBytes N).length < 2 ^ 32 := by
    have h1 := hc.bytes
    have h2 := hs.bytes
    simp only [N, nameBytes, List.flatMap_append, List.length_append] at h1 h2 ⊢
    omega
  obtain ⟨I, hI⟩ := forall₂_exists (r := OpRec) (bs := (List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions) fun i hi ↦ by
    rw [← hP.prog] at hi
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hi
    exact opRec_exists (hP.fits op hop)
  obtain ⟨H, hH⟩ := forall₂_exists (r := fun rec (e : Nat × Hint) ↦ HintRec N rec e.1 e.2) (bs := hintList (x.adv.hints.filter (!·.2.isEmpty))) fun q hq ↦
    hintRec_exists hN (hmem q hq) fun s hs ↦ List.mem_append_left _ (List.mem_flatMap.2 ⟨q, hl.mem hq, hs⟩)
  obtain ⟨S, hS⟩ := forall₂_exists (r := fun (r : Nat × Nat) (s : String × List (List E)) ↦ N[r.1]? = some s.1 ∧ r.2 = s.2.length) (bs := x.adv.streams) fun s hs ↦ by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (show s.1 ∈ N from List.mem_append_right _ (List.mem_map_of_mem hs))
    exact ⟨(i, s.2.length), by rw [List.getElem?_eq_getElem hi, he], rfl⟩
  refine ⟨hf, ⟨I, H, (hintList (x.adv.hints.filter (!·.2.isEmpty))).flatMap (hintArmSizes ·.2), N, S, x.adv.streams.flatMap (·.2.map List.length), x.adv.streams.flatMap (·.2.flatten)⟩,
    ⟨allPairs_iff_forall₂.2 hI, ⟨_, .refl _, (hpc.sublist (hsub.map _)), allPairs_iff_forall₂.2 hH, rfl⟩, fun s hs ↦ ?_, allPairs_iff_forall₂.2 hS, rfl, rfl⟩,
    ?_, ?_, Nat.lt_of_le_of_lt (flatMap_len hl) hc.sizes, hB, hN, ?_, hs.entries, hs.values⟩
  · obtain ⟨q, hq, hs⟩ := List.mem_flatMap.1 hs
    have h := hmem q hq
    cases hh : q.2 <;> rw [hh] at hs h <;> simp only [hintArmSizes, List.not_mem_nil] at hs
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h s (by simp [hintWords, hs]))
  · show I.length < _
    rw [hI.length_eq, List.length_map, List.length_finRange]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hv.1) (by decide)
  · show H.length < _
    rw [hH.length_eq]
    exact Nat.lt_of_le_of_lt hl.length_le hc.hints
  · show S.length < _
    rw [hS.length_eq]
    exact Nat.lt_trans hs.streams (by decide)

end

end ProverX64V3Clmul.Shim

#guard_axioms ProverX64V3Clmul.Shim.spelled_of_program
