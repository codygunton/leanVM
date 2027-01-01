module

public import ProverX64V3Clmul.Whir.BasisTerms.Contract
public import ProverAsm.Model.OrchA.Open
public import ProverAsm.Model.RingSwitch.EqSplit
public import ProverAsm.Model.Witness.Columns.Placed

/-!
# `Terms::lift`'s blocks: the rings' windows are whole blocks

`RingJ.Shape` asks that a ring's window starts and ends at a multiple of `1024` elements. This follows from the layout:

- `q_keccak` has `2^(h + 6)` words, `h` the log-height of the Keccak table, and `h` is at least `9` (`tableLogFloors`): at least `2^15` words (`qkeccak_log`).
- `stackOffsets` lays the blocks out largest first, so `q_keccak` starts at a multiple of its size (`qkeccak_aligned`).
- The stack has at least `2^16` words and `64` lanes: a lane block has at least `2^10` elements (`lane_vars`).

`ringJ_shape`: so each ring that the model builds has the shape that the code needs.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open ProverAsm.Model ProverAsm.Model.Witness LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Model.Orch ProverAsm.Model.OrchA ProverAsm.Model.Witness.Columns
open ProverAsm.Model.Whir.StackOpen ProverAsm.Model.RingSwitch

public section

/-! ## The layout -/

private theorem offsets_dvd (size : Nat → Nat) (le : Nat → Nat → Bool) (hle : ∀ a b, le a b = true → size b ≤ size a) :
    ∀ (order : List Nat) (acc : List Nat × Nat), order.Pairwise (fun a b ↦ le a b = true) → (∀ i, 2 ^ size i ∣ acc.1.getD i 0) → (∀ k ∈ order, 2 ^ size k ∣ acc.2) →
      ∀ i, 2 ^ size i ∣ (order.foldl (fun (acc : List Nat × Nat) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ size i)) acc).1.getD i 0
  | [], _, _, h1, _ => h1
  | k :: order, acc, hp, h1, h2 => by
    rw [List.foldl_cons]
    obtain ⟨hk, hp⟩ := List.pairwise_cons.mp hp
    refine offsets_dvd size le hle order _ hp (fun i ↦ ?_) fun k' hk' ↦ dvd_add (h2 k' (List.mem_cons_of_mem _ hk')) (Nat.pow_dvd_pow 2 (hle k k' (hk k' hk')))
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    split
    · rename_i hki
      subst hki
      split
      · exact h2 _ List.mem_cons_self
      · exact dvd_zero _
    · rw [← List.getD_eq_getElem?_getD]; exact h1 i

/-- **Each block starts at a multiple of its size.** -/
theorem stackOffsets_dvd (sizes : List Nat) (i : Nat) : 2 ^ sizes.getD i 0 ∣ (stackOffsets sizes).1.getD i 0 := by
  have h0 (i : Nat) : (List.replicate sizes.length 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  refine offsets_dvd (fun i ↦ sizes.getD i 0)
    (fun i j ↦ decide (sizes.getD j 0 < sizes.getD i 0) || (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))) (fun a b h ↦ ?_) _ _
    (List.pairwise_mergeSort (fun a b c h1 h2 ↦ ?_) (fun a b ↦ ?_) _) (fun i ↦ by rw [h0]; exact dvd_zero _) (fun _ _ ↦ dvd_zero _) i
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega

variable {bytecode : List K} {logMemory : Nat} {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}

private theorem qkeccak_placement (h : buildLayout bytecode logMemory rows = some L) :
    L.placement qkeccak = ⟨L.tableLogHeights.getD opKeccak 0 + 6, offOf (columnKappas L.logMemory L.logBytecode L.tableLogHeights) qkeccak⟩ := by
  have h5 : keccakSlot 5 = none := keccakSlot_framework (by unfold globalColumnCount; omega)
  have hv : 5 ∉ keccakVirtualColumns := by decide +kernel
  simp only [LeanVM.Protocol.Verifier.Layout.placement, (buildLayout_placements h).1, Columns.placementsOf_getD, columnKappas_length, qkeccak, placementOf, h5, hv]
  rfl

/-- **`q_keccak` has at least `2^15` words.** -/
theorem qkeccak_log (h : buildLayout bytecode logMemory rows = some L) : 15 ≤ (L.placement qkeccak).variableCount := by
  rw [qkeccak_placement h]
  suffices 9 ≤ L.tableLogHeights.getD opKeccak 0 by show 15 ≤ _ + 6; omega
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      cases h
      have hl : rows.length = 6 := hc.2.2.2.2.2
      match rows, hl with
      | [_, _, _, _, _, r], _ => exact le_max_right _ _
    · cases h

/-- **`q_keccak` starts at a multiple of its size.** -/
theorem qkeccak_aligned (h : buildLayout bytecode logMemory rows = some L) : 2 ^ (L.placement qkeccak).variableCount ∣ (L.placement qkeccak).index := by
  rw [qkeccak_placement h]
  set ks := columnKappas L.logMemory L.logBytecode L.tableLogHeights with hks
  have hm : qkeccak ∈ blockColsOf ks :=
    (mem_blockColsOf ks).2 ⟨by rw [hks, columnKappas_length]; decide, keccakSlot_framework (by unfold globalColumnCount qkeccak; omega), by decide +kernel⟩
  have hi := List.idxOf_lt_length_of_mem hm
  have := stackOffsets_dvd ((blockColsOf ks).map (ks.getD · 0)) ((blockColsOf ks).idxOf qkeccak)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi] at this
  exact this

/-- **A lane block has at least `2^10` elements.** -/
theorem lane_vars (h : buildLayout bytecode logMemory rows = some L) : 10 ≤ L.stackLog - Whir.initialFold := by
  have : 16 ≤ L.stackLog := minLogStack_le_of_buildLayout h
  show 10 ≤ L.stackLog - 6
  omega

/-! ## A ring of the model -/

/-- **The model's ring has the shape that the code needs**: for a ring whose point has at least ten coordinates, in lane blocks of at least `2^10` elements. -/
theorem ringJ_shape {T : Terms} {a : Array E} {logN nC offset i : Nat} {w : RingWeight} (hlv : 10 ≤ T.laneVars) (hp : 10 ≤ w.point.length)
    (hal : 2 ^ w.point.length ∣ offset) (ha : nC + degreeE * i + degreeE ≤ a.size) :
    (ringJ T a splitNLo (ringOf logN T.laneVars T.lowVars nC offset w i)).Shape (2 ^ T.laneVars) := by
  set v := min w.point.length T.laneVars with hv
  have hv10 : 10 ≤ v := le_min hp hlv
  have h1024 : (1024 : Nat) ∣ 2 ^ v := Nat.pow_dvd_pow 2 hv10
  have hvl : 2 ^ v ∣ 2 ^ T.laneVars := Nat.pow_dvd_pow 2 (min_le_right _ _)
  have hoff : 2 ^ v ∣ offset % 2 ^ T.laneVars := (Nat.dvd_mod_iff hvl).2 ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans hal)
  have hsp : 5 ≤ splitNLo v := by unfold splitNLo clampNat; split <;> [omega; split <;> omega]
  have hle := splitNLo_le v
  have hpl : (w.point.take v).length = v := by rw [List.length_take]; omega
  have hlo : (ringJ T a splitNLo (ringOf logN T.laneVars T.lowVars nC offset w i)).lo.length = 2 ^ splitNLo v := by
    show (LeanVM.Prover.eqTable ((w.point.take v).take (splitNLo v))).toList.length = _
    rw [Array.length_toList, RingSwitch.size_eqTable, List.length_take, hpl, min_eq_left hle]
  have hhi : (ringJ T a splitNLo (ringOf logN T.laneVars T.lowVars nC offset w i)).hi.length = 2 ^ (v - splitNLo v) := by
    show (LeanVM.Prover.eqTable ((w.point.take v).drop (splitNLo v))).toList.length = _
    rw [Array.length_toList, RingSwitch.size_eqTable, List.length_drop, hpl]
  refine ⟨h1024.trans hoff, h1024, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show offset % 2 ^ T.laneVars + 2 ^ v ≤ 2 ^ T.laneVars
    obtain ⟨c, hc⟩ := hoff
    obtain ⟨d, hd⟩ := hvl
    have hlt := Nat.mod_lt offset (Nat.two_pow_pos T.laneVars)
    rw [hc, hd] at hlt ⊢
    have : c < d := Nat.lt_of_mul_lt_mul_left hlt
    calc 2 ^ v * c + 2 ^ v = 2 ^ v * (c + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2 ^ v * d := Nat.mul_le_mul_left _ this
  · rw [hlo, hhi, ← pow_add, Nat.add_sub_cancel' hle]; rfl
  · rw [hlo]; exact Nat.pow_dvd_pow 2 hsp
  · rw [hlo]; exact Nat.two_pow_pos _
  · rw [hlo]; exact (le_total (splitNLo v) 10).imp (Nat.pow_dvd_pow 2) (Nat.pow_dvd_pow 2)
  · show (a.extract (nC + degreeE * i) (nC + degreeE * i + 192)).size = 192
    have : degreeE = 192 := rfl
    rw [Array.size_extract]; omega

#guard_axioms qkeccak_log
#guard_axioms qkeccak_aligned
#guard_axioms lane_vars
#guard_axioms ringJ_shape

end

end ProverX64V3Clmul.Whir.BasisTerms
