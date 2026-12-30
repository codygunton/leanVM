module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CofStep
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.PassStates
import ProverAsm.Heavy
import all Init.Data.Repr

/-!
# What `run_group`'s segments keep, and the states' templates (x86-64)

A word that a segment does not write has the same value in the state after it: the premise of `seg_ok` for each step (`keep_…`). The states at the prologue and after the
cofactor loop are read off the templates `T90` and `T92` (`at_S90`, `at_S92`), and the state at the cofactor loop gives `T91` (`at_T91`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul

public section

/-! ## What a step keeps -/

theorem ord_outs : ∀ i < 65, ∀ m < 9, ord i = m → i ∈ outs m := by decide +kernel

theorem ord_lt : ∀ i < 65, ord i < 9 := by decide +kernel

/-- A row of the group is its output's. -/
theorem slot_outOf {h p : Nat} (hh : h < 2) (hp : isSlot h p = true) : outOf h p < 65 ∧ slot h (outOf h p) = p := by
  simp only [isSlot, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  unfold outOf slot
  split <;> split <;> omega

/-- Word `788 + b` is not in the ranges. -/
theorem not_in {rs : List (Nat × Nat)} {i : Nat} (h : inRs rs i = false) {r : Nat × Nat} (hr : r ∈ rs) : ¬ (r.1 ≤ i ∧ i < r.1 + r.2) := fun hi ↦ by
  rw [inRs_iff.mpr (mem_idxs.mpr ⟨r, hr, hi⟩)] at h
  cases h

theorem keep_block1 {h m b : Nat} (hh : h < 2) (hm : m < 9) (hb : b < 3752) (hn : inRs (wr1 h m) (788 + b) = false) : block1 h (m + 1) b = block1 h m b := by
  unfold block1
  split
  · have e : (isSlot h (b / 16) && decide (b / 4 % 4 < 3) && decide (ord (outOf h (b / 16)) < m + 1)) =
        (isSlot h (b / 16) && decide (b / 4 % 4 < 3) && decide (ord (outOf h (b / 16)) < m)) := by
      by_cases hs : isSlot h (b / 16) = true
      · by_cases hk : b / 4 % 4 < 3
        · obtain ⟨h1, h2⟩ := slot_outOf hh hs
          have hne : ord (outOf h (b / 16)) ≠ m := fun e ↦ by
            have hr : (788 + 16 * slot h (outOf h (b / 16)), 12) ∈ wr1 h m := by
              refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
              exact List.mem_map.mpr ⟨_, ord_outs _ h1 m hm e, rfl⟩
            have := not_in hn hr
            rw [h2] at this
            dsimp only at this
            omega
          congr 1
          exact decide_eq_decide.mpr (by omega)
        · simp [hk]
      · simp [hs]
    rw [e]
  · split
    · rfl
    · split
      · rfl
      · have hi : (b - 3232) / 8 < 65 := by omega
        have hne : ord ((b - 3232) / 8) ≠ m := fun e ↦ by
          have hr : (4020 + 8 * ((b - 3232) / 8), 8) ∈ wr1 h m := by
            refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
            exact List.mem_map.mpr ⟨_, ord_outs _ hi m hm e, rfl⟩
          have := not_in hn hr
          dsimp only at this
          omega
        have e : (ord ((b - 3232) / 8) < m + 1) = (ord ((b - 3232) / 8) < m) := propext (by omega)
        simp only [e]

theorem keep_block2 {h n b : Nat} (hh : h < 2) (hn : inRs (wr2 h n) (788 + b) = false) : block2 h (n + 1) b = block2 h n b := by
  unfold block2
  have e : (decide (b < 2080) && isSlot h (b / 16) && decide (9 * (b / 4 % 4) + ord (outOf h (b / 16)) < n + 1)) =
      (decide (b < 2080) && isSlot h (b / 16) && decide (9 * (b / 4 % 4) + ord (outOf h (b / 16)) < n)) := by
    by_cases hs : isSlot h (b / 16) = true
    · obtain ⟨h1, h2⟩ := slot_outOf hh hs
      have h9 := ord_lt _ h1
      have hne : 9 * (b / 4 % 4) + ord (outOf h (b / 16)) ≠ n := fun e ↦ by
        have hr : (788 + 16 * slot h (outOf h (b / 16)) + 4 * (n / 9), 4) ∈ wr2 h n := by
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ord_outs _ h1 (n % 9) (Nat.mod_lt _ (by decide)) (by omega), rfl⟩)
        have := not_in hn hr
        rw [h2] at this
        dsimp only at this
        omega
      congr 1
      exact decide_eq_decide.mpr (by omega)
    · simp [hs]
  rw [e]

theorem frame_of90 : ∀ h < 2, (List.range 788).all (fun i ↦ inRs wr90m i || ((S91 h).f i == (S90m h).f i)) = true := by
  decide +kernel

theorem frame_of92 : ∀ h < 2, (List.range 788).all (fun i ↦ inRs wr92 i || (frame1 h i == some (frame91 h i))) = true := by
  decide +kernel

theorem keep_90 {h : Nat} : ∀ i < 4540, inRs ((3, 1) :: mid90) i = false → ∀ v, (S90m h).f i = some v → (S90 h).f i = some v := by
  intro i _ hn v hv
  have h3 := not_in hn List.mem_cons_self
  have h19 := not_in hn (r := (76, 88)) (by simp [mid90])
  have hm : inRs mid90 i = false := by
    simp only [inRs, List.any_cons, Bool.or_eq_false_iff] at hn ⊢
    exact hn.2
  dsimp only at h3 h19
  simp only [S90m] at hv
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [hm]; simp; omega)] at hv
  exact hv

theorem keep_90m {h : Nat} (hh : h < 2) : ∀ i < 4540, inRs wr90m i = false → ∀ v, (S91 h).f i = some v → (S90m h).f i = some v := by
  intro i _ hn v hv
  by_cases hi : i < 788
  · have := List.all_eq_true.mp (frame_of90 h hh) i (List.mem_range.mpr hi)
    rw [hn, Bool.false_or, beq_iff_eq] at this
    rw [← this]
    exact hv
  · simp only [S91] at hv
    rw [ite_eq_right hi] at hv
    have hm : inRs mid90 i = false := by
      simp only [inRs, mid90, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [S90m]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [hm]; simp; omega), ite_eq_right (by omega)]
    exact hv

theorem keep_92 {h : Nat} (hh : h < 2) : ∀ i < 4540, inRs wr92 i = false → ∀ v, (P1 h 0).f i = some v → (S92 h).f i = some v := by
  intro i _ hn v hv
  simp only [P1, f1] at hv
  simp only [S92]
  split at hv
  · next hi =>
    have := List.all_eq_true.mp (frame_of92 h hh) i (List.mem_range.mpr hi)
    rw [hn, Bool.false_or, beq_iff_eq] at this
    rw [ite_eq_left hi, ← this]
    exact hv
  · next hi => rw [ite_eq_right hi]; exact hv

theorem keep_J1 {h m : Nat} : ∀ i < 4540, inRs [(12, 12)] i = false → ∀ v, (J1 h m).f i = some v → (P1 h m).f i = some v := by
  intro i _ hn v hv
  have := not_in hn List.mem_cons_self
  dsimp only at this
  simp only [J1] at hv
  rwa [ite_eq_right (by omega)] at hv

/-- What a step of the first pass keeps, for the words of its state. -/
theorem keep_f1 {h m : Nat} (hh : h < 2) (hm : m < 9) {i : Nat} (hi : i < 4540) (hn : inRs (wr1 h m) i = false) : f1 h (m + 1) i = f1 h m i := by
  unfold f1
  split
  · rfl
  · rw [keep_block1 hh hm (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])]

theorem keep_1 {h m : Nat} (hh : h < 2) (hm : m < 9) : ∀ i < 4540, inRs (wr1 h m) i = false → ∀ v, (if m = 8 then Q1 h else P1 h (m + 1)).f i = some v →
    (P1 h m).f i = some v := by
  intro i hi hn v hv
  have h4 := not_in hn List.mem_cons_self
  dsimp only at h4
  show f1 h m i = some v
  rw [← keep_f1 hh hm hi hn]
  split at hv
  · next e =>
    subst e
    simp only [Q1] at hv
    rwa [ite_eq_right (by omega)] at hv
  · exact hv

theorem keep_1J {h m : Nat} (hh : h < 2) (hm : m < 9) : ∀ i < 4540, inRs (wr1 h m) i = false → ∀ v, (if m = 8 then Q1 h else P1 h (m + 1)).f i = some v →
    (J1 h m).f i = some v := by
  intro i hi hn v hv
  have h4 := not_in hn List.mem_cons_self
  dsimp only at h4
  simp only [J1]
  rw [ite_eq_right (by omega)]
  exact keep_1 hh hm i hi hn v hv

theorem keep_f2 {h n : Nat} (hh : h < 2) {i : Nat} (hi : i < 4540) (hn : inRs (wr2 h n) i = false) : f2 h (n + 1) i = f2 h n i := by
  have h4 := not_in hn List.mem_cons_self
  dsimp only at h4
  unfold f2
  split
  · simp only [frame2, show ¬ i = 4 by omega, ite_false]
  · rw [keep_block2 hh (by rwa [Nat.add_sub_cancel' (by omega)])]

theorem keep_2 {h n : Nat} (hh : h < 2) : ∀ i < 4540, inRs (wr2 h n) i = false → ∀ v, (if n = 35 then S124 h else P2 h (n + 1)).f i = some v →
    (P2 h n).f i = some v := by
  intro i hi hn v hv
  show f2 h n i = some v
  rw [← keep_f2 hh hi hn]
  split at hv
  · next e => subst e; exact hv
  · exact hv

/-! ## The jumps' labels -/

theorem blk_text {n : Nat} {s : Label} (ds : List Char) (h : Nat.toDigits 10 n = ds) (hs : ".LSkipClmulSkipBlockClosure1_" ++ String.ofList ds = s) : blk n = s := by
  unfold blk
  rw [show toString n = n.repr from rfl, Nat.repr_eq_ofList_toDigits, h]
  exact hs

/-- The labels as they are written out. -/
theorem blk_tgt : ∀ t < 2, ∀ j < 4, blk ((jtTargets t).getD j 0) = tgtLabel t j := by
  intro t ht j hj
  interval_cases t <;> interval_cases j
  · exact blk_text ['1', '2', '2'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '2', '1'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '2', '0'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '2', '4'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '4', '2'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '4', '1'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '3', '9'] (by decide +kernel) (by decide +kernel)
  · exact blk_text ['1', '3', '8'] (by decide +kernel) (by decide +kernel)

/-! ## The states' templates -/

/-- The low four bytes of a word, as a word: the same bytes. -/
theorem byteOf_low (x : BitVec 64) {i : Nat} (hi : i < 4) : byteOf (Sym.bytesOf x 0 4) i = byteOf x i := by
  rw [byteOf_mod, byteOf_mod]
  congr 1
  simp only [Sym.bytesOf, BitVec.toNat_ofNat]
  interval_cases i <;> omega

theorem T90_regs : ∀ h < 2, ∀ p ∈ (S90 h).regs, (T90 h).regs.lookup p.1 = some p.2 := by decide +kernel

theorem T92_regs : ∀ h < 2, ∀ p ∈ (S92 h).regs, (T92 h).regs.lookup p.1 = some p.2 := by decide +kernel

/-- The cofactors' values are closed. -/
theorem cof_closed : ∀ h < 2, (List.range 512).all (fun b ↦ closedB (cofSY h (b / 256) (b / 64 % 4) (b / 4 % 16) (laneI b))) = true := by decide +kernel

theorem f_S91 {h i : Nat} (hi : i < 788) : (S91 h).f i = some (frame91 h i) := by simp only [S91, hi, ite_true]

theorem f_S91b {h i : Nat} : (S91 h).f (788 + i) = some (.var (788 + i)) := by simp only [S91, show ¬ 788 + i < 788 by omega, ite_false]

theorem words_T91 {h : Nat} : ∀ w ∈ (T91 h).words, w ∈ wordsOf (S91 h).f (List.range 4540) ++ jtWords := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · refine List.mem_append_left _ ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      have m := wordsOf_mem (is := List.range 4540) (List.mem_range.mpr (by omega)) (f_S91 (h := h) hj)
      rwa [wAt, ite_eq_left hj] at m
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj := List.mem_range.mp hj
      have m := wordsOf_mem (is := List.range 4540) (List.mem_range.mpr (by omega)) (f_S91b (h := h) (i := j))
      rwa [wAt, ite_eq_right (by omega), Nat.add_sub_cancel_left] at m
  · exact List.mem_append_right _ hw

/-- Before the first pass a cofactor's word is the model's. -/
theorem block1_cof {h b : Nat} (h1 : 2720 ≤ b) (h2 : b < 3232) :
    block1 h 0 b = cofSY h ((b - 2720) / 256) ((b - 2720) / 64 % 4) ((b - 2720) / 4 % 16) (laneI b) := by
  unfold block1
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The other words are the variables. -/
theorem block1_var {h b : Nat} (hb : ¬ (2720 ≤ b ∧ b < 3232)) : block1 h 0 b = .var (788 + b) := by
  unfold block1
  simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
  split
  · rfl
  · split
    · rfl
    · rw [ite_eq_right (by omega)]

theorem laneI_sub {b : Nat} (h : 2720 ≤ b) : laneI (b - 2720) = laneI b := Fin.ext (by show (b - 2720) % 4 = b % 4; omega)

theorem block1_closed {h : Nat} (hh : h < 2) (b : Nat) : closedB (block1 h 0 b) = true := by
  by_cases hb : 2720 ≤ b ∧ b < 3232
  · have := List.all_eq_true.mp (cof_closed h hh) (b - 2720) (List.mem_range.mpr (by omega))
    rwa [laneI_sub hb.1, ← block1_cof hb.1 hb.2] at this
  · rw [block1_var hb]
    rfl

section
variable [Kraken.Labels] {V : Nat → BitVec 64} {m : MachineData} {h : Nat}

/-- A state's template from a template that has its registers and its words. -/
theorem AtCut.weaken {T : CutT} {regs : List (Reg64 × Sym)} {ws : List Write} (hA : AtCut lay T V m) (hr : ∀ p ∈ regs, T.regs.lookup p.1 = some p.2)
    (hw : ∀ w ∈ ws, ∀ i < w.n, m.dmem.get? ((lay.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (lay.env m V)) i)) :
    AtCut lay ⟨regs, ws, []⟩ V m :=
  AtCut.of hA.1 (fun p hp ↦ hA.reg (hr p hp)) hw (fun _ hp ↦ nomatch hp) fun _ hq ↦ hA.align hq

theorem at_S90 (hh : h < 2) (hA : AtCut lay (T90 h) V m) : AtSt (S90 h) V m := by
  refine ⟨hA.weaken (T90_regs h hh) fun w hw i hi ↦ ?_, fun i _ v hv ↦ ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, v, hv, rfl⟩ := mem_wordsOf hw
      have hj := List.mem_range.mp hj
      refine hA.word ?_ hi
      simp only [S90, Option.some.injEq] at hv
      subst hv
      simp only [T90, List.mem_append, List.mem_map, List.mem_range]
      unfold wAt
      split
      · next h7 => exact .inl (.inl (.inl ⟨j, h7, by split <;> simp_all [lit16]⟩))
      · refine .inl (.inl (.inr ⟨j - 788, by omega, ?_⟩))
        rw [ite_eq_right (by omega), Nat.add_sub_cancel' (by omega)]
    · simp only [jtWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨t, ht, j, hj, rfl⟩ := hw
      have hmem : (⟨2 + t, 4 * j, 4, .var (jtVar t j)⟩ : Write) ∈ (T90 h).words := by
        interval_cases t <;> simp [T90, jtVar] <;> omega
      have := hA.word hmem hi
      dsimp only at this hi ⊢
      rw [this]
      exact congrArg some (byteOf_low _ hi).symm
  · simp only [S90, Option.some.injEq] at hv
    subst hv
    split <;> rfl

/-- A template with the same registers and other words that hold. -/
theorem AtCut.same {T T' : CutT} (hA : AtCut lay T V m) (hr : T'.regs = T.regs) (hv : T'.vregs = T.vregs) (hw : ∀ w ∈ T'.words, w ∈ T.words) : AtCut lay T' V m := by
  obtain ⟨r, ws, v⟩ := T'
  dsimp only at hr hv hw
  subst hr hv
  exact hA.withWords fun w h i hi ↦ hA.word (hw w h) hi

/-- **At the cofactor loop the machine is at `T91`.** -/
theorem at_T91 (hA : AtSt (S91 h) V m) : AtCut lay (T91 h) V m := AtCut.same hA.1 rfl rfl words_T91

theorem at_S92 (hh : h < 2) (hA : AtCut lay (T92 h) V m) : AtSt (S92 h) V m := by
  refine ⟨hA.weaken (T92_regs h hh) fun w hw i hi ↦ hA.word ?_ hi, fun i hi v hv ↦ ?_⟩
  · simp only [T92, afterCof, List.mem_append, List.mem_filter]
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, v, hv, rfl⟩ := mem_wordsOf hw
      have hj := List.mem_range.mp hj
      simp only [S92] at hv
      unfold wAt
      split at hv
      · next h7 =>
        obtain rfl := Option.some.inj hv
        rw [ite_eq_left h7]
        exact .inl ⟨by simp only [T91, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inl ⟨j, h7, rfl⟩), by simp [inCof]⟩
      · next h7 =>
        obtain rfl := Option.some.inj hv
        rw [ite_eq_right h7]
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h7)
        rw [Nat.add_sub_cancel_left]
        by_cases hc : 2720 ≤ b ∧ b < 3232
        · right
          rw [block1_cof hc.1 hc.2]
          simp only [cofWords, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨(b - 2720) / 256, by omega, (b - 2720) / 64 % 4, by omega, (b - 2720) / 4 % 16, by omega, b % 4, by omega, ?_⟩
          exact congrArg₂ (fun o v ↦ (⟨1, o, 8, v⟩ : Write)) (by omega) (congrArg (cofSY h _ _ _) (Fin.ext (Nat.mod_mod _ _)))
        · left
          rw [block1_var hc]
          refine ⟨by simp only [T91, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨b, by omega, rfl⟩), ?_⟩
          simp only [inCof, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          omega
    · left
      refine ⟨by simp only [T91, List.mem_append]; exact .inr hw, ?_⟩
      simp only [jtWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨t, ht, j, hj, rfl⟩ := hw
      simp only [inCof, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      omega
  · simp only [S92] at hv
    split at hv
    · next h7 =>
      obtain rfl := Option.some.inj hv
      exact List.all_eq_true.mp (frame91_closed h hh) i (List.mem_range.mpr h7)
    · obtain rfl := Option.some.inj hv
      exact block1_closed hh _

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
