module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Body
import ProverAsm.Heavy

/-!
# What the staging's templates hold, and what its walks carry (x86-64)

- `Carried`: a word that no walk of the staging writes, but for the packs and the row's weights on the stack. `carry_mono`: so each walk carries it.
- `mem_frame_var`, `mem_lits`: the words of a standard template (`stdT`), and `std_low`: their values have low variables.
- `startOk_std`: a standard template holds the frame's words a task keeps and the weights' headers.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- What the way to a slice group's first body writes. -/
def wrH : List (Nat × Nat × Nat) :=
  [8, 64, 96, 128, 160, 256, 288, 352, 496, 504, 512, 520, 3752, 3768, 3776, 3784, 3792, 3800, 3808, 3816, 3824].map fun o ↦ (0, o, 8)

/-- What the way from the last body to `run_group` writes: the slot base and the row's weights. -/
def wrL : List (Nat × Nat × Nat) := [(0, 8, 8), (0, 2720, 960)]

/-- All that the staging of a slice group writes. -/
def wrA : List (Nat × Nat × Nat) := wrN ++ (wrH ++ (wrL ++ (wrF ++ [(1, 16640, 5120)])))

/-- **A word that the staging of a slice group carries.** -/
def Carried (w : Write) : Prop := lowB w.v = true ∧ carryB wrA w = true

/-- The weights' headers, as the box has them. -/
def hdrL : List Write :=
  (List.range 12).map fun u ↦ ⟨1, 30016 + 8 * u, 8, if u < 9 ∧ u % 3 = 1 then .ptr (2 + u / 3) 0 else if u < 9 ∧ u % 3 = 2 then .lit 1600 else .var (4540 + u)⟩

/-- The weights of slice group `(r, zs)`'s row. -/
def rowW (r zs : Nat) : List Write :=
  (List.range 5).flatMap fun x ↦ (List.range 3).flatMap fun c ↦ (List.range 4).map fun j ↦ ⟨2 + c, 8 * (posOf r zs x + j), 8, .var (wVar c (posOf r zs x + j))⟩

/-- A constant of the frame that a template adds: the slot base, the group flag or a counter. -/
def LitOk (w : Write) : Prop := w.r = 0 ∧ lowB w.v = true ∧ ((8 ≤ w.off ∧ w.off + w.n ≤ 16) ∨ (28 ≤ w.off ∧ w.off + w.n ≤ 29) ∨ (496 ≤ w.off ∧ w.off + w.n ≤ 528))

end

public section

/-! ## Carried words -/

/-- Fewer places to be apart from. -/
theorem carry_mono {wr wr' : List (ℕ × ℕ × ℕ)} (h : ∀ t ∈ wr, ∃ u ∈ wr', t.1 = u.1 ∧ u.2.1 ≤ t.2.1 ∧ t.2.1 + t.2.2 ≤ u.2.1 + u.2.2) {w : Write} (hc : carryB wr' w = true) : carryB wr w = true := by
  simp only [carryB, Bool.and_eq_true] at hc ⊢
  refine ⟨hc.1, List.all_eq_true.mpr fun t ht ↦ ?_⟩
  obtain ⟨u, hu, h1, h2, h3⟩ := h t ht
  have h' := List.all_eq_true.mp hc.2 u hu
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h' ⊢
  omega

theorem carry_sub {wr wr' : List (ℕ × ℕ × ℕ)} (h : ∀ t ∈ wr, t ∈ wr') {w : Write} (hc : carryB wr' w = true) : carryB wr w = true :=
  carry_mono (fun t ht ↦ ⟨t, h t ht, rfl, Nat.le_refl _, Nat.le_refl _⟩) hc

theorem Carried.next {w : Write} (h : Carried w) : carryB wrN w = true := carry_sub (fun _ ht ↦ List.mem_append_left _ ht) h.2
theorem Carried.head {w : Write} (h : Carried w) : carryB wrH w = true := carry_sub (fun _ ht ↦ List.mem_append_right _ (List.mem_append_left _ ht)) h.2
theorem Carried.last {w : Write} (h : Carried w) : carryB wrL w = true := carry_sub (fun _ ht ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht))) h.2

theorem Carried.store {w : Write} (h : Carried w) {x s : ℕ} (hx : x < 5) (hs : s < 4) : carryB (wrS x s) w = true := by
  refine carry_mono (fun t ht ↦ ?_) h.2
  rcases List.mem_append.mp (show t ∈ wrF ++ (List.range 32).map fun q ↦ (1, packOff x q s, 8) from ht) with ht | ht
  · exact ⟨t, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ht))), rfl, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hq
    refine ⟨(1, 16640, 5120), List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))), rfl, ?_, ?_⟩ <;>
      simp only [packOff] <;> omega

/-! ## The words of a standard template -/

variable {regs : List (Reg64 × Sym)} {lits : List Write}

theorem mem_lits {w : Write} (h : w ∈ lits ∨ w ∈ (⟨0, 528, 8, .ptr 5 0⟩ : Write) :: maskWords) : w ∈ (stdT regs lits).words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_mergeSort.mpr (List.mem_append_right _ (List.mem_mergeSort.mpr (List.mem_append.mpr h))))))

theorem mem_box {w : Write} (h : w ∈ boxWords) : w ∈ (stdT regs lits).words := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem mem_weight {w : Write} (h : w ∈ weightWords) : w ∈ (stdT regs lits).words := List.mem_append_left _ (List.mem_append_right _ h)
theorem mem_const {w : Write} (h : w ∈ constWords) : w ∈ (stdT regs lits).words := List.mem_append_right _ h

/-- A word of the frame that no constant covers is its variable. -/
theorem mem_frame_var (hl : ∀ w ∈ lits, LitOk w) {i : ℕ} (h : i = 2 ∨ (30 ≤ i ∧ i < 62) ∨ (67 ≤ i ∧ i < 460) ∨ (468 ≤ i ∧ i < 788)) : (⟨0, 8 * i, 8, .var i⟩ : Write) ∈ (stdT regs lits).words := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_mergeSort.mpr (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩)))))
  rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
  rw [Bool.not_eq_true, List.any_eq_false]
  intro w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases List.mem_append.mp (List.mem_mergeSort.mp hw) with hw | hw
  · have := (hl w hw).2.2
    omega
  · rcases List.mem_cons.mp hw with rfl | hw
    · simp only
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_range] at hj
      simp only
      omega

/-- The values of a standard template have low variables. -/
theorem std_low (hl : ∀ w ∈ lits, LitOk w) : ∀ w ∈ (stdT regs lits).words, lowB w.v = true := by
  intro w hw
  simp only [stdT, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · simp only [frameWords, List.mem_mergeSort, List.mem_append, List.mem_filterMap, List.mem_range] at hw
    rcases hw with ⟨j, hj, hjw⟩ | hw
    · split at hjw
      · cases hjw
      · cases hjw
        simp only [lowB, decide_eq_true_eq]
        omega
    · rcases List.mem_append.mp (List.mem_mergeSort.mp hw) with hw | hw
      · exact (hl w hw).2.1
      · rcases List.mem_cons.mp hw with rfl | hw
        · rfl
        · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp maskC_ok w (List.mem_append_left _ hw))).1).1
  · simp only [boxWords, List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    split_ifs
    · rfl
    · rfl
    · simp only [lowB, decide_eq_true_eq]
      omega
  · simp only [weightWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨c, hc, t, ht, rfl⟩ := hw
    exact decide_eq_true (by unfold wVar; omega)
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp maskC_ok w (List.mem_append_right _ hw))).1).1

theorem hdrL_sub : ∀ w ∈ hdrL, w ∈ boxWords := by decide +kernel

theorem hdrL_hdrW : ∀ w ∈ hdrL, w ∈ hdrW (stdT regs lits) := fun w hw ↦ List.mem_filter.mpr ⟨mem_box (hdrL_sub w hw), by
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw
  simp⟩

/-- **A standard template holds what a task keeps.** -/
theorem startOk_std (hl : ∀ w ∈ lits, LitOk w) : StartOk (stdT regs lits) := by
  have hk : ∀ w ∈ (stdT regs lits).words, w.r = 0 → w.n = 8 → w.off ∈ kwOffs → w ∈ keepW (stdT regs lits) := fun w hw h1 h2 h3 ↦
    List.mem_filter.mpr ⟨hw, by simp [h1, h2, h3]⟩
  refine ⟨fun o ho ↦ ?_, fun u hu ↦ ?_⟩
  · have hc : ∀ o ∈ kwOffs, (o % 8 = 0 ∧ (o / 8 = 2 ∨ (30 ≤ o / 8 ∧ o / 8 < 62) ∨ (67 ≤ o / 8 ∧ o / 8 < 460) ∨ (468 ≤ o / 8 ∧ o / 8 < 788))) ∨
        ∃ w ∈ (⟨0, 528, 8, .ptr 5 0⟩ : Write) :: maskWords, w.off = o ∧ w.n = 8 ∧ w.r = 0 := by decide +kernel
    rcases hc o ho with ⟨h8, hi⟩ | ⟨w, hw, rfl, hn, hr⟩
    · have hm := mem_frame_var (regs := regs) hl hi
      rw [show 8 * (o / 8) = o by omega] at hm
      exact ⟨_, hm, rfl, rfl, rfl, rfl, hk _ hm rfl rfl ho⟩
    · have hm := mem_lits (regs := regs) (lits := lits) (.inr hw)
      exact ⟨w, hm, hr, rfl, hn, lowB_closed _ (std_low hl w hm), hk w hm hr hn ho⟩
  · have hw : (⟨1, 30016 + 8 * u, 8, if u < 9 ∧ u % 3 = 1 then .ptr (2 + u / 3) 0 else if u < 9 ∧ u % 3 = 2 then .lit 1600 else .var (4540 + u)⟩ : Write) ∈ hdrL :=
      List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
    have hm := mem_box (regs := regs) (lits := lits) (hdrL_sub _ hw)
    exact ⟨_, hm, rfl, rfl, rfl, lowB_closed _ (std_low hl _ hm), List.mem_filter.mpr ⟨hm, by simp⟩⟩

/-- The frame's words a task keeps are carried. -/
theorem keepW_carried (hl : ∀ w ∈ lits, LitOk w) : ∀ w ∈ keepW (stdT regs lits), w ∈ (stdT regs lits).words ∧ Carried w := by
  intro w hw
  obtain ⟨hw, h⟩ := List.mem_filter.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  have hlow := std_low hl w hw
  refine ⟨hw, hlow, ?_⟩
  obtain ⟨r, o, n, v⟩ := w
  obtain ⟨⟨rfl, rfl⟩, ho⟩ := h
  exact carryB_key hlow ((show ∀ o ∈ kwOffs, carryB wrA ⟨0, o, 8, .lit 0⟩ = true by decide +kernel) o ho)

/-- The weights' headers are carried. -/
theorem hdrW_carried (hl : ∀ w ∈ lits, LitOk w) : ∀ w ∈ hdrW (stdT regs lits), w ∈ (stdT regs lits).words ∧ Carried w := by
  intro w hw
  obtain ⟨hw, h⟩ := List.mem_filter.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hlow := std_low hl w hw
  refine ⟨hw, hlow, ?_⟩
  -- a word of the box, by its place
  have hbox : w ∈ boxWords := by
    simp only [stdT, List.mem_append] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · simp only [frameWords, List.mem_mergeSort, List.mem_append, List.mem_filterMap, List.mem_range] at hw
      rcases hw with ⟨j, -, hjw⟩ | hw
      · split at hjw
        · cases hjw
        · cases hjw
          exact absurd h.1 (by simp)
      · rcases List.mem_append.mp (List.mem_mergeSort.mp hw) with hw | hw
        · exact absurd ((hl w hw).1.symm.trans h.1) (by decide)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact absurd h.1 (by simp)
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
            exact absurd h.1 (by simp)
    · exact hw
    · simp only [weightWords, List.mem_flatMap, List.mem_map, List.mem_range] at hw
      obtain ⟨c, -, t, -, rfl⟩ := hw
      have := h.1
      simp only at this
      omega
    · have := List.all_eq_true.mp maskC_ok w (List.mem_append_right _ hw)
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact absurd h.1 this.2
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hbox
  rw [List.mem_range] at hj
  have key : ∀ v : Sym, lowB v = true → 30016 ≤ 8 * j → carryB wrA ⟨1, 8 * j, 8, v⟩ = true := fun v hv hj' ↦ by
    obtain ⟨u, hu, rfl⟩ : ∃ u, u < 12 ∧ j = 3752 + u := ⟨j - 3752, by omega, by omega⟩
    exact carryB_key hv ((show ∀ u < 12, carryB wrA ⟨1, 8 * (3752 + u), 8, .lit 0⟩ = true by decide +kernel) u hu)
  split_ifs at h hlow ⊢ <;> exact key _ hlow h.2

/-- The sums are carried. -/
theorem accW_carried : ∀ w ∈ accW, w ∈ (stdT regs lits).words ∧ Carried w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hi
  refine ⟨mem_box (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩), by simp only [lowB, decide_eq_true_eq]; omega, ?_⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · refine carryB_key (by simp only [lowB, decide_eq_true_eq]; omega) ?_
    simp only [carryB, Bool.and_eq_true]
    refine ⟨⟨rfl, ?_⟩, List.all_eq_true.mpr fun t ht ↦ ?_⟩
    · show decide (8 * i + 8 ≤ 30112) = true
      simp only [decide_eq_true_eq]
      omega
    · have h := (show ∀ t ∈ wrA, t.1 = 0 ∨ t = (1, 16640, 5120) by decide +kernel) t ht
      rcases h with h | rfl
      · simp [h]
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega

/-- The row's weights are carried. -/
theorem rowW_carried {r zs : ℕ} (hr : r < 5) (hzs : zs < 16) : ∀ w ∈ rowW r zs, w ∈ (stdT regs lits).words ∧ Carried w := by
  intro w hw
  simp only [rowW, List.mem_flatMap, List.mem_map, List.mem_range] at hw
  obtain ⟨x, hx, c, hc, j, hj, rfl⟩ := hw
  have ht : posOf r zs x + j < 1600 := by unfold posOf; omega
  have hlow : lowB (.var (wVar c (posOf r zs x + j))) = true := decide_eq_true (by unfold wVar; omega)
  refine ⟨mem_weight ?_, hlow, carryB_key hlow ?_⟩
  · simp only [weightWords, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨c, hc, _, ht, rfl⟩
  · generalize posOf r zs x + j = t at ht
    simp only [carryB, Bool.and_eq_true]
    refine ⟨⟨rfl, ?_⟩, List.all_eq_true.mpr fun t' ht' ↦ ?_⟩
    · have : slay.regions[2 + c]?.map (·.2) = some 12800 := by interval_cases c <;> rfl
      cases hR : slay.regions[2 + c]? with
      | none => rw [hR] at this; cases this
      | some p =>
        rw [hR, Option.map_some, Option.some.injEq] at this
        simp only [Option.any_some, decide_eq_true_eq]
        omega
    · have h := (show ∀ t ∈ wrA, t.1 < 2 by decide +kernel) t' ht'
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact .inl (.inl (by omega))

/-- The box's packs, as the template has them. -/
theorem packW_old : ∀ w ∈ packW false, w ∈ (stdT regs lits).words ∧ lowB w.v = true ∧ carryB [(0, 8, 8)] w = true := by
  intro w hw
  simp only [packW, List.mem_flatMap, List.mem_map, List.mem_range, Bool.false_eq_true, ite_false] at hw
  obtain ⟨x, hx, q, hq, s, hs, rfl⟩ := hw
  have hlow : lowB (.var (788 + packOff x q s / 8)) = true := decide_eq_true (by unfold packOff; omega)
  refine ⟨mem_box (List.mem_map.mpr ⟨packOff x q s / 8, List.mem_range.mpr (by unfold packOff; omega), ?_⟩), hlow, carryB_key hlow ?_⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold packOff; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold packOff; omega)),
      show 8 * (packOff x q s / 8) = packOff x q s by unfold packOff; omega]
  · simp only [carryB, Bool.and_eq_true]
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    show decide (packOff x q s + 8 ≤ 30112) = true
    exact decide_eq_true (by unfold packOff; omega)

/-- The row's weights on the stack, as the template has them. -/
theorem stackW_old (hl : ∀ w ∈ lits, LitOk w) {r zs : ℕ} : ∀ w ∈ stackW false r zs, w ∈ (stdT regs lits).words ∧ lowB w.v = true ∧ carryB [(0, 8, 8)] w = true := by
  intro w hw
  simp only [stackW, List.mem_flatMap, List.mem_map, List.mem_range, Bool.false_eq_true, ite_false] at hw
  obtain ⟨x, hx, c, hc, j, hj, rfl⟩ := hw
  obtain ⟨h8, h1, h2, h3⟩ := (show ∀ x < 5, ∀ c < 3, ∀ j < 4, (wStackOff x c + 8 * j) % 8 = 0 ∧ 67 ≤ (wStackOff x c + 8 * j) / 8 ∧ (wStackOff x c + 8 * j) / 8 < 460 ∧
    carryB [(0, 8, 8)] ⟨0, wStackOff x c + 8 * j, 8, .lit 0⟩ = true by decide +kernel) x hx c hc j hj
  have hlow : lowB (.var ((wStackOff x c + 8 * j) / 8)) = true := decide_eq_true (by omega)
  refine ⟨?_, hlow, carryB_key hlow h3⟩
  have := mem_frame_var (regs := regs) hl (i := (wStackOff x c + 8 * j) / 8) (.inr (.inr (.inl ⟨h1, h2⟩)))
  rwa [show 8 * ((wStackOff x c + 8 * j) / 8) = wStackOff x c + 8 * j by omega] at this

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
