module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Templates

/-!
# What the cofactor loop reads of its template

`T91 half` (`RunGroup/Templates.lean`) at the words and registers that the cofactor loop reads, and what `T92 half` keeps of it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

/-- A word of the frame at `b91`. -/
theorem t91_frame {half i : Nat} (hi : i < 788) : (⟨0, 8 * i, 8, frame91 half i⟩ : Write) ∈ (T91 half).words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem t91_e' : ∀ half < 2, ∀ x < 4, x ≠ 2 → ∀ q < 16, ∀ j < 4,
    frame91 half (468 + 64 * x + 4 * q + j) = .var (boxVar (16640 + 512 * half + 1024 * x + 32 * q + 8 * j)) := by
  decide +kernel

/-- The group's values on the stack at `b91`: `e[x][q]` at `RSP + 3744 + 512 x + 32 q`. -/
theorem t91_e : ∀ half < 2, ∀ x < 4, x ≠ 2 → ∀ q < 16, ∀ j < 4,
    (⟨0, 3744 + 512 * x + 32 * q + 8 * j, 8,
      .var (boxVar (16640 + 512 * half + 1024 * x + 32 * q + 8 * j))⟩ : Write) ∈ (T91 half).words := by
  intro half hh x hx h2 q hq j hj
  have h := t91_frame (half := half) (i := 468 + 64 * x + 4 * q + j) (by omega)
  rwa [t91_e' half hh x hx h2 q hq j hj, show 8 * (468 + 64 * x + 4 * q + j) = 3744 + 512 * x + 32 * q + 8 * j by omega] at h

/-- The frame's word of lane `j` of word `k` of weight `x`, but for the two words that are in YMM12 and YMM14. -/
def t91wOk (half x k j : Nat) : Bool :=
  (x == 0 && (k == 0 || k == 2)) || (8 * ((3360 + wOff x k) / 8 + j) == 3360 + wOff x k + 8 * j && (decide ((3360 + wOff x k) / 8 + j < 788) &&
    frame91 half ((3360 + wOff x k) / 8 + j) == .var (stackVar (3360 + wOff x k + 8 * j))))

theorem t91_w' : ∀ half < 2, ∀ x < 4, ∀ k < 3, ∀ j < 4, t91wOk half x k j = true := by
  decide +kernel

/-- The weights' stack words at `b91`. -/
theorem t91_w {half : Nat} (hh : half < 2) {x k : Nat} (hx : x < 4) (hk : k < 3)
    (h0 : (x, k) ≠ (0, 0)) (h2 : (x, k) ≠ (0, 2)) {j : Nat} (hj : j < 4) :
    (⟨0, 3360 + wOff x k + 8 * j, 8, .var (stackVar (3360 + wOff x k + 8 * j))⟩ : Write) ∈
      (T91 half).words := by
  have hw := t91_w' half hh x hx k hk j hj
  simp only [t91wOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨e, hi, hv⟩
  · exact absurd rfl h0
  · exact absurd rfl h2
  have h := t91_frame (half := half) hi
  rwa [hv, e] at h

/-- YMM12 and YMM14 at `b91`: words `0` and `2` of `w[0]`. -/
theorem t91_v : ∀ half < 2,
    vlookup .mm12 (T91 half).vregs = some ((List.range 4).map fun j ↦ .var (stackVar (2848 + 8 * j))) ∧
    vlookup .mm14 (T91 half).vregs = some ((List.range 4).map fun j ↦ .var (stackVar (2816 + 8 * j))) := by
  decide +kernel

theorem t91_rax : ∀ half < 2, (T91 half).regs.lookup .rax = some (.lit (2 ^ 64 - 512)) := by
  decide +kernel

/-- Every value of the frame at the cofactor loop is closed. -/
theorem frame91_closed : ∀ half < 2, (List.range 788).all (fun i ↦ closedB (frame91 half i)) = true := by
  decide +kernel

theorem t91_words {half : Nat} (hh : half < 2) : ∀ w ∈ (T91 half).words, closedB w.v = true ∧ w.n ≤ 8 ∧ wordIn w = true := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hi
      exact ⟨List.all_eq_true.mp (frame91_closed half hh) i hi, Nat.le_refl _, by simp [wordIn]; omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hi
      exact ⟨rfl, Nat.le_refl _, by simp [wordIn]; omega⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨t, ht, j, hj, rfl⟩ := hw
    exact ⟨rfl, (by decide : 4 ≤ 8), by simp [wordIn]; omega⟩

theorem t91_regs : ∀ half < 2,
    (∀ p ∈ (T91 half).regs, (T91 half).regs.lookup p.1 = some p.2 ∧ closedB p.2 = true) ∧
    (∀ p ∈ (T91 half).vregs, vlookup p.1 (T91 half).vregs = some p.2 ∧ p.2.all closedB = true) := by
  decide +kernel

/-- What `T92` keeps of `T91`: registers and vector registers as looked up, closed; closed words
inside their regions, outside the cofactors. -/
theorem t91_keep : ∀ half < 2,
    (∀ p ∈ (T91 half).regs, (T91 half).regs.lookup p.1 = some p.2 ∧ closedB p.2 = true) ∧
    (∀ w ∈ (T91 half).words, closedB w.v = true ∧ w.n ≤ 8 ∧ wordIn w = true) ∧
    (∀ p ∈ (T91 half).vregs, vlookup p.1 (T91 half).vregs = some p.2 ∧ p.2.all closedB = true) :=
  fun half hh ↦ ⟨(t91_regs half hh).1, t91_words hh, (t91_regs half hh).2⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip
