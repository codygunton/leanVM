module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public import ProverX64V3Clmul.KeccakGkr.Skip.CutCmd
public meta import ProverX64V3Clmul.KeccakGkr.Skip.CutCmd

/-!
# `run_group`'s prologue, walked

The walk of `b90` from `T90 half` to the cofactor loop, its template `T91 half` a literal, and what
the cofactor loop reads from it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

set_option Elab.async false

cut_lit T91g0 := chainEndT (T90 0) b90Offset [.at]

cut_lit T91g1 := chainEndT (T90 1) b90Offset [.at]

@[expose] public section

/-- The template at the cofactor loop, group `half`. -/
def T91 (half : Nat) : CutT := if half = 0 then T91g0 else T91g1

/-- The template after the cofactor loop. -/
def T92 (half : Nat) : CutT := afterCof half (T91 half)

end

public section

theorem plan_steps' : plan.all (fun s ↦ s == .at ||
    (List.range 2).any fun t ↦ (List.range 4).any fun j ↦ s == jmpStep t j) = true := by
  heavy_decide

/-- The plan's steps: walks to cuts, and jumps through the tables' entries. -/
theorem plan_steps : ∀ s ∈ plan, s = .at ∨ ∃ t < 2, ∃ j < 4, s = jmpStep t j := by
  intro s hs
  have h := List.all_eq_true.mp plan_steps' s hs
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨t, ht, j, hj, h⟩
  · exact .inl h
  · exact .inr ⟨t, ht, j, hj, h⟩

theorem chain91 : ∀ half < 2, chainRG (T90 half) b90Offset [.at] = some (T91 half, b91Offset) := by
  heavy_decide

/-- The group's values on the stack at `b91`: `e[x][q]` at `RSP + 3744 + 512 x + 32 q`. -/
theorem t91_e : ∀ half < 2, ∀ x < 4, x ≠ 2 → ∀ q < 16, ∀ j < 4,
    (⟨0, 3744 + 512 * x + 32 * q + 8 * j, 8,
      .var (boxVar (16640 + 512 * half + 1024 * x + 32 * q + 8 * j))⟩ : Write) ∈ (T91 half).words := by
  simp only [← List.elem_iff]
  heavy_decide

/-- The weights' stack words at `b91`, as a check. -/
def t91wOk (half : Nat) : Bool :=
  (List.range 4).all fun x ↦ (List.range 3).all fun k ↦ (List.range 4).all fun j ↦
    (x == 0 && (k == 0 || k == 2)) ||
      (T91 half).words.elem ⟨0, 3360 + wOff x k + 8 * j, 8, .var (stackVar (3360 + wOff x k + 8 * j))⟩

theorem t91_w' : t91wOk 0 = true ∧ t91wOk 1 = true := by
  heavy_decide

/-- The weights' stack words at `b91`. -/
theorem t91_w {half : Nat} (hh : half < 2) {x k : Nat} (hx : x < 4) (hk : k < 3)
    (h0 : (x, k) ≠ (0, 0)) (h2 : (x, k) ≠ (0, 2)) {j : Nat} (hj : j < 4) :
    (⟨0, 3360 + wOff x k + 8 * j, 8, .var (stackVar (3360 + wOff x k + 8 * j))⟩ : Write) ∈
      (T91 half).words := by
  have hw : t91wOk half = true := by
    interval_cases half
    exacts [t91_w'.1, t91_w'.2]
  simp only [t91wOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hw
  rcases hw x hx k hk j hj with h | h
  · rcases h with ⟨rfl, rfl | rfl⟩ <;> simp at h0 h2
  · exact List.elem_iff.mp h

/-- YMM12 and YMM14 at `b91`: words `0` and `2` of `w[0]`. -/
theorem t91_v : ∀ half < 2,
    vlookup .mm12 (T91 half).vregs = some ((List.range 4).map fun j ↦ .var (stackVar (2848 + 8 * j))) ∧
    vlookup .mm14 (T91 half).vregs = some ((List.range 4).map fun j ↦ .var (stackVar (2816 + 8 * j))) := by
  heavy_decide

theorem t91_rax : ∀ half < 2, (T91 half).regs.lookup .rax = some (.lit (2 ^ 64 - 512)) := by
  heavy_decide

/-- What `T92` keeps of `T91`: registers and vector registers as looked up, closed; closed words
inside their regions, outside the cofactors. -/
theorem t91_keep : ∀ half < 2,
    (∀ p ∈ (T91 half).regs, (T91 half).regs.lookup p.1 = some p.2 ∧ closedB p.2 = true) ∧
    (∀ w ∈ (T91 half).words, closedB w.v = true ∧ w.n ≤ 8 ∧ wordIn w = true) ∧
    (∀ p ∈ (T91 half).vregs, vlookup p.1 (T91 half).vregs = some p.2 ∧ p.2.all closedB = true) := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Skip
