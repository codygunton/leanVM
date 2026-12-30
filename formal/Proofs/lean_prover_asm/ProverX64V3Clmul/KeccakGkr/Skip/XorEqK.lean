module

public import ProverX64V3Clmul.KeccakGkr.Skip.XorEq
import ProverAsm.Heavy

/-!
# `xeq` in a form that the kernel evaluates

`xeqTerm f` calls `xeq f` at the same depth, so `xeq` is compiled by well-founded recursion, which the kernel does not
reduce there (measured: the evaluation stops at `xeq`). `xeqK` is the same comparison by recursion on the depth alone: the comparison of two terms takes
the comparison of their operands as an argument (`termK`). `xeqK_eq`: the two are equal, so a check on `xeqK` gives the
fact on `xeq`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `xeqTerm`, the operands compared by `p`. -/
def termK (p : Sym → Sym → Bool) : Sym → Sym → Bool
  | .bin .clmul .W64 a b, .bin .clmul .W64 c d => (p a c && p b d) || (p a d && p b c)
  | .bin .clmulhi .W64 a b, .bin .clmulhi .W64 c d => (p a c && p b d) || (p a d && p b c)
  | x, y => x == y

/-- `xeq`, by recursion on the depth. -/
def xeqK : Nat → Sym → Sym → Bool
  | 0, a, b => a == b
  | f + 1, a, b => a == b || matchTerms (termK (xeqK f)) (xorTerms a) (xorTerms b)

end

public section

theorem termK_xeq (f : Nat) : termK (xeq f) = xeqTerm f := by
  funext x y
  unfold termK xeqTerm
  split
  · rfl
  · rfl
  · split <;> simp_all
    all_goals
      rename_i h
      exact absurd rfl (h _ _ _ _ rfl rfl rfl)

/-- **`xeqK` is `xeq`.** -/
theorem xeqK_eq : ∀ f, xeqK f = xeq f
  | 0 => by
    funext a b
    simp only [xeqK, xeq]
  | f + 1 => by
    funext a b
    simp only [xeqK, xeq, xeqK_eq f, termK_xeq]

/-- **Values that `xeqK` relates are equal.** -/
theorem xeqK_sound [Kraken.Labels] {env : Env} {f : Nat} {a b : Sym} (h : xeqK f a b = true) : a.eval env = b.eval env :=
  xeq_sound f a b (xeqK_eq f ▸ h)

/-- `xeq` relates a value to itself. -/
theorem xeq_refl (f : Nat) (a : Sym) : xeq f a a = true := by
  cases f <;> simp [xeq]

end

#guard_axioms xeqK_eq
#guard_axioms xeqK_sound

end ProverX64V3Clmul.KeccakGkr.Skip
