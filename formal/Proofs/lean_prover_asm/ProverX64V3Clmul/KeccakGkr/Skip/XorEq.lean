module

public import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public import ProverAsm.Field.Clmul

/-!
# Symbolic values equal up to the order of XORs

The executor's values and the model's symbolic copies (`SymModel`) are sums (XORs) of carry-less
products, taken in different orders. `xeq f a b` compares them as such: the XOR's terms of each
(`xorTerms`, zeros dropped) matched one to one (`matchTerms`), two terms equal when they are the same
value or the low (or high) words of carry-less products of equal operands, in either order; `f`
bounds the depth. `xeq_sound`: such values are equal in every environment.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The terms of a value's XOR: `x ^ y` split, `0` dropped. -/
def xorTerms : Sym → List Sym
  | .bin op w a b => if op = .xor ∧ w = .W64 then xorTerms a ++ xorTerms b else [.bin op w a b]
  | .lit n => if n = 0 then [] else [.lit n]
  | s => [s]

/-- `ys` without a first term that `q` accepts. -/
def removeBy (q : Sym → Bool) : List Sym → Option (List Sym)
  | [] => none
  | y :: ys => if q y then some ys else (removeBy q ys).map (y :: ·)

/-- The terms `xs` and `ys` matched one to one by `p`. -/
def matchTerms (p : Sym → Sym → Bool) : List Sym → List Sym → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => match removeBy (p x) ys with
    | some ys' => matchTerms p xs ys'
    | none => false

mutual

/-- **Values equal up to the order of XORs** and of carry-less products' operands, `f` the depth. -/
def xeq : Nat → Sym → Sym → Bool
  | 0, a, b => a == b
  | f + 1, a, b => a == b || matchTerms (xeqTerm f) (xorTerms a) (xorTerms b)

/-- Two terms of a XOR equal: the same value, or carry-less products of equal operands. -/
def xeqTerm : Nat → Sym → Sym → Bool
  | f, .bin .clmul .W64 a b, .bin .clmul .W64 c d =>
    (xeq f a c && xeq f b d) || (xeq f a d && xeq f b c)
  | f, .bin .clmulhi .W64 a b, .bin .clmulhi .W64 c d =>
    (xeq f a c && xeq f b d) || (xeq f a d && xeq f b c)
  | _, x, y => x == y

end

end

public section

/-- The XOR of a list of words. -/
def xorL : List (BitVec 64) → BitVec 64
  | [] => 0
  | x :: xs => x ^^^ xorL xs

theorem xorL_append (xs ys : List (BitVec 64)) : xorL (xs ++ ys) = xorL xs ^^^ xorL ys := by
  induction xs with
  | nil => simp [xorL]
  | cons x xs ih => simp only [List.cons_append, xorL, ih, BitVec.xor_assoc]

theorem xorL_perm {xs ys : List (BitVec 64)} (h : xs.Perm ys) : xorL xs = xorL ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorL, ih]
  | swap x y l => simp only [xorL]; rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2


theorem removeBy_spec {q : Sym → Bool} : ∀ {ys ys' : List Sym}, removeBy q ys = some ys' →
    ∃ y, q y = true ∧ ys.Perm (y :: ys')
  | [], _, h => by cases h
  | y :: ys, ys', h => by
    unfold removeBy at h
    split at h
    · rename_i hq
      cases h
      exact ⟨y, hq, .refl _⟩
    · obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨y', hq, hp⟩ := removeBy_spec hz
      exact ⟨y', hq, (hp.cons y).trans (.swap y' y zs)⟩

variable [Kraken.Labels] {env : Env}

theorem eval_xorTerms : ∀ s : Sym, s.eval env = xorL ((xorTerms s).map (·.eval env))
  | .bin op w a b => by
    by_cases h : op = .xor ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := h
      rw [xorTerms, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩), List.map_append, xorL_append, ← eval_xorTerms a,
        ← eval_xorTerms b]
      rfl
    · simp [xorTerms, h, xorL]
  | .lit n => by by_cases h : n = 0 <;> simp [xorTerms, h, xorL, Sym.eval]
  | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _
  | .un _ _ _ | .tern _ _ _ _ _ | .ite _ _ _ => by simp [xorTerms, xorL]

theorem matchTerms_sound {p : Sym → Sym → Bool} (hp : ∀ x y, p x y = true → x.eval env = y.eval env) :
    ∀ {xs ys : List Sym}, matchTerms p xs ys = true →
      xorL (xs.map (·.eval env)) = xorL (ys.map (·.eval env))
  | [], ys, h => by
    simp only [matchTerms, List.isEmpty_iff] at h
    subst h
    rfl
  | x :: xs, ys, h => by
    unfold matchTerms at h
    split at h
    · rename_i ys' hr
      obtain ⟨y, hq, hperm⟩ := removeBy_spec hr
      rw [xorL_perm (hperm.map _), List.map_cons, List.map_cons, xorL, xorL, hp x y hq,
        matchTerms_sound hp h]
    · cases h

omit [Kraken.Labels] in
theorem apply_clmul_comm (x y : BitVec 64) :
    BinOp.apply .clmul .W64 x y = BinOp.apply .clmul .W64 y x := by
  rw [apply_clmul, apply_clmul, ProverAsm.Field.clmul_comm]

omit [Kraken.Labels] in
theorem apply_clmulhi_comm (x y : BitVec 64) :
    BinOp.apply .clmulhi .W64 x y = BinOp.apply .clmulhi .W64 y x := by
  rw [apply_clmulhi, apply_clmulhi, ProverAsm.Field.clmul_comm]

/-- **Values `xeq` relates are equal.** -/
theorem xeq_sound : ∀ (f : Nat) (a b : Sym), xeq f a b = true → a.eval env = b.eval env
  | 0, a, b, h => by
    simp only [xeq, beq_iff_eq] at h
    rw [h]
  | f + 1, a, b, h => by
    simp only [xeq, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h]
    · rw [eval_xorTerms a, eval_xorTerms b]
      refine matchTerms_sound (fun x y hxy ↦ ?_) h
      exact xeqTerm_sound f x y hxy
where
  xeqTerm_sound : ∀ (f : Nat) (x y : Sym), xeqTerm f x y = true → x.eval env = y.eval env
    | f, x, y, h => by
      unfold xeqTerm at h
      split at h
      · rename_i a b c d
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Sym.eval, xeq_sound f _ _ h1, xeq_sound f _ _ h2]
        · simp only [Sym.eval, xeq_sound f _ _ h1, xeq_sound f _ _ h2]
          exact apply_clmul_comm _ _
      · rename_i a b c d
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Sym.eval, xeq_sound f _ _ h1, xeq_sound f _ _ h2]
        · simp only [Sym.eval, xeq_sound f _ _ h1, xeq_sound f _ _ h2]
          exact apply_clmulhi_comm _ _
      · simp only [beq_iff_eq] at h
        rw [h]

end

end ProverX64V3Clmul.KeccakGkr.Skip
