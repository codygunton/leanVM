module

public import ProverX64V3Clmul.Whir.Kernels.Fold

/-!
# Words up to the order of XORs, at any depth

`acEq` sees through XORs and operations of two words. `deepEq` also sees through operations of one word, choices and their conditions, and words put together again of their two
dwords (`unj`): so two table lookups are found equal when their indices are the same sums in another order. `storedD` is `stored` with this equality.
-/

namespace ProverX64V3Clmul.Whir.Kernels

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The terms of a XOR, a term that is a word put together of its dwords opened once more. -/
def xTerms (a : Sym) : List Sym := (xAtoms (unj a)).flatMap fun t ↦ xAtoms (unj t)

/-- Conditions with the same shape, their words compared by `eq`. -/
def condEq (eq : Sym → Sym → Bool) : SBool → SBool → Bool
  | .not b, .not b' => condEq eq b b'
  | .and b c, .and b' c' => condEq eq b b' && condEq eq c c'
  | .cmp o w a b, .cmp o' w' a' b' => decide (o = o') && decide (w = w') && eq a a' && eq b b'
  | _, _ => false

/-- Equal, or one operation on operands that `eq` finds equal. -/
def nodeEq (eq : Sym → Sym → Bool) (x y : Sym) : Bool :=
  x == y || match x, y with
    | .bin o w a b, .bin o' w' a' b' => o == o' && decide (w = w') && eq a a' && eq b b'
    | .un o w a, .un o' w' a' => decide (o = o') && decide (w = w') && eq a a'
    | .ite c a b, .ite c' a' b' => condEq eq c c' && eq a a' && eq b b'
    | _, _ => false

/-- **Equal up to the order of XORs below any operation**, to the depth `n`. -/
def deepEq : Nat → Sym → Sym → Bool
  | 0, a, b => a == b
  | n + 1, a, b => permBy (nodeEq (deepEq n)) (xTerms a) (xTerms b)

/-- **The first `n` bytes of region `r` are written**, word `j` with `f j` up to the order of XORs, to the depth `d`. -/
def storedD (d : Nat) (S : SState) (r n : Nat) (f : Nat → Sym) : Bool :=
  (List.range (n / 8)).all fun j ↦ match findWrite r (8 * j) S.mem with
    | some (v, 0) => deepEq d v (f j) && (List.range 8).all fun i ↦ findWrite r (8 * j + i) S.mem == some (v, i)
    | _ => false

end

public section

variable [Kraken.Labels] {env : Env}

theorem xTerms_eval (a : Sym) : xsum env (xTerms a) = a.eval env := by
  have h : ∀ l : List Sym, xsum env (l.flatMap fun t ↦ xAtoms (unj t)) = xsum env l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons t l ih => rw [List.flatMap_cons, xsum_append, xAtoms_eval, unj_eval, ih]; rfl
  rw [xTerms, h, xAtoms_eval, unj_eval]

theorem condEq_eval {eq : Sym → Sym → Bool} (heq : ∀ a b, eq a b = true → a.eval env = b.eval env) :
    ∀ c c' : SBool, condEq eq c c' = true → c.eval env = c'.eval env := by
  intro c c'
  fun_induction condEq eq c c' with
  | case1 b b' ih => intro h; simp only [SBool.eval, ih h]
  | case2 b c b' c' ih1 ih2 => intro h; rw [Bool.and_eq_true] at h; simp only [SBool.eval, ih1 h.1, ih2 h.2]
  | case3 o w a b o' w' a' b' =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
    simp only [SBool.eval, heq _ _ h1, heq _ _ h2]
  | case4 => intro h; cases h

theorem nodeEq_eval {eq : Sym → Sym → Bool} (heq : ∀ a b, eq a b = true → a.eval env = b.eval env) {x y : Sym} (h : nodeEq eq x y = true) :
    x.eval env = y.eval env := by
  unfold nodeEq at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [beq_iff_eq.mp h]
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      simp only [Sym.eval, heq _ _ h1, heq _ _ h2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
      simp only [Sym.eval, heq _ _ h1]
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      simp only [Sym.eval, condEq_eval heq _ _ h0, heq _ _ h1, heq _ _ h2]
    · cases h

/-- **Words that `deepEq` finds equal have one value.** -/
theorem deepEq_eval : ∀ (n : Nat) (a b : Sym), deepEq n a b = true → a.eval env = b.eval env
  | 0, a, b, h => by rw [beq_iff_eq.mp (show (a == b) = true from h)]
  | n + 1, a, b, h => by
    rw [← xTerms_eval a, ← xTerms_eval b]
    exact permBy_sum (fun a b h ↦ nodeEq_eval (deepEq_eval n) h) h

/-- **The bytes of a region that a walk wrote**, their words up to the order of XORs. -/
theorem storedD_get {d : Nat} {S : SState} {m : MachineData} (hm : Match env S m) {r n N : Nat} {f : Nat → Sym} (h : storedD d S r n f = true) {b : BitVec 64}
    (hb : env.regions[r]? = some (b, N)) (hN : n ≤ N) (h8 : 8 ∣ n) {i : Nat} (hi : i < n) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf ((f (i / 8)).eval env) (i % 8)) := by
  have h := List.all_eq_true.mp h (i / 8) (List.mem_range.mpr (by omega))
  rw [hm.mem r b N hb i (by omega)]
  unfold memByte
  split at h
  · rename_i v _
    rw [Bool.and_eq_true] at h
    have e := beq_iff_eq.mp (List.all_eq_true.mp h.2 (i % 8) (List.mem_range.mpr (by omega)))
    rw [Nat.div_add_mod] at e
    rw [e, ← deepEq_eval _ _ _ h.1]
  · cases h

end

end ProverX64V3Clmul.Whir.Kernels
