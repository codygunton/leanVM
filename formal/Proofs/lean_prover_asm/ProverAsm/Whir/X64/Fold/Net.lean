module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# Lanes of products reduced and added

The fold kernels reduce the coefficients of a product as `vertical::products_into` does
(`ProverAsm.Bus.X64.ProductsInto.Kernel`), and add to each result a limb `x` of another element, in one XOR of all the
parts, in an order of the compiler's. `sumOk` compares a lane with `x + red lo hi` by the leaves of its XOR.

- `sameXor`: two values with the same XOR leaves in any order (`sameXor_eval`).
- `redA`: `x + red lo hi` as a value (`redA_eval`); `addOk`: a stage's lanes are such sums; `add_val` their value.
-/

namespace ProverAsm.Whir.X64.Fold

open ProverAsm.Field.Lanes ProverAsm.Bus.X64.ProductsInto.Kernel
open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters

@[expose] public section

/-- The two values are XORs of the same leaves. -/
def sameXor (a b : Sym) : Bool := (ops a).isPerm (ops b)

/-- A lane reduced, plus `x`: the shifted part's XOR in the order `s`. -/
def redA (s : Bool) (x lo : Sym) (his : List Sym) (j : Nat) : Sym :=
  xo x (xo (xo (xo lo (shufLaneSym tabV4 (his.map shr60) j))
    (.bin .shl .W64 (xo' s (.bin .add .W64 (vlaneAt his j) (vlaneAt his j)) (vlaneAt his j)) (.lit 3)))
      (zS (vlaneAt his j)))

/-- The check of a stage's sums: lane `e.1` of `t` is `add e.1` plus the reduction of `e`'s words. -/
def addOk (t : Nat → Option Sym) (add : Nat → Sym) (l : List (Nat × Nat × List Sym × Nat)) : Bool :=
  l.all fun e => match t e.1 with
    | some v => sameXor v (redA false (add e.1) (.var e.2.1) e.2.2.1 e.2.2.2) ||
        sameXor v (redA true (add e.1) (.var e.2.1) e.2.2.1 e.2.2.2)
    | none => false

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem xs_perm {l l' : List Sym} (h : l.Perm l') : xs env l = xs env l' := by
  induction h with
  | nil => rfl
  | @cons a l l' _ ih => rw [← List.singleton_append, ← List.singleton_append (l := l'), xs_append, xs_append, ih]
  | swap a b l =>
    rw [show b :: a :: l = [b] ++ ([a] ++ l) from rfl, show a :: b :: l = [a] ++ ([b] ++ l) from rfl, xs_append,
      xs_append, xs_append, xs_append]
    ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

/-- **Two XORs of the same leaves** have the same value. -/
theorem sameXor_eval {a b : Sym} (h : sameXor a b = true) : a.eval env = b.eval env := by
  rw [ops_eval a, ops_eval b]
  exact xs_perm (List.isPerm_iff.mp h)

/-- **A reduced lane plus `x`.** -/
theorem redA_eval (s : Bool) (x lo : Sym) {his : List Sym} (hl : his.length = 4) {j : Nat} (hj : j < 4) :
    (redA s x lo his j).eval env = x.eval env ^^^ red (lo.eval env) ((vlaneAt his j).eval env) := by
  have h := redS_eval (env := env) (false, false, false) lo hl hj
  rw [← h]
  cases s <;> simp only [redA, redS, xo', xo, zS, Sym.eval, xor64, Bool.false_eq_true, ite_false, ite_true]
  rw [BitVec.xor_comm ((vlaneAt his j).eval env)]

omit [Kraken.Labels] in
theorem addOk_mem {t : Nat → Option Sym} {add : Nat → Sym} {l : List (Nat × Nat × List Sym × Nat)}
    (h : addOk t add l = true) {e : Nat × Nat × List Sym × Nat} (he : e ∈ l) :
    ∃ s T, t e.1 = some T ∧ sameXor T (redA s (add e.1) (.var e.2.1) e.2.2.1 e.2.2.2) = true := by
  have := List.all_eq_true.mp h e he
  split at this
  · rename_i v hv
    rcases Bool.or_eq_true _ _ ▸ this with h | h
    · exact ⟨false, v, hv, h⟩
    · exact ⟨true, v, hv, h⟩
  · cases this

/-- **The sums' lanes**: lane `i` of coefficient `m` of half `h` is `add` plus limb `m` of the product of lane
`4 h + i`. -/
theorem add_val {st : Stage} {X Y : Fin 8 → E} {gq : Nat → BitVec 64} (hq : QF st X Y gq) {envQ : Env}
    (hvars : envQ.vars = gq) {out : Nat → Option Sym} {add : Nat → Sym} (hred : addOk out add (redsSt st) = true)
    {e : Nat × Nat × Nat × Nat × Nat} (he : e ∈ st) {i : Nat} (hi : i < 4) :
    ∃ T, out (e.1 + i) = some T ∧
      T.eval envQ = (add (e.1 + i)).eval envQ ^^^ lwk e.2.1 (pr X Y (4 * e.2.2.1 + i)) := by
  obtain ⟨g, m, h, x, y⟩ := e
  have hmem : (g + i, [x, y, x + 2, y + 2].getD i 0,
      ([.var (x + 1), .var (y + 1), .var (x + 3), .var (y + 3)] : List Sym), i) ∈ redsSt st := by
    simp only [redsSt, List.mem_flatMap]
    exact ⟨_, he, by simp only [redsOf, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩⟩
  obtain ⟨s, T, hT, hs⟩ := addOk_mem hred hmem
  refine ⟨T, hT, ?_⟩
  rw [sameXor_eval hs, redA_eval s _ _ (by rfl) hi]
  have hX : (x, m, h, false) ∈ vecsOf st := by
    simp only [vecsOf, List.mem_flatMap]; exact ⟨_, he, by simp⟩
  have hY : (y, m, h, true) ∈ vecsOf st := by
    simp only [vecsOf, List.mem_flatMap]; exact ⟨_, he, by simp⟩
  match i, hi with
  | 0, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hX 0 (by decide)
  | 1, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hY 0 (by decide)
  | 2, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hX 1 (by decide)
  | 3, _ => simpa [vlaneAt, Sym.eval, hvars] using hq _ hY 1 (by decide)

end

end

end ProverAsm.Whir.X64.Fold
