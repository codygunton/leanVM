module

public import ProverX64V3Clmul.Whir.Kernels.Fold

/-!
# A whole kernel's words in one walk: the order of XORs, also in a product's reduction

- `spS`: the table's lookup by the top nibble of a word, as `vpshufb` makes it in any of the four lanes.
- `nrm`: a word without the moves of dwords that put it together again.
- `acS`: two words are equal up to the order of XORs, also below such a lookup; `acS_eval`.
- `redS`: the product of two elements, reduced, plus a word, as one term over the words of the two elements; `redS_eval`: its value.
-/

namespace ProverX64V3Clmul.Whir.Project

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red spill tabV4)

@[expose] public section

/-- **The lookup by the top nibble** of `h`. -/
def spS (h : Sym) : Sym := shufLaneSym tabV4 [shr60 h, shr60 h, shr60 h, shr60 h] 0

/-- The first right shift by 60 in a word. -/
def find60 : Sym → Option Sym
  | .bin .shr .W64 h (.lit 60) => some h
  | .bin _ _ a b => match find60 a with
    | some h => some h
    | none => find60 b
  | .un _ _ a => find60 a
  | .ite (.cmp _ _ a _) _ _ => find60 a
  | _ => none

/-- The word whose top nibble is looked up. -/
def spArg (v : Sym) : Option Sym :=
  match find60 v with
  | some h => if v == spS h then some h else none
  | none => none

/-- **Dword moves undone**, also below the other operations and below a lookup. -/
def nrm : Nat → Sym → Sym
  | 0, v => v
  | n + 1, v => match v with
    | .bin .or .W64 (.un .trunc .W32 a) b => unj (.bin .or .W64 (.un .trunc .W32 (nrm n a)) (nrm n b))
    | .bin .or .W64 a b => match spArg (.bin .or .W64 a b) with
      | some h => spS (nrm n h)
      | none => .bin .or .W64 (nrm n a) (nrm n b)
    | .bin o w a b => .bin o w (nrm n a) (nrm n b)
    | .un o w a => .un o w (nrm n a)
    | v => v

/-- Equal; or one operation on operands that `eq` finds equal; or lookups by words that `eq` finds equal. -/
def atomS (eq : Sym → Sym → Bool) (x y : Sym) : Bool :=
  x == y || (match x, y with
    | .bin o w a b, .bin o' w' a' b' => o == o' && decide (w = w') && eq a a' && eq b b'
    | _, _ => false) || (match spArg x, spArg y with
    | some h, some h' => eq h h'
    | _, _ => false)

/-- **Equal up to the order of XORs**, to the depth `n` of nested operations. -/
def acS : Nat → Sym → Sym → Bool
  | 0, a, b => a == b
  | n + 1, a, b => permBy (atomS (acS n)) (xAtoms a) (xAtoms b)

/-- **Limb `l` of the product of the elements `r` and `d`, plus `x`.** -/
def redS (l : Nat) (r d : Nat → Sym) (x : Sym) : Sym := outV (spS (net l ch r d)) (net l cl r d) (net l ch r d) x

end

public section

variable [Kraken.Labels] {env : Env}

theorem spS_eval (h : Sym) : (spS h).eval env = spill (h.eval env >>> 60) := by
  have := sh4_eval (env := env) (h0 := h) (h1 := h) (h2 := h) (h3 := h) (j := 0) (by decide)
  exact this

theorem spArg_eval {v h : Sym} (hv : spArg v = some h) : v.eval env = spill (h.eval env >>> 60) := by
  unfold spArg at hv
  split at hv
  · split at hv
    · rename_i hb
      cases hv
      rw [beq_iff_eq.mp hb, spS_eval]
    · cases hv
  · cases hv

theorem nrm_eval (n : Nat) (v : Sym) : (nrm n v).eval env = v.eval env := by
  fun_induction nrm n v with
  | case1 => rfl
  | case2 n a b iha ihb => rw [unj_eval]; simp only [Sym.eval, iha, ihb]
  | case3 n a b _ h hs ih => rw [spS_eval, ih, spArg_eval hs]
  | case4 n a b _ hs iha ihb => simp only [Sym.eval, iha, ihb]
  | case5 n o w a b _ _ iha ihb => simp only [Sym.eval, iha, ihb]
  | case6 n o w a ih => simp only [Sym.eval, ih]
  | case7 => rfl

theorem atomS_eval {eq : Sym → Sym → Bool} (heq : ∀ a b, eq a b = true → a.eval env = b.eval env) {x y : Sym} (h : atomS eq x y = true) :
    x.eval env = y.eval env := by
  unfold atomS at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact atomEq_eval heq h
  · split at h
    · rename_i h1 h2
      rw [spArg_eval h1, spArg_eval h2, heq _ _ h]
    · cases h

/-- **Words that are equal up to the order of XORs have one value.** -/
theorem acS_eval : ∀ (n : Nat) (a b : Sym), acS n a b = true → a.eval env = b.eval env
  | 0, a, b, h => by rw [beq_iff_eq.mp (show (a == b) = true from h)]
  | n + 1, a, b, h => by
    rw [← xAtoms_eval a, ← xAtoms_eval b]
    exact permBy_sum (fun a b h ↦ atomS_eval (acS_eval n) h) h

theorem redS_eval {r d : Nat → Sym} {R D : E} (hr : ∀ l < 3, (r l).eval env = limb R l) (hd : ∀ l < 3, (d l).eval env = limb D l) {l : Nat} (hl : l < 3) (x : Sym) :
    (redS l r d x).eval env = x.eval env ^^^ limb (R * D) l := by
  rw [redS, outV_eval (spS_eval _), net_red hr hd hl]

end

end ProverX64V3Clmul.Whir.Project
