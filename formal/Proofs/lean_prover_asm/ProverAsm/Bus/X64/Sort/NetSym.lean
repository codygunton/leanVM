module

public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Model.Sort.Net

/-!
# A `cmp`/`cmov` network's values, as min/max terms

The compiler lowers a compare-exchange of `x` and `y` to `cmp` and two `cmov`s; the executor gives each result as
`ite c p q`, `c` a condition on `x` and `y` (`cond`: below, not below, or above, from `cmovb`, `cmovae`, `cmova`) and
`{p, q} = {x, y}`: their minimum or maximum (`kind`). `isMM atoms m t` checks that the value `t` is the min/max term
`m` over the values `atoms` (a walk's leaf against a network's stage); its value is then `m`'s over the atoms' values
(`isMM_eval`), unsigned.
-/

namespace ProverAsm.Bus.X64.Sort.NetSym

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Sort.Net

@[expose] public section

/-- A comparison of `x` and `y`: `0` below, `1` not below, `2` above. -/
def cond : SBool → Option (Nat × Sym × Sym)
  | .cmp .ult .W64 x y => some (0, x, y)
  | .not (.cmp .ult .W64 x y) => some (1, x, y)
  | .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x' y')) =>
    if x' = x ∧ y' = y then some (2, x, y) else none
  | _ => none

/-- `ite c p q` as the maximum (`true`) or the minimum (`false`) of `x` and `y`. -/
def kind (c : SBool) (p q : Sym) : Option (Bool × Sym × Sym) :=
  match cond c with
  | some (k, x, y) =>
    if p = x ∧ q = y then some (k != 0, x, y) else if p = y ∧ q = x then some (k == 0, x, y) else none
  | none => none

/-- **The check**: `t` is the term `m` over `atoms`. -/
def isMM (atoms : List Sym) : MM → Sym → Bool
  | .at i, t => decide (atoms[i]? = some t)
  | .min a b, .ite c p q => match kind c p q with
    | some (false, x, y) => isMM atoms a x && isMM atoms b y
    | _ => false
  | .max a b, .ite c p q => match kind c p q with
    | some (true, x, y) => isMM atoms a x && isMM atoms b y
    | _ => false
  | _, _ => false

section
variable [Kraken.Labels] {E : Env}

theorem cond_eval {c : SBool} {k : Nat} {x y : Sym} (h : cond c = some (k, x, y)) :
    c.eval E = if k = 0 then decide ((x.eval E).toNat < (y.eval E).toNat)
      else if k = 1 then decide ((y.eval E).toNat ≤ (x.eval E).toNat)
      else decide ((y.eval E).toNat < (x.eval E).toNat) := by
  unfold cond at h
  split at h
  · cases h; simp [ev_ult]
  · cases h; rw [Bool.eq_iff_iff]; simp [ev_ult]
  · split at h
    · rename_i hxy
      obtain ⟨rfl, rfl⟩ := hxy
      cases h
      show (!(SBool.cmp .ult .W64 x y).eval E && !(SBool.cmp .eq .W64 x y).eval E) = _
      rw [ev_ult, ev_eq]
      generalize x.eval E = X
      generalize y.eval E = Y
      by_cases h1 : X.toNat < Y.toNat
      · simp [h1]; omega
      · by_cases h2 : X = Y
        · subst h2; simp
        · have : X.toNat ≠ Y.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
          simp [h1, h2]; omega
    · cases h
  · cases h

theorem kind_eval {c : SBool} {p q x y : Sym} {mx : Bool} (h : kind c p q = some (mx, x, y)) :
    ((Sym.ite c p q).eval E).toNat =
      if mx then max (x.eval E).toNat (y.eval E).toNat else min (x.eval E).toNat (y.eval E).toNat := by
  unfold kind at h
  split at h
  · rename_i k x0 y0 hc
    have hce := cond_eval (E := E) hc
    show (if c.eval E then p.eval E else q.eval E).toNat = _
    rw [hce]
    split at h
    · rename_i hpq
      obtain ⟨rfl, rfl⟩ := hpq
      cases h
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
      · by_cases h1 : (p.eval E).toNat < (q.eval E).toNat <;> simp [h1] <;> omega
      · by_cases h1 : (q.eval E).toNat ≤ (p.eval E).toNat <;> simp [h1]; omega
      · have k0 : k ≠ 0 := by omega
        have k1 : k ≠ 1 := by omega
        by_cases h1 : (q.eval E).toNat < (p.eval E).toNat <;> simp [h1, k0, k1] <;> omega
    · split at h
      · rename_i _ hpq
        obtain ⟨rfl, rfl⟩ := hpq
        cases h
        rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk
        · by_cases h1 : (q.eval E).toNat < (p.eval E).toNat <;> simp [h1] <;> omega
        · by_cases h1 : (p.eval E).toNat ≤ (q.eval E).toNat <;> simp [h1]; omega
        · have k0 : k ≠ 0 := by omega
          have k1 : k ≠ 1 := by omega
          by_cases h1 : (p.eval E).toNat < (q.eval E).toNat <;> simp [h1, k0, k1] <;> omega
      · cases h
  · cases h

/-- **A checked value's value**: the term's over the atoms' values. -/
theorem isMM_eval (atoms : List Sym) : ∀ (m : MM) (t : Sym), isMM atoms m t = true →
    (t.eval E).toNat = m.eval (atoms.map fun a => (a.eval E).toNat)
  | .at i, t, h => by
    simp only [isMM, decide_eq_true_eq] at h
    simp [MM.eval, List.getD_eq_getElem?_getD, h]
  | .min a b, .ite c p q, h => by
    simp only [isMM] at h
    split at h
    · rename_i x y hk
      simp only [Bool.and_eq_true] at h
      rw [kind_eval hk, MM.eval, isMM_eval atoms a x h.1, isMM_eval atoms b y h.2]
      rfl
    · cases h
  | .max a b, .ite c p q, h => by
    simp only [isMM] at h
    split at h
    · rename_i x y hk
      simp only [Bool.and_eq_true] at h
      rw [kind_eval hk, MM.eval, isMM_eval atoms a x h.1, isMM_eval atoms b y h.2]
      rfl
    · cases h
  | .min _ _, .lit _, h | .min _ _, .reg _, h | .min _ _, .var _, h | .min _ _, .ptr _ _, h
  | .min _ _, .label _, h | .min _ _, .load _ _ _, h | .min _ _, .loadx _ _ _ _, h | .min _ _, .retAddr, h
  | .min _ _, .vreg _ _, h | .min _ _, .bin _ _ _ _, h | .min _ _, .un _ _ _, h | .min _ _, .tern _ _ _ _ _, h
  | .max _ _, .lit _, h | .max _ _, .reg _, h | .max _ _, .var _, h | .max _ _, .ptr _ _, h
  | .max _ _, .label _, h | .max _ _, .load _ _ _, h | .max _ _, .loadx _ _ _ _, h | .max _ _, .retAddr, h
  | .max _ _, .vreg _ _, h | .max _ _, .bin _ _ _ _, h | .max _ _, .un _ _ _, h | .max _ _, .tern _ _ _ _ _, h =>
    by simp [isMM] at h

end

end

end ProverAsm.Bus.X64.Sort.NetSym
