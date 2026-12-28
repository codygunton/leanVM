module

public import Elf.X64.Sym.Walk

/-!
# Symbolic values over the instruction's bytes

`cev v s`: the value of the symbolic value `s` when it reads only bytes of region `11` (the
instruction), `v o` the byte at `o`: literals, one-byte loads of region `11` and operations on them;
`none` otherwise. `cevB` for symbolic booleans. Where the environment's bytes are `v`'s
(`cev_eval`, `cevB_eval`), the values are the environment's: a check over the bytes' possible
values (a `KECCAK`'s flags) is then a `decide +kernel` over `cev`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

mutual

/-- A symbolic value's value from the bytes `v` of region `11`, if it reads no other atom. -/
def cev (v : Nat → Option Nat) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .load r o n => if r = 11 ∧ n = 1 then (v o).map (BitVec.ofNat 64) else none
  | .bin op w a b => match cev v a, cev v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | .un op w a => (cev v a).map (op.apply w)
  | .ite c a b => match cevB v c with
    | some true => cev v a
    | some false => cev v b
    | none => none
  | _ => none

/-- A symbolic boolean's value from the bytes `v` of region `11`, if it reads no other atom. -/
def cevB (v : Nat → Option Nat) : SBool → Option Bool
  | .lit b => some b
  | .not b => (cevB v b).map (!·)
  | .and b c => match cevB v b, cevB v c with
    | some x, some y => some (x && y)
    | _, _ => none
  | .or b c => match cevB v b, cevB v c with
    | some x, some y => some (x || y)
    | _, _ => none
  | .cmp op w a b => match cev v a, cev v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | _ => none

end

section
variable [Kraken.Labels] {v : Nat → Option Nat} {env : Env}

mutual

/-- **`cev` is the value** where the environment's one-byte loads of region `11` are `v`'s. -/
theorem cev_eval (hv : ∀ o x, v o = some x → env.load 11 o 1 = BitVec.ofNat 64 x) :
    ∀ (s : Sym) {x : BitVec 64}, cev v s = some x → s.eval env = x
  | .lit n, x, h => by
    simp only [cev, Option.some.injEq] at h
    subst h
    rfl
  | .load r o n, x, h => by
    simp only [cev] at h
    split at h
    · rename_i hr
      obtain ⟨rfl, rfl⟩ := hr
      cases hvo : v o with
      | none => rw [hvo] at h; cases h
      | some y =>
        rw [hvo, Option.map_some, Option.some.injEq] at h
        subst h
        exact hv o y hvo
    · cases h
  | .bin op w a b, x, h => by
    simp only [cev] at h
    split at h
    · rename_i xa xb ha hb
      cases h
      show op.apply w (a.eval env) (b.eval env) = _
      rw [cev_eval hv a ha, cev_eval hv b hb]
    · cases h
  | .un op w a, x, h => by
    simp only [cev] at h
    cases ha : cev v a with
    | none => rw [ha] at h; cases h
    | some y =>
      rw [ha, Option.map_some, Option.some.injEq] at h
      subst h
      show op.apply w (a.eval env) = _
      rw [cev_eval hv a ha]
  | .ite c a b, x, h => by
    simp only [cev] at h
    split at h
    · rename_i hc
      show (if c.eval env then a.eval env else b.eval env) = _
      rw [cevB_eval hv c hc]
      exact cev_eval hv a h
    · rename_i hc
      show (if c.eval env then a.eval env else b.eval env) = _
      rw [cevB_eval hv c hc]
      exact cev_eval hv b h
    · cases h
  | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .loadx _ _ _ _, _, h
  | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by
    simp only [cev] at h
    cases h

/-- **`cevB` is the value** where the environment's one-byte loads of region `11` are `v`'s. -/
theorem cevB_eval (hv : ∀ o x, v o = some x → env.load 11 o 1 = BitVec.ofNat 64 x) :
    ∀ (b : SBool) {x : Bool}, cevB v b = some x → b.eval env = x
  | .lit b, x, h => by
    simp only [cevB, Option.some.injEq] at h
    exact h
  | .not b, x, h => by
    simp only [cevB] at h
    cases hb : cevB v b with
    | none => rw [hb] at h; cases h
    | some y =>
      rw [hb, Option.map_some, Option.some.injEq] at h
      subst h
      show (!b.eval env) = _
      rw [cevB_eval hv b hb]
  | .and b c, x, h => by
    simp only [cevB] at h
    split at h
    · rename_i xb xc hb hc
      cases h
      show (b.eval env && c.eval env) = _
      rw [cevB_eval hv b hb, cevB_eval hv c hc]
    · cases h
  | .or b c, x, h => by
    simp only [cevB] at h
    split at h
    · rename_i xb xc hb hc
      cases h
      show (b.eval env || c.eval env) = _
      rw [cevB_eval hv b hb, cevB_eval hv c hc]
    · cases h
  | .cmp op w a b, x, h => by
    simp only [cevB] at h
    split at h
    · rename_i xa xb ha hb
      cases h
      show op.apply w (a.eval env) (b.eval env) = _
      rw [cev_eval hv a ha, cev_eval hv b hb]
    · cases h
  | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h
  | .flagSF, _, h | .flagOF, _, h => by
    simp only [cevB] at h
    cases h

end

/-- **A path whose conditions `v` refutes is not taken**: one of its conditions has the other
value under `v`. -/
theorem conds_refuted (hv : ∀ o x, v o = some x → env.load 11 o 1 = BitVec.ofNat 64 x)
    {cs : List (SBool × Bool)} (h : cs.any (fun c => cevB v c.1 == some (!c.2)) = true)
    (hc : CondsOk env cs) : False := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := hc
    rcases Bool.or_eq_true_iff.mp (List.any_cons ▸ h) with h | h
    · have := cevB_eval hv c.1 (beq_iff_eq.mp h)
      rw [h1] at this
      cases hc2 : c.2 <;> simp [hc2] at this
    · exact ih h h2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
