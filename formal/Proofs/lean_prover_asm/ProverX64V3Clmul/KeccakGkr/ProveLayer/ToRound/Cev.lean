module

public import Elf.X64.Sym.Basic
public import ProverAsm.Heavy

/-!
# Values of closed symbolic terms

`cev ρ v s` computes the value of a term whose registers and variables are known (`ρ`, `v`): `cev_sound`. So a fact on an index that the code
computes from a loop's counter is a finite check on the counter's values.
-/

namespace NativeRustcX64.Sym

open NativeRustcX64

@[expose] public section

mutual

/-- The value of a term from known registers and variables. -/
def cev (ρ : Reg64 → Option (BitVec 64)) (v : Nat → Option (BitVec 64)) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .reg r => ρ r
  | .var i => v i
  | .bin op w a b => match cev ρ v a, cev ρ v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | .un op w a => match cev ρ v a with
    | some x => some (op.apply w x)
    | none => none
  | .ite c a b => match cevB ρ v c with
    | some true => cev ρ v a
    | some false => cev ρ v b
    | none => none
  | _ => none

def cevB (ρ : Reg64 → Option (BitVec 64)) (v : Nat → Option (BitVec 64)) : SBool → Option Bool
  | .lit b => some b
  | .not b => match cevB ρ v b with
    | some x => some !x
    | none => none
  | .cmp op w a b => match cev ρ v a, cev ρ v b with
    | some x, some y => some (op.apply w x y)
    | _, _ => none
  | _ => none

end

end

public section

variable [Kraken.Labels] {env : Env} {ρ : Reg64 → Option (BitVec 64)} {v : Nat → Option (BitVec 64)}

mutual

theorem cev_sound (hr : ∀ r x, ρ r = some x → env.regs r = x) (hv : ∀ i x, v i = some x → env.vars i = x) :
    ∀ (s : Sym) {x : BitVec 64}, cev ρ v s = some x → s.eval env = x
  | .lit n, x, h => by simp only [cev, Option.some.injEq] at h; exact h
  | .reg r, x, h => by simp only [cev] at h; exact hr r x h
  | .var i, x, h => by simp only [cev] at h; exact hv i x h
  | .bin op w a b, x, h => by
    simp only [cev] at h
    split at h
    · rename_i y z h1 h2
      simp only [Option.some.injEq] at h
      simp only [Sym.eval, cev_sound hr hv a h1, cev_sound hr hv b h2, h]
    · cases h
  | .un op w a, x, h => by
    simp only [cev] at h
    split at h
    · rename_i y h1
      simp only [Option.some.injEq] at h
      simp only [Sym.eval, cev_sound hr hv a h1, h]
    · cases h
  | .ite c a b, x, h => by
    simp only [cev] at h
    split at h
    · rename_i h1
      simp only [Sym.eval, cevB_sound hr hv c h1, ↓reduceIte, cev_sound hr hv a h]
    · rename_i h1
      simp only [Sym.eval, cevB_sound hr hv c h1, Bool.false_eq_true, ↓reduceIte, cev_sound hr hv b h]
    · cases h
  | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h
  | .tern _ _ _ _ _, _, h => by simp [cev] at h

theorem cevB_sound (hr : ∀ r x, ρ r = some x → env.regs r = x) (hv : ∀ i x, v i = some x → env.vars i = x) :
    ∀ (s : SBool) {x : Bool}, cevB ρ v s = some x → s.eval env = x
  | .lit b, x, h => by simp only [cevB, Option.some.injEq] at h; exact h
  | .not b, x, h => by
    simp only [cevB] at h
    split at h
    · rename_i y h1
      simp only [Option.some.injEq] at h
      simp only [SBool.eval, cevB_sound hr hv b h1, h]
    · cases h
  | .cmp op w a b, x, h => by
    simp only [cevB] at h
    split at h
    · rename_i y z h1 h2
      simp only [Option.some.injEq] at h
      simp only [SBool.eval, cev_sound hr hv a h1, cev_sound hr hv b h2, h]
    · cases h
  | .and _ _, _, h | .or _ _, _, h | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h
  | .flagSF, _, h | .flagOF, _, h => by simp [cevB] at h

end

end

end NativeRustcX64.Sym
