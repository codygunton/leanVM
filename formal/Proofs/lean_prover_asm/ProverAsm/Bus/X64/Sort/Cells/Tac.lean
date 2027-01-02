module

public import ProverAsm.Bus.X64.Sort.Cells.Go
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Tactic.Delta

/-!
# The values after a walk, in plain words

`states`: the walks' states written out. `cells`: the registers, cells and conditions of an abstract state after a walk. `adr`: an equation of addresses. `vals hB [..]`: a register of the state `B` after a walk, `hB : next .. = B`.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

section
open Lean Meta Elab Tactic

/-- Whether the name is one of a walk's states, `w.S0`, `w.S1`, .. -/
meta def isState : Name → Bool
  | .str _ s => s.length ≥ 2 && s.front == 'S' && (s.drop 1).all Char.isDigit
  | _ => false

/-- Writes out the states of walks in the goal. -/
elab "states" : tactic => liftMetaTactic1 fun g ↦ do
  let t ← instantiateMVars (← g.getType)
  g.replaceTargetDefEq (← deltaExpand t isState)

end

public section

theorem bop_add (x y : BitVec 64) : bop .add .W64 x y = x + y := rfl
theorem bop_sub (x y : BitVec 64) : bop .sub .W64 x y = x - y := rfl
theorem bop_and (x y : BitVec 64) : bop .and .W64 x y = x &&& y := rfl
theorem bop_or (x y : BitVec 64) : bop .or .W64 x y = x ||| y := rfl
theorem bop_xor (x y : BitVec 64) : bop .xor .W64 x y = x ^^^ y := rfl
theorem bop_mul (x y : BitVec 64) : bop .mul .W64 x y = x * y := rfl
theorem uop_neg (x : BitVec 64) : uop .neg .W64 x = -x := rfl
theorem uop_trunc (x : BitVec 64) : uop .trunc .W64 x = x := rfl
theorem cop_eq64 (x y : BitVec 64) : cop .eq .W64 x y = decide (x = y) := rfl
theorem cop_ult (x y : BitVec 64) : cop .ult .W64 x y = decide (x.toNat < y.toNat) := rfl
/-- A subtraction that the code writes as the addition of a large number. Before any arithmetic: the kernel would count such a number down in unary. -/
theorem sub_8 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551608 = x - BitVec.ofNat 64 8 := by rw [BitVec.sub_eq_add_neg]; rfl
theorem sub_16 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551600 = x - BitVec.ofNat 64 16 := by rw [BitVec.sub_eq_add_neg]; rfl
theorem sub_8' (x : BitVec 64) : BitVec.ofNat 64 18446744073709551608 + x = x - BitVec.ofNat 64 8 := by rw [BitVec.add_comm, sub_8]
theorem sub_1' (x : BitVec 64) : BitVec.ofNat 64 18446744073709551615 + x = x - BitVec.ofNat 64 1 := by rw [BitVec.add_comm, BitVec.sub_eq_add_neg]; rfl
theorem oi_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x
theorem mg_zero : bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 := by decide
theorem mg_one : bop .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = BitVec.ofNat 64 1 := by decide
theorem mg_ite (c : Prop) [Decidable c] (x a b : BitVec 64) : bop .merge .W8 x (if c then a else b) = if c then bop .merge .W8 x a else bop .merge .W8 x b := by split <;> rfl
theorem uop_ite (o : UnOp) (w : Width) (c : Prop) [Decidable c] (a b : BitVec 64) : uop o w (if c then a else b) = if c then uop o w a else uop o w b := by split <;> rfl
theorem mg_mg (x y z : BitVec 64) : bop .merge .W8 x (uop .trunc .W8 (bop .merge .W8 y z)) = bop .merge .W8 x z := by
  show x.replaceLow (low .W8 (ext .W8 (low .W8 (y.replaceLow (low .W8 z))))) = x.replaceLow (low .W8 z)
  congr 1
  simp only [low, ext, BitVec.replaceLow, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega]

/-- `cells [f, ..] at h`: the values after a walk. -/
macro "cells" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [next, regOf, SState.reg, Reg64.idx, memUpd, cell, CondsA, StopA, ev, evB, bop_add, bop_sub, bop_and, bop_or, bop_xor, bop_mul, uop_neg, uop_trunc, cop_eq64, cop_ult, lowB, Loc.add, Loc.sz, List.getD_cons_zero,
    List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.map_some, Nat.zero_div, Nat.zero_mod, Nat.reduceDiv, Nat.add_zero, Nat.zero_add, Nat.mul_zero, reduceCtorEq, ↓reduceIte, and_true,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.true_eq, Bool.false_eq, Bool.or_eq_true, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.and_eq_false_iff, ite_not, Loc.v.injEq, Loc.b.injEq, Loc.f.injEq, mg_zero, mg_one, mg_ite, mg_mg, uop_ite, sub_8, sub_16, sub_8', sub_1', $ts,*] $(l)?)

/-- An equation of addresses, by numbers modulo `2 ^ 64`. -/
macro "adr" : tactic =>
  `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_neg]; omega))

/-- A contradiction or an equation of indices from `h : x + .. = y + ..`, an equation of addresses. -/
macro "idx" h:ident : tactic =>
  `(tactic| (have := congrArg BitVec.toNat $h; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_neg] at this; omega))

/-- An inequality of indices from `h : ¬ x + .. = y + ..`. -/
macro "ndx" h:ident : tactic => `(tactic| (refine Nat.lt_of_not_le fun hge ↦ $h ?_; adr))

/-- A register's value after a walk, `hB : next .. = B`. -/
macro "vals" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (rw [← $h]; states; cells [$ts,*]; try ((repeat' split) <;> first | rfl | adr | (simp only [BitVec.add_zero]; done))))

/-- A word's address `n` words further. -/
theorem addr8 (x : BitVec 64) (i n : Nat) : x + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * n) = x + BitVec.ofNat 64 (8 * (i + n)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- Two words of one area have one address only if they are one word. -/
theorem addr8_inj {x : BitVec 64} {i j : Nat} (hi : 8 * i < 2 ^ 64) (hj : 8 * j < 2 ^ 64) : x + BitVec.ofNat 64 (8 * i) = x + BitVec.ofNat 64 (8 * j) ↔ i = j := by
  constructor
  · intro h
    have := congrArg BitVec.toNat (BitVec.add_right_inj x |>.mp h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

end

end ProverAsm.Bus.X64.Sort.Cells
