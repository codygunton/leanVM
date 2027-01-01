module

public import ProverAsm.Bus.X64.Sort.SmallP.Mem

/-!
# The small sorts' tests and aliases, for any element

What the small sorts' leaves (`SmallP`, `QsU.Small`) test the way the code computes it: an equality of small numbers
(`ev_eqN`), a byte `setne` or `mov $1` then `test` (`ev_testc`, `ev_test1`), a length's parity (`ev_odd`); and a
cut's aliases each a region's base ghost (`al_of`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

section
variable [Kraken.Labels] {E : Env}

/-- An equality of small numbers. -/
theorem ev_eqN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb]
  exact decide_eq_decide.mpr (ofNat_inj hx hy)

/-- `setne` into a byte, then `test`: the condition. -/
theorem ev_testc (x : Sym) (c : SBool) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))) (.lit 0)).eval E = !c.eval E := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  cases c.eval E <;> decide

/-- A byte set to `1`, then `test`: not zero. -/
theorem ev_test1 (x : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.lit 1)) (.bin .merge .W8 x (.lit 1))) (.lit 0)).eval E =
      false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))
    (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  decide

/-- The length's parity, as `test $1`. -/
theorem ev_odd {j n : Nat} (h4 : E.vars j = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h4]
  simp only [BinOp.apply, CmpOp.apply, low, ext]
  by_cases h : n % 2 = 0
  · rw [decide_eq_true h]
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits] at this
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod] at this
    omega

end

/-- **A cut's aliases at its ghosts**: each `(var j, r, 0)`, region `r` at ghost `j`. -/
theorem al_of [Host] {k : Nat} {B : Cut2}
    (h : B.aliases.all (fun q => match q.1 with
      | .var j => q.2.2 == 0 && (B.rs[q.2.1]?).map Prod.fst == some j
      | _ => false) = true) (g' : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  obtain ⟨x, r, o⟩ := q
  cases x with
  | var j =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hq'
    obtain ⟨rfl, hr⟩ := hq'
    cases hp : B.rs[r]? with
    | none => rw [hp] at hr; cases hr
    | some p =>
      rw [hp, Option.map_some, Option.some.injEq] at hr
      have hreg : (B.envAt k g' d).regions[r]? = some (g' j, p.2) := by
        show (B.regions g')[r]? = _
        rw [Cut.regions_get B.toCut g' r]
        show (B.rs[r]?).map _ = _
        rw [hp, Option.map_some, ← hr]
      show g' j = _
      rw [Env.base_eq hreg]
      exact (z0 _).symm
  | _ => simp at hq'

end

end ProverAsm.Bus.X64.Sort.SmallP
