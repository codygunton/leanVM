module

public import ProverAsm.Bus.X64.Sort.SmallP.Mem

/-!
# `small_sort_general<(usize, F192)>`: numbers and aliases

Small numbers as words, the comparisons of the code on them (`ev_eqN`, `c_lt4`, `c_lt1`, `ev_dec`), a cut's aliases at its ghosts (`al_var`, `al_of`), and one element as a list (`eat_single`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverAsm.Bus.X64.Sort.SmallP

@[expose] public section

theorem toNat_small {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_add1 (i : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) :=
  (BitVec.ofNat_add _ _).symm

section
variable [Kraken.Labels] {E : Env}

/-- An equality of small numbers. -/
theorem ev_eqN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb]
  exact decide_eq_decide.mpr (ofNat_inj hx hy)

/-- `4 < x`. -/
theorem c_lt4 {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit 4) x).eval E = decide (4 < v) := ev_ultN rfl hx (by decide) hv

/-- `1 < x`. -/
theorem c_lt1 {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit 1) x).eval E = decide (1 < v) := ev_ultN rfl hx (by decide) hv

theorem ev_ite (c : SBool) (x y : Sym) : (Sym.ite c x y).eval E = if c.eval E then x.eval E else y.eval E := rfl

/-- A count less one. -/
theorem ev_dec {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (h1 : 1 ≤ v) (hv : v < 2 ^ 64) :
    (Sym.bin .sub .W64 x (.lit 1)).eval E = BitVec.ofNat 64 (v - 1) := by
  rw [ev_sub, hx, ev_lit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show v - 1 < 2 ^ 64 by omega)]
  omega

end

/-- An alias of a region at its ghost. -/
theorem al_var [Kraken.Labels] {E : Env} {j r n : Nat} (h : E.regions[r]? = some (E.vars j, n)) :
    (Sym.var j).eval E = E.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq h]; exact (BitVec.add_zero _).symm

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

variable {β : Type} {At : DataMem → BitVec 64 → β → Prop} {sz : Nat}

/-- One element. -/
theorem eat_single {d : DataMem} {a : BitVec 64} {x : β} (h : At d a x) : ElemsAt At sz d a [x] := fun j hj => by
  obtain rfl : j = 0 := by simp only [List.length_singleton] at hj; omega
  simp only [List.getElem_singleton, off, Nat.mul_zero]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

end

end ProverAsm.Bus.X64.Sort.SmallE
