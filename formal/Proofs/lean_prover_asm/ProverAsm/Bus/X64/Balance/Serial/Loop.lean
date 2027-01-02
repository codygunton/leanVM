module

public import ProverAsm.Bus.X64.Balance.Serial.Pass
public import ProverAsm.Bus.X64.Balance.Serial.Calls
public import ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import ProverAsm.Runtime.Fragment
import all ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy

/-!
# The serial pass: a side's small blocks (x86-64)

`blocks_loop`: from the first `LeafBlock` (directive 2636) the run fills each small block of the side `l` and comes to directive 2670, or an allocation of `LeafBlock::fill` was refused. The bounds check of a block's cells never fails: the block
lies in the side's leaves.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock Levels smallStep writeAt size_writeAt getElem?_writeAt)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Bus.Callees (SlotsAt FillSpec fillLabel)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

/-! ## The walks -/

@[expose] public section

/-- The size of a block's cells, as the code computes it, and the end of its cells. -/
def nS : Sym := .bin .shl .W64 (.lit 1) (va 4)
def eS : Sym := .bin .add .W64 nS (va 3)

/-- The conditions: the last block; another side; four variables or more; the end of the cells wraps around, or is past the side's. -/
def cLast : SBool := .cmp .eq .W64 (.ptr 1 88) (va 0)
def cSide (l : Nat) : SBool := .not (.cmp .eq .W64 (va 2) (.lit l))
def cBig : SBool := .not (.cmp .ult .W64 (va 4) (.lit 4))
def cWrap : SBool := .cmp .addC .W64 nS (va 3)
def cPast : SBool := .and (.not (.cmp .ult .W64 eS (va 5))) (.not (.cmp .eq .W64 eS (va 5)))

/-- A leaf that goes to the next block, or to the end. -/
def nextOk (l : Nat) (S : SState) : Bool := writesWithin S [] && S.reg .rsp == some (.ptr 0 (8 : Nat)) && S.reg .rbx == some (.ptr 1 88) && S.reg .rcx == some (va 0) && S.reg .r9 == some (va 1) && S.reg .rbp == some (.lit l) && S.reg .r15 == some (.lit (24 * l))

/-- The leaf at the call of `fill`. -/
def callOk (l : Nat) (S : SState) : Bool := writesWithin S [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 (0 : Nat)) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some (.lit 0) &&
  S.reg .rdx == some (.bin .add .W64 (va 6) (.bin .shl .W64 (.bin .add .W64 (va 3) (.bin .mul .W64 (va 3) (.lit 2))) (.lit 3))) && S.reg .rcx == some nS && S.reg .r8 == some (va 7) && S.reg .r9 == some (va 8) &&
  S.reg .r12 == some (va 1) && S.reg .rbx == some (.ptr 1 0) && S.reg .r14 == some (.ptr 1 88) && S.reg .rbp == some (.lit l) && S.reg .r15 == some (.lit (24 * l))

/-- The walk from a block. -/
def W2 (l : Nat) : Prop := ∃ S0 S1 S2 S3 S4 S5 S6, run code jtS [2636, 2670, 3767] (p2 l).i (p2 l).S = some [⟨[(cLast, true), (cSide l, true)], S0, .at 2670⟩, ⟨[(cLast, false), (cSide l, true)], S1, .at 2636⟩,
    ⟨[(cLast, true), (cBig, true), (cSide l, false)], S2, .at 2670⟩, ⟨[(cLast, false), (cBig, true), (cSide l, false)], S3, .at 2636⟩, ⟨[(cWrap, true), (cBig, false), (cSide l, false)], S4, .at 3767⟩,
    ⟨[(cPast, true), (cWrap, false), (cBig, false), (cSide l, false)], S5, .at 3767⟩, ⟨[(cPast, false), (cWrap, false), (cBig, false), (cSide l, false)], S6, .call fillLabel 2663⟩] ∧
    nextOk l S0 = true ∧ nextOk l S1 = true ∧ nextOk l S2 = true ∧ nextOk l S3 = true ∧ callOk l S6 = true

end

public section

set_option Elab.async false in
theorem w2_all : ∀ l < 3, W2 l
  | 0, _ => ⟨_, _, _, _, _, _, _, w2_0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => ⟨_, _, _, _, _, _, _, w2_1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => ⟨_, _, _, _, _, _, _, w2_2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The leaves after `fill`. -/
theorem w3_ok : (writesWithin w3.S0 [] = true ∧ w3.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ w3.S0.reg .rbx = some (va 1) ∧ w3.S0.reg .rcx = some (va 3) ∧ w3.S0.reg .r9 = some (.ite (.cmp .ult .W64 (va 2) (va 0)) (va 2) (va 0)) ∧
      w3.S0.reg .rbp = some (.reg .rbp) ∧ w3.S0.reg .r15 = some (.reg .r15)) ∧
    writesWithin w3.S1 [] = true ∧ w3.S1.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ w3.S1.reg .r9 = some (.ite (.cmp .ult .W64 (va 2) (va 0)) (va 2) (va 0)) ∧ w3.S1.reg .rbp = some (.reg .rbp) ∧ w3.S1.reg .r15 = some (.reg .r15) := by
  decide +kernel

theorem put_put {v : Levels} {k l : Nat} {x y : Array (Option E)} : put (put v k l x) k l y = put v k l y := by
  unfold put
  congr 1 <;> funext l' <;> simp only <;> split <;> rfl

/-! ## A level's slots, a part of them -/

/-- A part of a level's slots. -/
theorem slots_extract {d : DataMem} {p : BitVec 64} {xs : Array (Option E)} {o n : Nat} (h : SlotsAt d p xs) (ho : o + n ≤ xs.size) (hp : p.toNat + 24 * xs.size < 2 ^ 64) : SlotsAt d (off p (24 * o)) (xs.extract o (o + n)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : (xs.extract o (o + n)).size = n := by simp; omega
  have e : (off p (24 * o)).toNat = p.toNat + 24 * o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by show _ + _ ≤ _; rw [hs, e]; omega, fun i hi ↦ ?_, fun i hi v hv ↦ ?_⟩
  · rw [hs] at hi
    have := h2 (24 * o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · rw [hs] at hi
    rw [Array.getElem_extract] at hv
    have := h3 (o + i) (by omega) v hv
    rwa [off_off, ← Nat.mul_add]

/-- **A level after a write of a part of its slots.** -/
theorem slots_write {d d' : DataMem} {p : BitVec 64} {xs ys : Array (Option E)} {o : Nat} (h : SlotsAt d p xs) (hy : SlotsAt d' (off p (24 * o)) ys)
    (hs : ∀ i < 24 * xs.size, i < 24 * o ∨ 24 * (o + ys.size) ≤ i → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : SlotsAt d' p (writeAt xs o ys) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨-, y2, y3⟩ := hy
  have hz : (writeAt xs o ys).size = xs.size := size_writeAt _ _ _
  refine ⟨by rw [hz]; exact h1, fun i hi ↦ ?_, fun i hi v hv ↦ ?_⟩
  · rw [hz] at hi
    by_cases hc : i < 24 * o ∨ 24 * (o + ys.size) ≤ i
    · rw [hs i hi hc]; exact h2 i hi
    · have := y2 (i - 24 * o) (by omega)
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * o + (i - 24 * o) = i by omega] at this
  · rw [hz] at hi
    have hv : (writeAt xs o ys)[i]? = some (some v) := by rw [Array.getElem?_eq_getElem (by rw [hz]; exact hi), hv]
    rw [getElem?_writeAt, Array.getElem?_eq_getElem hi, Option.map_some] at hv
    split at hv
    · rename_i hc
      rw [getElem!_pos ys _ (by omega)] at hv
      have := y3 (i - o) (by omega) v (Option.some.inj hv)
      rwa [off_off, ← Nat.mul_add, show o + (i - o) = i by omega] at this
    · rename_i hc
      intro j hj
      rw [eBytes_length] at hj
      have := h3 i hi v (Option.some.inj hv) j (by rw [eBytes_length]; exact hj)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      rw [hs _ (by omega) (by omega)]
      exact this

#guard_axioms slots_write
#guard_axioms slots_extract

end

end ProverAsm.Bus.X64.Balance.Serial
