module

public import ProverAsm.Bus.X64.Table.Small.Msg
public import ProverAsm.Bus.X64.Table.Jobs.Value
import ProverAsm.Bus.X64.Products.VMessage.Load.Flush

/-!
# `message_small`: the two scalars are the model's
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Model.Table
open ProverAsm.Statement.Bus (EsAt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open ProverAsm.Bus.X64.Table.Fold (accU endT slopeT termA termB toE_zeroU)

public section

theorem toE_zero : (⟨0, 0, 0⟩ : F192).toE = 0 := by
  have h := toE_add ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  have e : (⟨0, 0, 0⟩ : F192).add ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by simp [F192.add]
  rw [e] at h
  exact left_eq_add.1 h

theorem padF_toE {n : Nat} {f : Nat → F192} {g : Nat → E} (h : ∀ i < n, (f i).toE = g i) (l : Nat) : (padF n f l).toE = if l < n then g l else 0 := by
  unfold padF
  split
  · exact h l (by assumption)
  · exact toE_zero

/-- The sum over the lanes, reduced. -/
theorem sumU_toE {f : Nat → F192Unreduced} {g : Nat → E} (h : ∀ l < 8, (f l).reduce.toE = g l) : (sumU f).reduce.toE = reduce g := by
  unfold sumU reduce
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr, List.foldl, toE_reduce_xor, toE_zeroU, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]
  ac_rfl

/-- **The message is the model's.** -/
theorem msg_value {y : Dt} {s : Summand} {state : State} {eqr : List E} {half : Nat} {one : Bool} (hw : y.w = 1 + 2 * y.m) (h4 : y.half ≤ 4) (hE : y.half ≤ y.nE) (v : Vals y s state eqr half one) :
    (msgA y).toE = (messageSmall s state eqr.toArray half one).1 ∧ (msgB y).toE = (messageSmall s state eqr.toArray half one).2 := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v
  have hA : ∀ l < 8, ∀ c < 1 + 2 * y.m, (loF y c l).toE = if l < half then state c l else 0 := fun l _ c hc ↦ v2 ▸ padF_toE (fun i hi ↦ v5 c (by omega) i (by omega)) l
  have hB : ∀ l < 8, ∀ c < 1 + 2 * y.m, (hiF y c l).toE = if l < half then state c (half + l) else 0 := fun l _ c hc ↦ v2 ▸ padF_toE (fun i hi ↦ v5 c (by omega) _ (by omega)) l
  have hq : ∀ l, (eqF y l).toE = if l < half then eqr.toArray.getD l 0 else 0 := fun l ↦ v2 ▸ padF_toE (n := y.half) (f := y.eF) (g := fun l ↦ eqr.toArray.getD l 0) (fun i hi ↦ by
    have hi' : i < eqr.length := by omega
    rw [v6 i hi']
    simp [Array.getD, hi']) l
  have B := fun l hl ↦ Fold.block_value (one := one) (FA := loF y) (FB := hiF y) (m := y.m) (fq := eqF y) (l := l) (lo := fun c l ↦ if l < half then state c l else 0)
    (hi := fun c l ↦ if l < half then state c (half + l) else 0) (eq := fun l ↦ if l < half then eqr.toArray.getD l 0 else 0) (hA l hl) (hB l hl) (hq l) (zero8, zero8)
  rw [show 1 + 2 * y.m = s.width by omega] at B
  have z : ∀ a : E, zero8 0 + a = a := fun a ↦ zero_add a
  constructor
  · show (F192.add _ _).toE = _
    rw [toE_add, v7, add_comm]
    refine congrArg (· + s.constant) (sumU_toE fun l hl ↦ ?_)
    have := (B l hl).1
    rw [v4]
    exact (zero_add _).symm.trans this
  · exact sumU_toE fun l hl ↦ (zero_add _).symm.trans (B l hl).2

/-- Two scalars in memory, from their limbs. -/
theorem esAt_two {d : DataMem} {Q : BitVec 64} {a b : F192} (hw : NoWrap Q 48) (ha : ∀ c < 3, WAt d Q (8 * c) (limb a c)) (hb : ∀ c < 3, WAt d Q (24 + 8 * c) (limb b c)) : EsAt d Q [a.toE, b.toE] := by
  refine ProverAsm.Bus.X64.Products.VMessage.esAt_of_words hw fun e he c hc t ht ↦ ?_
  rw [ProductsInto.inBytes_getElem? _ he hc ht]
  have he : e < 2 := he
  interval_cases e
  · rw [show 24 * 0 + (8 * c + t) = 8 * c + t by omega, ha c hc t ht]
    interval_cases c <;> rfl
  · rw [show 24 * 1 + (8 * c + t) = 24 + 8 * c + t by omega, hb c hc t ht]
    interval_cases c <;> rfl

end

end ProverAsm.Bus.X64.Table.Small
