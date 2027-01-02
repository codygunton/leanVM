module

public import ProverAsm.Bus.X64.Products.VMessage.Block.Run
public import ProverAsm.Bus.X64.Products.VMessage.Block.W33
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# `vertical::message`'s task: the `add_message` block

From the block's entry `k0` (directive 463) to the loop's head (directive 58): the accumulators
`S` become `add_message` of the group's second half over `add_message` of its first (`addTwo`),
the two halves of `Message::add`.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

@[expose] public section

/-- `Message::add`'s two `add_message`s: the group `G`'s halves under the `eq` factors `e`'s. -/
def addTwo (G : Vertical.Group) (e : Fin 8 → LeanVM.Parameters.E) (acc : Msg) : Msg :=
  Vertical.addMessage (halfG G 1) (Vertical.halves e 1) (Vertical.addMessage (halfG G 0) (Vertical.halves e 0) acc)

/-- The accumulators' sums `m`, by number, zero past them. -/
def msgN (m : Msg) (j : Nat) : LeanVM.Parameters.E := if h : j < 4 then m ⟨j, h⟩ else 0

end

public section

/-- **The block's products are `addTwo`'s.** -/
theorem addTwo_eq (G : Vertical.Group) (e : Fin 8 → LeanVM.Parameters.E) (acc : Msg) (k : Fin 4) :
    addTwo G e acc k =
      acc k + mulSumVal (arith 8 G e) formulaA k.val + mulSumVal (arith 8 G e) formulaB k.val := by
  rw [addTwo, addMessage_eq 8 G e 1, addMessage_eq 8 G e 0]
  fin_cases k <;>
    simp [formulaA, formulaB, mulSumVal, List.map_append, List.sum_append, add_assoc]

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {G : Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **The block**: from `k0` to the loop's head, the accumulators `acc` become `addTwo`'s. -/
theorem block_spec (hp : Placed code k) (hQ : QKeep k Q)
    (hQ' : ∀ g g' d d', (∀ j < 300, g' j = g j) → (∀ j < 12, g' (348 + j) = g (348 + j)) →
      SameOutside d.dmem d'.dmem (InLim (k0.envAt k g d) dirtyB) → d'.df = d.df → Q g d → Q' g' d')
    (hload : LoadsOk k Q G e) {acc : Msg} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out (fun _ _ => False) k0 (PB Q G e F0 (msgN acc)) g st) :
    Eventually C.tr (fun st' => ∃ g', (∀ j < 300, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) head (PH Q' (msgN (addTwo G e acc))) g' st') st := by
  refine Eventually.bindR (block_run hp hQ hload g st hA) fun _ ⟨g1, hl1, h1⟩ =>
    Eventually.monoR (bs33 hp hQ' hload h1) fun _ ⟨g2, hl2, h2⟩ =>
      ⟨g2, fun j hj => (hl2 j hj).trans (hl1 j (by omega)), { h2 with
        p := ⟨h2.p.1, h2.p.2.1, accInv_congr (fun j hj => by
          simp only [msgN, hj, dite_true]; rw [addTwo_eq]) h2.p.2.2⟩ }⟩

end

end ProverAsm.Bus.X64.Products.VMessage
