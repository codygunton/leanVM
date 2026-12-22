module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Head
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public meta import ProverAsm.Bus.X64.Products.VMessage.Head
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 33, from `c32` to the loop's head

The second half's products, and accumulator 3's of both halves (`formulaB`), added and stored. -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w33 := run code jt [head.i] c32.i c32.S

public section

theorem edge33 : edgeOk2 (σAt w33.S0 head 300) c32 head 8 w33.S0 dirtyB = true := by heavy_decide

theorem facts33 : factsOk Rz (σAt w33.S0 head 300) F32 accFacts (mulSumSpec Rz formulaB) = true := by
  heavy_decide

theorem new33 : accNew (σAt w33.S0 head 300) accFacts = true := by heavy_decide

theorem msg33 : msgKept (σAt w33.S0 head 300) = true := by heavy_decide

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}

/-- **Walk 33**, the block's exit to the loop's head. -/
theorem bs33 (hp : Placed code k)
    (hQ : ∀ g g' d d', (∀ j < 300, g' j = g j) → (∀ j < 12, g' (348 + j) = g (348 + j)) →
      SameOutside d.dmem d'.dmem (InLim (k0.envAt k g d) dirtyB) → Q g d → Q' g' d')
    (hload : LoadsOk k Q G e) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out (fun _ _ => False) c32 (PB Q G e F32 S) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', (∀ j < 300, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) head
        (PH Q' fun j => S j + mulSumVal (arith 8 G e) formulaB j) g' st') st :=
  bexit hp rfl rfl hQ hload w33 rfl edge33 facts33 new33 msg33 hA

end

end ProverAsm.Bus.X64.Products.VMessage
