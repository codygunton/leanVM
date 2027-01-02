module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsC
public import ProverAsm.Bus.X64.Products.VMessage.Head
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

theorem edge33 : edgeOk2 (σAt w33.S0 head 300) c32 head 8 w33.S0 dirtyB = true := by decide +kernel

theorem facts33_0 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 0).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_1 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 1).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_2 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 2).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_3 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 3).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_4 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 4).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_5 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 5).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_6 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 6).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_7 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 7).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_8 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 8).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_9 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 9).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_10 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 10).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_11 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 11).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_12 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 12).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_13 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 13).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_14 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 14).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_15 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 15).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_16 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 16).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_17 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 17).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_18 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 18).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_19 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 19).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_20 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 20).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_21 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 21).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_22 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 22).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_23 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 23).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_24 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 24).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_25 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 25).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_26 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 26).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_27 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 27).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_28 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 28).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_29 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 29).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_30 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 30).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_31 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 31).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_32 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 32).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_33 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 33).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_34 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 34).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_35 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 35).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_36 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 36).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_37 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 37).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_38 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 38).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_39 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 39).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_40 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 40).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_41 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 41).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_42 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 42).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_43 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 43).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_44 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 44).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_45 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 45).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_46 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 46).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_47 : factsOk Rz (σAt w33.S0 head 300) F32 ((accFacts.drop 47).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_end : factsOk Rz (σAt w33.S0 head 300) F32 (accFacts.drop 48) (mulSumSpec Rz formulaB) = true := by decide +kernel

/-- The facts, checked in parts (one accumulator word each). -/
theorem facts33 : factsOk Rz (σAt w33.S0 head 300) F32 accFacts (mulSumSpec Rz formulaB) = true := by
  have h := (factsOk_drop 0 1 facts33_0 (factsOk_drop 1 1 facts33_1 (factsOk_drop 2 1 facts33_2 (factsOk_drop 3 1 facts33_3 (factsOk_drop 4 1 facts33_4 (factsOk_drop 5 1 facts33_5 (factsOk_drop 6 1 facts33_6 (factsOk_drop 7 1 facts33_7 (factsOk_drop 8 1 facts33_8 (factsOk_drop 9 1 facts33_9 (factsOk_drop 10 1 facts33_10 (factsOk_drop 11 1 facts33_11 (factsOk_drop 12 1 facts33_12 (factsOk_drop 13 1 facts33_13 (factsOk_drop 14 1 facts33_14 (factsOk_drop 15 1 facts33_15 (factsOk_drop 16 1 facts33_16 (factsOk_drop 17 1 facts33_17 (factsOk_drop 18 1 facts33_18 (factsOk_drop 19 1 facts33_19 (factsOk_drop 20 1 facts33_20 (factsOk_drop 21 1 facts33_21 (factsOk_drop 22 1 facts33_22 (factsOk_drop 23 1 facts33_23 (factsOk_drop 24 1 facts33_24 (factsOk_drop 25 1 facts33_25 (factsOk_drop 26 1 facts33_26 (factsOk_drop 27 1 facts33_27 (factsOk_drop 28 1 facts33_28 (factsOk_drop 29 1 facts33_29 (factsOk_drop 30 1 facts33_30 (factsOk_drop 31 1 facts33_31 (factsOk_drop 32 1 facts33_32 (factsOk_drop 33 1 facts33_33 (factsOk_drop 34 1 facts33_34 (factsOk_drop 35 1 facts33_35 (factsOk_drop 36 1 facts33_36 (factsOk_drop 37 1 facts33_37 (factsOk_drop 38 1 facts33_38 (factsOk_drop 39 1 facts33_39 (factsOk_drop 40 1 facts33_40 (factsOk_drop 41 1 facts33_41 (factsOk_drop 42 1 facts33_42 (factsOk_drop 43 1 facts33_43 (factsOk_drop 44 1 facts33_44 (factsOk_drop 45 1 facts33_45 (factsOk_drop 46 1 facts33_46 (factsOk_drop 47 1 facts33_47 facts33_end))))))))))))))))))))))))))))))))))))))))))))))))
  rwa [List.drop_zero] at h

theorem new33 : accNew (σAt w33.S0 head 300) accFacts = true := by decide +kernel

theorem msg33 : msgKept (σAt w33.S0 head 300) = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 33**, the block's exit to the loop's head. -/
theorem bs33 (hp : Placed code k)
    (hQ : ∀ g g' d d', (∀ j < 300, g' j = g j) → (∀ j < 12, g' (348 + j) = g (348 + j)) →
      SameOutside d.dmem d'.dmem (InLim (k0.envAt k g d) dirtyB) → d'.df = d.df → Q g d → Q' g' d')
    (hload : LoadsOk k Q G e) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out (fun _ _ => False) c32 (PB Q G e F32 S) g st) :
    Eventually C.tr (fun st' => ∃ g', (∀ j < 300, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) head
        (PH Q' fun j => S j + mulSumVal (arith 8 G e) formulaB j) g' st') st :=
  bexit hp rfl rfl hQ hload w33 rfl edge33 facts33 new33 msg33 rfl hA

end

end ProverAsm.Bus.X64.Products.VMessage
