module

public import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public import ProverAsm.Bus.X64.Products.VMessage.Step
public meta import ProverAsm.Bus.X64.Products.VMessage.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Block.DefsB
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-! # `vertical::message`'s task: the `add_message` block's walk 17, from `c16` to `c17` -/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk w17 := run code jt [c17.i] c16.i c16.S

public section

theorem edge17 : edgeOk2 (σAt w17.S0 c17 712) c16 c17 9 w17.S0 dirtyB = true := by decide +kernel

theorem facts17_0 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 0).take 216) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_1 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 216).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_2 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 217).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_3 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 218).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_4 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 219).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_5 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 220).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_6 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 221).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_7 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 222).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_8 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 223).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_9 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 224).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_10 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 225).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_11 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 226).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_12 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 227).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_13 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 228).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_14 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 229).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_15 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 230).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_16 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 231).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_17 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 232).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_18 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 233).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_19 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 234).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_20 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 235).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_21 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 236).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_22 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 237).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_23 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 238).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_24 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 239).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_25 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 240).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_26 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 241).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_27 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 242).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_28 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 243).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_29 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 244).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_30 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 245).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_31 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 246).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_32 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 247).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_33 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 248).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_34 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 249).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_35 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 250).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_36 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 251).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_37 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 252).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_38 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 253).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_39 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 254).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_40 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 255).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_41 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 256).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_42 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 257).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_43 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 258).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_44 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 259).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_45 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 260).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_46 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 261).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_47 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 262).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_48 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 263).take 1) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_49 : factsOk Rz (σAt w17.S0 c17 712) F16 ((F17.drop 264).take 48) (mulSumSpec Rz formulaA) = true := by decide +kernel

theorem facts17_end : factsOk Rz (σAt w17.S0 c17 712) F16 (F17.drop 312) (mulSumSpec Rz formulaA) = true := by decide +kernel

/-- The facts, checked in parts (one accumulator word each). -/
theorem facts17 : factsOk Rz (σAt w17.S0 c17 712) F16 F17 (mulSumSpec Rz formulaA) = true := by
  have h := (factsOk_drop 0 216 facts17_0 (factsOk_drop 216 1 facts17_1 (factsOk_drop 217 1 facts17_2 (factsOk_drop 218 1 facts17_3 (factsOk_drop 219 1 facts17_4 (factsOk_drop 220 1 facts17_5 (factsOk_drop 221 1 facts17_6 (factsOk_drop 222 1 facts17_7 (factsOk_drop 223 1 facts17_8 (factsOk_drop 224 1 facts17_9 (factsOk_drop 225 1 facts17_10 (factsOk_drop 226 1 facts17_11 (factsOk_drop 227 1 facts17_12 (factsOk_drop 228 1 facts17_13 (factsOk_drop 229 1 facts17_14 (factsOk_drop 230 1 facts17_15 (factsOk_drop 231 1 facts17_16 (factsOk_drop 232 1 facts17_17 (factsOk_drop 233 1 facts17_18 (factsOk_drop 234 1 facts17_19 (factsOk_drop 235 1 facts17_20 (factsOk_drop 236 1 facts17_21 (factsOk_drop 237 1 facts17_22 (factsOk_drop 238 1 facts17_23 (factsOk_drop 239 1 facts17_24 (factsOk_drop 240 1 facts17_25 (factsOk_drop 241 1 facts17_26 (factsOk_drop 242 1 facts17_27 (factsOk_drop 243 1 facts17_28 (factsOk_drop 244 1 facts17_29 (factsOk_drop 245 1 facts17_30 (factsOk_drop 246 1 facts17_31 (factsOk_drop 247 1 facts17_32 (factsOk_drop 248 1 facts17_33 (factsOk_drop 249 1 facts17_34 (factsOk_drop 250 1 facts17_35 (factsOk_drop 251 1 facts17_36 (factsOk_drop 252 1 facts17_37 (factsOk_drop 253 1 facts17_38 (factsOk_drop 254 1 facts17_39 (factsOk_drop 255 1 facts17_40 (factsOk_drop 256 1 facts17_41 (factsOk_drop 257 1 facts17_42 (factsOk_drop 258 1 facts17_43 (factsOk_drop 259 1 facts17_44 (factsOk_drop 260 1 facts17_45 (factsOk_drop 261 1 facts17_46 (factsOk_drop 262 1 facts17_47 (factsOk_drop 263 1 facts17_48 (factsOk_drop 264 48 facts17_49 facts17_end))))))))))))))))))))))))))))))))))))))))))))))))))
  rwa [List.drop_zero] at h

theorem new17 : accNew (σAt w17.S0 c17 712) F17 = true := by decide +kernel

theorem has17 : accHas F17 = true := by decide +kernel

variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {G : ProverAsm.Model.Gkr.Vertical.Group}
  {e : Fin 8 → LeanVM.Parameters.E} {S : Nat → LeanVM.Parameters.E}
variable {C : ProverAsm.Runtime.X64.WConf} [BlkW C k0.toCut m0 48 Q]

/-- **Walk 17**, a step of the block adding the first half's products (`formulaA`). -/
theorem bs17 (hp : Placed code k) (hQ : QKeep k Q) (hload : LoadsOk k Q G e) :
    BStep C k m0 Out Q G e c16 c17 F16 F17 S
      (fun j => S j + Closure.mulSumVal (arith 8 G e) formulaA j) :=
  bstepN (A := c16) (B := c17) hp rfl rfl rfl rfl rfl rfl hQ hload (by decide) w17 rfl edge17 facts17
    new17 has17

end

end ProverAsm.Bus.X64.Products.VMessage
