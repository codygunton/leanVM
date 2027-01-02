module

public import ProverAsm.Bus.X64.Products.Two.Odd.Defs
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Two.Odd.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The odd last row of a first message: the walks of the row's arithmetic, from its loads to the accumulators
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.Two.LoopW
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

sym_walk w1 := run code jumpTargets [c4210.i] body.i body.S

sym_walk w2 := run code jumpTargets [c4230.i] c4210.i c4210.S

sym_walk w3 := run code jumpTargets [c4260.i] c4230.i c4230.S

sym_walk w4 := run code jumpTargets [c4279.i] c4260.i c4260.S

sym_walk w5 := run code jumpTargets [c4311.i] c4279.i c4279.S

sym_walk w6 := run code jumpTargets [c4330.i] c4311.i c4311.S

sym_walk w7 := run code jumpTargets [c4352.i] c4330.i c4330.S

sym_walk w8 := run code jumpTargets [c4371.i] c4352.i c4352.S

sym_walk w9 := run code jumpTargets [4148, summed.i] c4371.i c4371.S

public section

theorem w1_ok : chainOk (σAt w1.S0 c4210 100) body c4210 w1.S0 [] chainL = true := by decide +kernel

theorem w1_facts : factsOk R0 (σAt w1.S0 c4210 100) Fbody Fc4210 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w1_keep : keepsOk fixA (σAt w1.S0 c4210 100) = true := by decide +kernel

theorem w2_ok : chainOk (σAt w2.S0 c4230 128) c4210 c4230 w2.S0 [] chainL = true := by decide +kernel

theorem w2_facts : factsOk R0 (σAt w2.S0 c4230 128) Fc4210 Fc4230 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w2_keep : keepsOk fixA (σAt w2.S0 c4230 128) = true := by decide +kernel

theorem w3_ok : chainOk (σAt w3.S0 c4260 142) c4230 c4260 w3.S0 [] chainL = true := by decide +kernel

theorem w3_facts : factsOk R0 (σAt w3.S0 c4260 142) Fc4230 Fc4260 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w3_keep : keepsOk fixA (σAt w3.S0 c4260 142) = true := by decide +kernel

theorem w4_ok : chainOk (σAt w4.S0 c4279 168) c4260 c4279 w4.S0 [] chainL = true := by decide +kernel

theorem w4_facts : factsOk R0 (σAt w4.S0 c4279 168) Fc4260 Fc4279 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w4_keep : keepsOk fixA (σAt w4.S0 c4279 168) = true := by decide +kernel

theorem w5_ok : chainOk (σAt w5.S0 c4311 186) c4279 c4311 w5.S0 [] chainL = true := by decide +kernel

theorem w5_facts : factsOk R0 (σAt w5.S0 c4311 186) Fc4279 Fc4311 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w5_keep : keepsOk fixA (σAt w5.S0 c4311 186) = true := by decide +kernel

theorem w6_ok : chainOk (σAt w6.S0 c4330 212) c4311 c4330 w6.S0 [] chainL = true := by decide +kernel

theorem w6_facts : factsOk R0 (σAt w6.S0 c4330 212) Fc4311 Fc4330 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w6_keep : keepsOk fixA (σAt w6.S0 c4330 212) = true := by decide +kernel

theorem w7_ok : chainOk (σAt w7.S0 c4352 230) c4330 c4352 w7.S0 [] chainL = true := by decide +kernel

theorem w7_facts : factsOk R0 (σAt w7.S0 c4352 230) Fc4330 Fc4352 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w7_keep : keepsOk fixA (σAt w7.S0 c4352 230) = true := by decide +kernel

theorem w8_ok : chainOk (σAt w8.S0 c4371 242) c4352 c4371 w8.S0 [] chainL = true := by decide +kernel

theorem w8_facts : factsOk R0 (σAt w8.S0 c4371 242) Fc4352 Fc4371 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem w8_keep : keepsOk fixA (σAt w8.S0 c4371 242) = true := by decide +kernel

theorem w9_ok : chainOk (σAt w9.S0 summed 53) c4371 summed w9.S0 [(40, 56), (96, 112), (128, 192), (224, 240), (608, 624), (2208, 2240)] chainL = true := by decide +kernel

theorem w9_facts : factsOk R0 (σAt w9.S0 summed 53) Fc4371 Facc (ProverAsm.Bus.X64.Rms.accSpec R0) = true := by decide +kernel

theorem w9_keep : keepsOk fixG (σAt w9.S0 summed 53) = true := by decide +kernel

theorem acc_new : (Facc.all fun q ↦ ((σAt w9.S0 summed 53).lookup q.1).isSome) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.Odd
