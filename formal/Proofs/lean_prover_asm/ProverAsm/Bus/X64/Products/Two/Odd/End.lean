module

public import ProverAsm.Bus.X64.Products.Two.Odd.Defs
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Two.Odd.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The odd last row of a first message: the walks from the accumulators over the product with the high factor to the gathered message
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.Two.LoopW
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

sym_walk e1 := run code jumpTargets [c4703.i] summed.i summed.S

sym_walk e2 := run code jumpTargets [c4735.i] c4703.i c4703.S

sym_walk e3 := run code jumpTargets [c4754.i] c4735.i c4735.S

sym_walk e4 := run code jumpTargets [c4776.i] c4754.i c4754.S

sym_walk e5 := run code jumpTargets [c4795.i] c4776.i c4776.S

sym_walk e6 := run code jumpTargets [4112, 4824] c4795.i c4795.S

public section

theorem e1_ok : chainOk (σAt e1.S1 c4703 100) summed c4703 e1.S1 [(480, 488)] chainL = true := by decide +kernel

/-- The accumulators are reduced. -/
theorem e1_sums : (sumAt.all fun q ↦ match (σAt e1.S1 c4703 100).lookup q.1 with | some T => ProverAsm.Bus.X64.Rms.isRedAcc Facc T q.2.1 q.2.2 | none => false) = true := by decide +kernel

theorem e2_ok : chainOk (σAt e2.S0 c4735 118) c4703 c4735 e2.S0 [] chainL = true := by decide +kernel

theorem e2_facts : factsOk RE (σAt e2.S0 c4735 118) Fc4703 Fc4735 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem e3_ok : chainOk (σAt e3.S0 c4754 145) c4735 c4754 e3.S0 [] chainL = true := by decide +kernel

theorem e3_facts : factsOk RE (σAt e3.S0 c4754 145) Fc4735 Fc4754 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem e4_ok : chainOk (σAt e4.S0 c4776 157) c4754 c4776 e4.S0 [] chainL = true := by decide +kernel

theorem e4_facts : factsOk RE (σAt e4.S0 c4776 157) Fc4754 Fc4776 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem e5_ok : chainOk (σAt e5.S0 c4795 169) c4776 c4795 e5.S0 [] chainL = true := by decide +kernel

theorem e5_facts : factsOk RE (σAt e5.S0 c4795 169) Fc4776 Fc4795 (fun _ _ _ ↦ []) = true := by decide +kernel

/-- **The gathered message's words**, with the row's in them; the frame but for them, and the registers. -/
theorem e6_ok : ((e6.S1.reg .rsp == some (.ptr 0 (8 : Nat)) && e6.S1.reg .rbp == some (.var 26) && e6.S1.reg .r13 == some (.lit 576460752303423488) && e6.S1.reg .r14 == some (.var 35)) &&
    writesWithin e6.S1 [(0, 1096, 1192)] && accOff.zipIdx.all fun o ↦ match findWrite 0 (o.1 + 8) (e6.S1.mem ++ e6.S1.known) with
      | some (v, 0) => factOk RE Fc4795 (fun _ _ _ ↦ []) (.lim [.u (o.2 / 3), .p (o.2 / 3)] (o.2 % 3) 0) v
      | _ => false) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.Odd
