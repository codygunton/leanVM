module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.Borders
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts

/-!
# `layout_of`, directives 763 to 1047: the checks of the start and of the pushes
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Filter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (shut)

public section

theorem ckC : cstCk cs = true := by heavy_decide
theorem ckCw : csW.all (cstW cs a0) = true := by heavy_decide
theorem rb0 : rebOk c763 cs bdA rgS (wsS ++ ProverAsm.Bus.X64.LayoutOf.Body.sgW) = true := by heavy_decide
theorem rbE : rebOk eC [] bdA rgE wsE = true := by heavy_decide
theorem ckM : malCk jF 22 a1 a2 97 32 = true := by decide +kernel
theorem ckN : nulCk jF 22 a2 a3 97 = true := by heavy_decide
theorem ckO : eN 22 [] a3 a4 a3.S [] = true := by heavy_decide
theorem ckS : oneCk jF 22 [803] [(97, .ptr 22 0), (98, .lit 4)] a4 (sC 0) [⟨22, 0, 8, .lit 0⟩] = true := by
  heavy_decide
theorem ckP : ((List.range 107).all pushCk) = true := by heavy_decide

end

end ProverAsm.Bus.X64.LayoutOf.Tail.Filter
