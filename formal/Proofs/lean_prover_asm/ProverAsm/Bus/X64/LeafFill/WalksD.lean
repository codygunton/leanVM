module

public import ProverAsm.Bus.X64.LeafFill.Edges
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.LeafFill.Edges
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill
import ProverAsm.Heavy

/-!
# `LeafBlock::fill`: the walks and their edges, a term added and the reduction

A walk from each cut (`w…`), and the checks of its leaves' edges (`e…`) and values (`v…`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.LeafBlockFill (code)

set_option Elab.async false

sym_walk wLk := run code jt cuts lk.i lk.S
sym_walk_shared wLe := run code jt cuts le.i le.S

public section

theorem eLkE : eOk (sAcc wLk.S0) lk le [.out] 9 [] wLk.S0 [] = true := by heavy_decide
theorem eLkT : eOk (sLkT wLk.S0) lk lt [.out, .rd, .heap] 9 [alignFact 10 32] wLk.S0 [] = true := by heavy_decide
theorem eLeFn : eOk ([]) le fr [] 8 [] wLe.S0 [(8, 0, 96)] = true := by decide +kernel
theorem eLeQn : eOk (sLeQ wLe.S0) le lq [.out] 8 [] wLe.S0 [(8, 0, 96)] = true := by decide +kernel
theorem eLeFo : eOk ([]) le fr [] 8 [] wLe.S1 [(8, 0, 96)] = true := by decide +kernel
theorem eLeQo : eOk (sLeQ wLe.S1) le lq [.out] 8 [] wLe.S1 [(8, 0, 96)] = true := by decide +kernel
theorem vLeN : prodOk wLe.S0 .mm4 (fun j ↦ .var (74 + j)) (fun _ ↦ .var 70) = true := by decide +kernel
theorem vLeO : prodOk wLe.S1 .mm4 (fun j ↦ .var (74 + j)) (fun _ ↦ .var 70) = true := by decide +kernel
theorem vLk : accOk wLk.S0 = true := by heavy_decide
theorem vLeN' : outOk wLe.S0 false = true := by decide +kernel
theorem vLeO' : outOk wLe.S1 true = true := by decide +kernel

end

end ProverAsm.Bus.X64.LeafFill
