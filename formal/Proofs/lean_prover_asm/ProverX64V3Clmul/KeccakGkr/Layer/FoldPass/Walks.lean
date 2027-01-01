module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12

/-!
# `Round::fold`'s pass closure: the walks between its cuts (x86-64)

Each walk from a cut (`FoldPass.Cuts`) to the next cuts, calls and stops, checked by the kernel, and
the checks of its edges: the prologue to `c13`, `__tls_get_addr`'s call to `c14`, the thread's
`WORKER_ID` (`c16`) and the worker's slot (`c17`). From `c17` the walk reaches a panic (an empty
chunk), the empty slot's initialization (`1019`), the claim's tasks (`33`) or the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w13 := run code (jumpTable code) cuts c13.i c13.S
sym_walk w14 := run code (jumpTable code) cuts c14.i c14.S
sym_walk w16 := run code (jumpTable code) cuts c16.i c16.S
sym_walk w17 := run code (jumpTable code) cuts c17.i c17.S

theorem wEntry_edge : edgeOkF 18 σ13 entry c13 5 wEntry.S0 [(0, 0, 1520)] = true := by
  decide +kernel

theorem wEntry_cov : (entry.dirty ++ [(0, 0, 1520)]).all (covered σ13 [] entry c13) = true := by
  decide +kernel

theorem w13_call : callOk2 [] [(.rax, 29)] [] c13 c14 6 w13.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

theorem w13_cov :
    (c13.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 29)] []) c13 c14) = true := by
  decide +kernel

theorem w14_edge : edgeOkF 18 σ16 c14 c16 6 w14.S0 [] = true := by decide +kernel

theorem w14_cov : c14.dirty.all (covered σ16 [] c14 c16) = true := by decide +kernel

theorem w16_edge : edgeOkF 18 σ17 c16 c17 7 w16.S0 [] = true := by decide +kernel

theorem w16_cov : c16.dirty.all (covered σ17 [] c16 c17) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
