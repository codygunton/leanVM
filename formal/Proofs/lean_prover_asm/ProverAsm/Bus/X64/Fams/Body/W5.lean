module

public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-! # `fold_and_message_scalar`'s task: a row's fold, walk 5, from `c323` to the next row or `nx`

The row's scalars stored at region 17 (`[(17, 0, 96)]` among the writes); the next row's output
(ghost 58), left half (59) and right half (57) new regions (`σRf`). -/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wB5 := run code jumpTargets cuts c323.i c323.S

@[expose] public section

/-- A row's writes: the local area's first 712 bytes, the row's output. -/
def limR : List (Nat × Nat × Nat) := [(7, 0, 712), (17, 0, 96)]

theorem eB5r : edgeOk2 σRf c323 fo 17 wB5.S1 limR = true := by heavy_decide

theorem eB5n : edgeOk2 σN c323 nx 17 wB5.S2 limR = true := by heavy_decide

/-- The ghosts of the row's twelve stored words, in order. -/
def stG : List Nat := [208, 209, 210, 211, 400, 401, 402, 403, 404, 405, 406, 407]

/-- The row's words stored at region 17, word `j` the ghost `stG[j]`, on the way to the next row
and to `nx`. -/
theorem sB5 : ((List.range 12).all fun j => (List.range 8).all fun t =>
    findWrite 17 (8 * j + t) wB5.S1.mem == some (.var (stG.getD j 0), t) &&
      findWrite 17 (8 * j + t) wB5.S2.mem == some (.var (stG.getD j 0), t)) = true := by heavy_decide

end

end ProverAsm.Bus.X64.Fams
