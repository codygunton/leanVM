module

public import ProverAsm.Bus.X64.VFold.Cuts
public import ProverAsm.Bus.X64.VFold.Local
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.VFold.Local

/-!
# `vertical::fold`'s task: the stores at `ms` and their edges

From `ms` the code streams the folded group's 48 vectors to its output (region 15, `vmovntdq`),
then goes to the next group (`h`) or, the last done, to the exit (`x0`), both leaves of one state
(`wMs.S0`). Its checks: it writes the output's byte `8 q + t` as byte `t` of ghost `200 + q` (`msStores`),
and its edge (`ms_h`, `ms_x0`), its writes in the frame, the local area and the output.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wMs := run code jumpTargets cuts ms.i ms.S

/-- The next group: `g + 1`, `3072 (g + 1) + 1360`, `3072 (g + 1) + 2896`. -/
def σNx : List (Nat × Sym) :=
  [(31, .bin .add .W64 (.var 31) (.lit 1)), (34, .bin .add .W64 (.lit 3072) (.var 34)),
    (35, .bin .add .W64 (.lit 3072) (.var 35))]

/-- The output's 1536 bytes: the leaf's writes there are the folded group's words. -/
def outStores (Sy : SState) : Bool :=
  (List.range 192).all fun q => (List.range 8).all fun t =>
    findWrite 15 (8 * q + t) Sy.mem == some (.var (200 + q), t)

/-- The ranges a leaf from `ms` writes: the frame, the local area, the output. -/
def dirtyO : List (Nat × Nat × Nat) := dirtyB ++ [(15, 0, 1536)]

end

public section

theorem ms_x0 : edgeOk2 σNx ms x0 11 wMs.S0 dirtyO = true := by heavy_decide

theorem ms_h : edgeOk2 σNx ms h 15 wMs.S0 dirtyO = true := by heavy_decide

theorem msStores : outStores wMs.S0 = true := by heavy_decide

end

end ProverAsm.Bus.X64.VFold
