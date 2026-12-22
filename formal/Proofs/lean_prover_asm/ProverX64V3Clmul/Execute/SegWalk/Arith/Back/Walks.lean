module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`: the walk from the entry

`wX` from `entry` to the tag's branch: `XOR`'s leaf at `reads`' entry (`S0`, the tag zero) and
`MUL`'s at the back-solve (`S1`, 4576), both with the three stores. The leaves' checks are here
(`heavy_decide`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wX := run code jt [8895, 4576] entry.i entry.S

public section

/-- `XOR`'s leaf: the stores within `limX`, RSP, R12, RBP and R10 as at the entry. -/
theorem ok_X : writesWithin wX.S0 limX = true ∧ wX.S0.reg .rsp = some (.ptr 0 8) ∧
    wX.S0.reg .r12 = some (.var 12) ∧ wX.S0.reg .rbp = some (.var 7) ∧
    wX.S0.reg .r10 = some (.var 10) := by heavy_decide

/-- `aa`'s store at `32(%rsp)`: R12's low `u32`. -/
theorem ok_X_aa : ∀ i < 8, findWrite 0 (40 + i) wX.S0.mem = some (.un .trunc .W32 (.var 12), i) := by
  heavy_decide

/-- `ab`'s store at `24(%rsp)`: RBP's low `u32`. -/
theorem ok_X_ab : ∀ i < 8, findWrite 0 (32 + i) wX.S0.mem = some (.un .trunc .W32 (.var 7), i) := by
  heavy_decide

/-- `ac`'s store at `96(%rsp)`: the low `u32` of the word at `48(%rsp)`. -/
theorem ok_X_ac :
    ∀ i < 8, findWrite 0 (104 + i) wX.S0.mem = some (.un (.bytes 0 4) .W64 (.var 34), i) := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
