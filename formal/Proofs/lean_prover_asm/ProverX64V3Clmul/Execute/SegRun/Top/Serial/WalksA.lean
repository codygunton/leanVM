module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksN
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksN
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): iteration 1's first allocation, the walk

The walk from `w2n` (126) to `malloc(8 len)`, the block of iteration 1's cursors, which returns at
`a1m` (139), and its leaf checked.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- The stream's length as `cmoveq` leaves it: `0` if its entries' pointer (55) is null. -/
def lenSym : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.var 55) (.var 55)) (.lit 0)) (.var 55) (.var 56)

/-- What the call's leaf writes: the return address, the spills. -/
def limM : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 24, 40), (0, 112, 128), (0, 208, 216)]

end

sym_walk wW2n := run code jt [139] w2n.i w2n.S

public section

/-- **`malloc`'s call leaf** (138). -/
theorem w2n_leaf : writesWithin wW2n.S0 limM = true ∧ wW2n.S0.reg .rsp = some (.ptr 0 0) ∧
    wW2n.S0.reg .rdi = some (.bin .mul .W64 (.var 64) (.lit 8)) ∧
    callOk2 [(57, lenSym)] [(.rax, 65)] [] w2n a1m 13 wW2n.S0 limM [] [] = true ∧
    (w2n.dirty ++ limM ++ []).all (covered [(57, lenSym)] (exOf [(.rax, 65)] []) w2n a1m) = true := by
  decide +kernel

theorem limM_fr : Prep.FrLim limM := by decide

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
