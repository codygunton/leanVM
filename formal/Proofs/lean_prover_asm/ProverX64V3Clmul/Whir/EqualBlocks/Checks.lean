module

public import ProverX64V3Clmul.Whir.EqualBlocks.Cuts
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Closure0
public meta import ProverX64V3Clmul.Whir.EqualBlocks.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Closure0

/-!
# `equal_blocks`' job: the code between the cuts

The walks (`w…`), the ghosts that an edge sets (`σ…`), and what the kernel checks of them: the edges (`k…`) and the call of `bcmp` (`kC`).
-/

namespace ProverX64V3Clmul.Whir.EqualBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC)
open ProverX64V3Clmul.Whir.Slots (limC regsC)

@[expose] public section

sym_walk_shared wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk_shared wH := run code (jumpTable code) cuts cH.i cH.S
sym_walk_shared wR := run code (jumpTable code) cuts cR.i cR.S
sym_walk_shared wX := run code (jumpTable code) cuts cX.i cX.S

/-- The byte of the next task, and the next task. -/
def σE : List (Nat × Sym) := [(30, .bin .add .W64 (.var 24) (.var 4)), (40, .var 4), (41, .bin .shl .W64 (.var 4) (.lit 13))]
def σN : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.var 24) (.bin .add .W64 (.var 40) (.lit 1))), (40, .bin .add .W64 (.var 40) (.lit 1)), (41, .bin .add .W64 (.lit 8192) (.var 41))]

def byteA : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 24) (.var 40), 6, 0)]

/-- The frame and the task's byte. -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 64), (6, 0, 1)]

def ros : List (Nat × Nat) := [(5, 8), (20, 16), (21, 8), (22, 16), (23, 8)]

theorem rE : regsC 64 cE ros [] = true := by decide +kernel
theorem rH : regsC 64 cH ros [(30, 1)] = true := by decide +kernel
theorem rR : regsC 64 cR ros [(30, 1)] = true := by decide +kernel
theorem rX : regsC 64 cX ros [] = true := by decide +kernel

theorem kEH : edgeC σE cE cH 6 wE.S1 dirtyF dirtyF byteA = true := by decide +kernel
theorem kHX : edgeC [] cH cX 6 wH.S0 dirtyB dirtyF [] = true := by decide +kernel
theorem kHH : edgeC σN cH cH 6 wH.S0 dirtyB dirtyF byteA = true := by decide +kernel
theorem kRX : edgeC [] cR cX 6 wR.S0 dirtyB dirtyF [] = true := by decide +kernel
theorem kRH : edgeC σN cR cH 6 wR.S0 dirtyB dirtyF byteA = true := by decide +kernel
theorem kC : callOk2 [] [(.rax, 50)] [] cH cR 7 wH.S2 dirtyF [] [] = true := by decide +kernel
theorem kX : exitOk 64 cX.toCut wX.S0 (.var 16) dirtyF = true := by decide +kernel
theorem lE : limC 64 cE dirtyF dirtyF = true := by decide +kernel
theorem lH : limC 64 cH dirtyB dirtyF = true := by decide +kernel
theorem lH' : limC 64 cH dirtyF dirtyF = true := by decide +kernel
theorem lR : limC 64 cR dirtyB dirtyF = true := by decide +kernel
theorem lX : limC 64 cX dirtyF dirtyF = true := by decide +kernel
theorem kD : (cH.dirty ++ dirtyF ++ []).all (covered [] (exOf [(.rax, 50)] []) cH cR) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.EqualBlocks
