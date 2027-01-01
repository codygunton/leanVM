module

public import ProverAsm.Bus.X64.VFold.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Call
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the exit's walks

From `x0` (`wX0`) the code zeroes the result (region 1, 288 bytes) and copies the message at 3232
to 1664 (`memcpy`, 512 bytes), to `x1c`. From `x1c` (`wX1`) it calls `flush` on the copy, to `x2c`.
From `x2c` (`wX2`) it stores the copy's total (ghosts 148 to 159) at the result's `96 t`, pops the
frame and returns. The cuts after the calls are `Cuts.x1` and `Cuts.x2` with the result's zeros
(`zeroW`) and, at `x1c`, the copy's words as ghosts: the sums and totals 100 to 159, the block 161,
the `SplitEq`'s address 160.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- The result's 288 bytes zero. -/
def zeroW : List Write := (List.range 36).map fun j => ⟨1, 8 * j, 8, .lit 0⟩

/-- The message's copy at 1664 as ghosts: its sums and totals (100 to 159), its block (161), its
`SplitEq`'s address (160). -/
def cpW : List Write :=
  (List.range 60).map (fun j => ⟨8, 1664 + 8 * j, 8, .var (100 + j)⟩) ++
    [⟨8, 2144, 8, .var 161⟩, ⟨8, 2152, 8, .var 160⟩]

/-- After the copy (directive 3034): R14 the copy, RBX the result; to `flush`. -/
def x1c : Cut2 := { x1 with words := pushW ++ gotW ++ [⟨8, 776, 8, .var 36⟩] ++ cpW ++ zeroW }

/-- After `flush` (directive 3036): the copy's total (ghosts 148 to 159), the result zero. -/
def x2c : Cut2 := { x2 with words := x2.words ++ zeroW }

/-- `memcpy`'s results: the copy's words. -/
def resCp : List (Nat × Nat × Nat) :=
  (List.range 60).map (fun q => (8, 1664 + 8 * q, 100 + q)) ++ [(8, 2144, 161), (8, 2152, 160)]

/-- `flush`'s results: the copy's total. -/
def resT : List (Nat × Nat × Nat) := (List.range 12).map fun j => (8, 2048 + 8 * j, 148 + j)

/-- A store's value at the tree `n / 3`: each test of ghost 36 (`3 t`) against a literal decided. -/
def fix36 (n : Nat) : Sym → Sym
  | .ite (.cmp .eq .W64 (.var 36) (.lit c)) a b =>
    if c % 18446744073709551616 = n % 18446744073709551616 then fix36 n a else fix36 n b
  | s => s

/-- The result's word `w` at tree `t`: the total's word `w - 12 t` in the tree's 96 bytes, else the
word before. -/
def resV (t w : Nat) : Sym := if 12 * t ≤ w ∧ w < 12 * t + 12 then .var (148 + (w - 12 * t)) else .load 1 (8 * w) 8

end

sym_walk wX0 := run code jumpTargets cuts x0.i x0.S
sym_walk wX1 := run code jumpTargets cuts x1c.i x1c.S
sym_walk wX2 := run code jumpTargets cuts x2c.i x2c.S

public section

theorem x0_regs : wX0.S0.reg .rdi = some (.ptr 8 1664) ∧ wX0.S0.reg .rsi = some (.ptr 8 3232) ∧
    wX0.S0.reg .rdx = some (.lit 512) ∧ wX0.S0.reg .rsp = some (.ptr 8 (-8)) := by
  decide +kernel

/-- The walk to `memcpy` zeroes the result and leaves the message. -/
theorem x0_zero : ∀ o < 288, findWrite 1 o wX0.S0.mem = some (.lit 0, o % 8) := by
  decide +kernel

theorem x0_free : ∀ o < 496, findWrite 8 (3232 + o) wX0.S0.mem = none := by
  decide +kernel

theorem x0_x1 : callOk2 [] [] resCp x0 x1c 11 wX0.S0 ([(1, 0, 288)] ++ dirtyC) [(8, 1664, 1664 + 512)] [] = true ∧
    (x0.dirty ++ dirtyB ++ ([(1, 0, 288)] ++ [(8, 1664, 1664 + 512)])).all
      (covered [] (exOf [] resCp) x0 x1c) = true := by
  decide +kernel

theorem x1_regs : wX1.S0.reg .rdi = some (.ptr 8 1664) ∧ wX1.S0.reg .rsp = some (.ptr 8 (-8)) := by
  decide +kernel

theorem x1_free : ∀ o < 496, findWrite 8 (1664 + o) wX1.S0.mem = none := by
  decide +kernel

theorem x1_x2 : callOk2 [] [] resT x1c x2c 11 wX1.S0 dirtyC [(8, 1664, 1664 + 480)] [] = true ∧
    (x1c.dirty ++ dirtyB ++ [(8, 1664, 1664 + 480)]).all (covered [] (exOf [] resT) x1c x2c) = true := by
  decide +kernel

theorem x2_exit : exitOk 48 x2c.toCut wX2.S0 (.var 16) (dirtyB ++ [(1, 0, 288)]) = true := by
  decide +kernel

/-- The result's stores at the exit, tree by tree. -/
theorem x2_stores : ∀ t < 3, ∀ w < 36, ∀ b < 8,
    (findWrite 1 (8 * w + b) wX2.S0.mem).map (fun p => (fix36 (3 * t) p.1, p.2)) = some (resV t w, b) := by
  decide +kernel

end

end ProverAsm.Bus.X64.VFold
