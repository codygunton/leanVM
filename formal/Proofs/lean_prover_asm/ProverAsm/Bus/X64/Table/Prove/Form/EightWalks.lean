module

public import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The vector search for the left factor (428 to 496 or 505): the walks

Four of the lanes' counts are in YMM1, four in YMM2, their columns in YMM0 and YMM3. Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **Nine columns or more**: the vector registers are set. Region 1 is the first count, region 2 the constant of the first four columns. -/
def eight0T : Cut2 where
  i := 428
  rs := [(17, 3848), (19, 8), (21, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 27), (.rax, .var 20), (.rsi, .var 31), (.rdi, .var 33)]
  words := [fw 192 (.ptr 1 0)] ++ lanes4 (fun j ↦ ⟨2, 8 * j, 8, .lit (j + 1)⟩) ++ lanes4 (fun j ↦ fw (896 + 8 * j) (.lit 4)) ++ lanes4 (fun j ↦ fw (1024 + 8 * j) (.lit (2 ^ 63))) ++ lanes4 fun j ↦ fw (1440 + 8 * j) (.lit 8)
  labels := [(".LCPI336_0", 2)]
  bounds := alignFactAt 2 0 32 :: frameBounds [(896, 32), (1024, 32), (1440, 32)]
  ro := [1, 2]

/-- **Eight columns are compared**, each in its lane. Region 1 are their counts. Ghosts: 21 the counts' buffer, 22 the columns before these, 23 those of all turns, 24 and 25 the number of columns less one and the number; 30 to 37 the lanes'
columns, 40 to 47 their counts, 50 to 53 the first four of the eight columns, 54 to 61 the eight counts. -/
def eightT : Cut2 where
  i := 441
  rs := [(17, 3848), (19, 64)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rax, .var 22), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25)]
  vregs := [(.mm0, lanes4 fun j ↦ .var (30 + j)), (.mm3, lanes4 fun j ↦ .var (34 + j)), (.mm1, lanes4 fun j ↦ .var (40 + j)), (.mm2, lanes4 fun j ↦ .var (44 + j)), (.mm4, lanes4 fun j ↦ .var (50 + j)),
    (.mm11, lanes4 fun _ ↦ .lit 4), (.mm12, lanes4 fun _ ↦ .lit (2 ^ 63)), (.mm13, lanes4 fun _ ↦ .lit 8)]
  words := (List.range 8).map (fun j ↦ ⟨1, 8 * j, 8, .var (54 + j)⟩)
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, -8)]
  ro := [1]

/-- **The eight lanes are left** (459). Ghosts: as at a turn; 21 is the counts' buffer. -/
def topT : Cut2 where
  i := 459
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25)]
  vregs := [(.mm0, lanes4 fun j ↦ .var (30 + j)), (.mm3, lanes4 fun j ↦ .var (34 + j)), (.mm1, lanes4 fun j ↦ .var (40 + j)), (.mm2, lanes4 fun j ↦ .var (44 + j)), (.mm12, lanes4 fun _ ↦ .lit (2 ^ 63))]
  words := []

/-- **The greatest count is known**, in RAX (472). Ghosts: 20 it, 22 the word at 152, the others as before. -/
def pickT : Cut2 where
  i := 472
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rdx, .var 21), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25)]
  vregs := topT.vregs
  words := [fw 152 (.var 22)]

/-- The code's blend: `y` where `c`, else `x`. -/
def blS (c : SBool) (x y : Sym) : Sym := .ite (.cmp .ult .W64 (.ite c (.lit 18446744073709551615) (.lit 0)) (.lit (2 ^ 63))) x y
/-- A word with its sign flipped, and back. -/
def sgS (x : Sym) : Sym := .bin .add .W64 (.bin .xor .W64 (.lit (2 ^ 63)) x) (.lit (2 ^ 63))
/-- Is `x` less than `y`? -/
def ltS (x y : Sym) : SBool := .cmp .ult .W64 (sgS x) (sgS y)
/-- The greater one. -/
def mxS (x y : Sym) : Sym := blS (ltS y x) y x
/-- The greater one, by `cmova`. -/
def mvS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y
/-- The greatest of four, as the code takes it. -/
def fourS (x : Nat → Sym) : Sym := mvS (mxS (x 0) (x 2)) (mxS (x 1) (x 3))
/-- Lane `j`'s column, if its count is the greatest: of the last four, and then of all eight. -/
def hiS (j : Nat) : Sym := .bin .and .W64 (.ite (.cmp .eq .W64 (.var (44 + j)) (.var 20)) (.lit 18446744073709551615) (.lit 0)) (.var (34 + j))
def loS (j : Nat) : Sym := blS (.cmp .eq .W64 (.var (40 + j)) (.var 20)) (hiS j) (mxS (.var (30 + j)) (hiS j))

/-- The lanes of the vector registers at a leaf. -/
def vregsAt (S : SState) (l : List (RegMm × List Sym)) : Bool := l.all fun p ↦ decide (S.vreg p.1 = some p.2)

/-- The registers after eight columns. -/
def turnV : List (RegMm × List Sym) :=
  [(.mm0, lanes4 fun j ↦ blS (ltS (.var (54 + j)) (.var (40 + j))) (.var (50 + j)) (.var (30 + j))), (.mm3, lanes4 fun j ↦ blS (ltS (.var (58 + j)) (.var (44 + j))) (.bin .add .W64 (.lit 4) (.var (50 + j))) (.var (34 + j))),
    (.mm1, lanes4 fun j ↦ mxS (.var (40 + j)) (.var (54 + j))), (.mm2, lanes4 fun j ↦ mxS (.var (44 + j)) (.var (58 + j))), (.mm12, lanes4 fun _ ↦ .lit (2 ^ 63))]

sym_walk wEight0 := run code jumpTargets [441] eight0T.i eight0T.S
sym_walk wEight := run code jumpTargets [441, 459] eightT.i eightT.S
sym_walk wTop := run code jumpTargets [472] topT.i topT.S
sym_walk wPick := run code jumpTargets [496, 505] pickT.i pickT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
