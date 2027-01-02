module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverX64V3Clmul.Field.Powers.Mul
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverX64V3Clmul.Field.Powers.Mul
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The round polynomial at the challenge (4697 to 1303 or 5066): the walks

The code evaluates the polynomial by Horner's rule, then multiplies the challenges' product `k` by the challenge: five products of `F192`, in line. Each product is cut in two: the three double words of the product, then their reduction.

Ghost 17 of a template is the frame's start, 18 is RBP. The others are as in `Field.Powers`: 22 to 24 the limbs of the challenge, 25 to 27 those of the other factor, 31 and 32 the low words of the first two double words, 33 and 34 their
high words, 35 and 36 the third double word. 37 to 39 are the limbs of the coefficient that is added.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Eval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The challenge in the four registers of a product. -/
abbrev chalV : List (RegMm × List Sym) :=
  [(.mm10, [.var 22, .var 23]), (.mm0, [.var 24, .var 24]), (.mm1, [.var 24, xr (.var 22) (.var 23)]), (.mm2, [xr (.var 22) (.var 24), xr (.var 23) (.var 24)])]

/-- **The challenge in the frame** (4697). -/
def chalT : Cut2 where
  i := 4697
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 1952 (.var 23), fw 1824 (.var 22), fw 1632 (.var 24), fw 2272 (.var 22), fw 2280 (.var 23)]
  bounds := frameBounds [(2272, 16)]

/-- **A product's double words**: the low words of the first two in `lo`, their high words in `hi`, the third in `mm3`. The coefficient to add is at `o` and at `o2`. -/
def redT (i : Nat) (lo hi : RegMm) (o o2 : Nat) : Cut2 where
  i := i
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := chalV ++ [(lo, [.var 31, .var 32]), (hi, [.var 33, .var 34]), (.mm3, [.var 35, .var 36])] ++ [(.mm9, tableLanes)]
  words := [fw o (.var 37), fw (o + 8) (.var 38), fw o2 (.var 39)]
  bounds := frameBounds []

/-- **The first product's**: the code loads the table of the reduction here. -/
def red1T : Cut2 where
  i := 4721
  rs := [(17, 3848), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := chalV ++ [(.mm4, [.var 31, .var 32]), (.mm5, [.var 33, .var 34]), (.mm3, [.var 35, .var 36])]
  words := [fw 1664 (.var 37), fw 1672 (.var 38), fw 2304 (.var 39), ⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩]
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds [] ++ [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)]
  ro := [1]

/-- **A product's first factor** is in `mm3` and RAX. -/
def mulT (i : Nat) : Cut2 where
  i := i
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 27)]
  vregs := chalV ++ [(.mm3, [.var 25, .var 26]), (.mm9, tableLanes)]
  words := []
  bounds := frameBounds []

/-- **The value's last product** (4851). Ghosts: 37 and 38 the low limbs of the constant coefficient, 25 to 27 the limbs of `k`. -/
def lastT : Cut2 where
  i := 4851
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := chalV ++ [(.mm6, [.var 31, .var 32]), (.mm4, [.var 33, .var 34]), (.mm3, [.var 35, .var 36]), (.mm9, tableLanes)]
  words := [fw 1984 (.var 37), fw 1992 (.var 38), fw 1888 (.var 25), fw 1896 (.var 26), fw 2048 (.var 27), fw 2056 (xr (.var 25) (.var 26)), fw 2080 (xr (.var 25) (.var 27)), fw 2088 (xr (.var 26) (.var 27))]
  bounds := frameBounds [(192, 16), (1888, 16), (2080, 16), (2048, 16)]

/-- **The product for `k`** (4884). Ghosts: 40 the looked up word of the value's third double word, 41 and 42 that double word, 39 the constant coefficient's high limb, 43 the round, 44 the number of rounds. -/
def doneT : Cut2 where
  i := 4884
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 40), (.rax, .var 41), (.rdx, .var 42)]
  vregs := [(.mm3, [.var 31, .var 32]), (.mm0, [.var 33, .var 34]), (.mm2, [.var 35, .var 36]), (.mm9, tableLanes)]
  words := [fw 1928 (.var 43), fw 2016 (.var 39), fw 632 (.var 44)]
  bounds := frameBounds [(1888, 16)]

sym_walk wChal := run code jumpTargets [4721] chalT.i chalT.S
sym_walk wRed1 := run code jumpTargets [4745] red1T.i red1T.S
sym_walk wMul2 := run code jumpTargets [4765] (mulT 4745).i (mulT 4745).S
sym_walk wRed2 := run code jumpTargets [4788] (redT 4765 .mm6 .mm4 2336 2368).i (redT 4765 .mm6 .mm4 2336 2368).S
sym_walk wMul3 := run code jumpTargets [4808] (mulT 4788).i (mulT 4788).S
sym_walk wRed3 := run code jumpTargets [4831] (redT 4808 .mm6 .mm4 2400 2432).i (redT 4808 .mm6 .mm4 2400 2432).S
sym_walk wMul4 := run code jumpTargets [4851] (mulT 4831).i (mulT 4831).S
sym_walk wLast := run code jumpTargets [4884] lastT.i lastT.S
sym_walk wDone := run code jumpTargets [1303, 5066] doneT.i doneT.S

end

end ProverAsm.Bus.X64.Table.Prove.Eval
