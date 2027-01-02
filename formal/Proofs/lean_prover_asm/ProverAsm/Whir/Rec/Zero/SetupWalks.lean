module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts

/-!
# The setup before the levels: its walks (x86-64)

After the last free of the rounds of level `0` (directive 2123) the code puts the sizes, the words of the committed witness and four vector constants into the frame, and comes to block `_343`
(directive 2453). The straight line is walked in six parts, so that no part reads two constants: of the constants' places only that each is read-only data is known, not that two are apart.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The words of the `ProverData`, region `r` of a template, those from byte 8 on: word `j` is variable `30 + j`. -/
def dataW (r : Nat) : List Write := (List.range 20).map fun j ↦ ⟨r, 8 * (j + 1), 8, .var (31 + j)⟩

/-- Directive 2123: the buffers are freed. Variable 18 is the `ProverData`, 19 to 21 the levels' number, the rows' logarithm and the number of lanes without one. -/
def atS : Cut2 where
  i := 2123
  rs := [(17, 7832), (18, 168)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 8)]
  words := [fw 928 (.var 19), fw 680 (.var 20), fw 160 (.var 21), fw 544 (.ptr 1 0)] ++ dataW 1
  bounds := [alignFactAt 0 2920 16, alignFactAt 0 2904 16, alignFactAt 0 2888 16]

sym_walk wS := run code [] [2174] atS.i atS.S

/-- Directive 2174: `63` goes to the lanes of a register. -/
def atC0 : Cut2 where
  i := 2174
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .lit 63⟩]
  labels := [(".LCPI660_6", 1)]

sym_walk wC0 := run code [] [2175] atC0.i atC0.S

/-- Another constant `v`, at the label `l`, goes to the frame: directive `i`. -/
def atC (i : Nat) (l : Label) (v : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .lit v⟩]
  vregs := [(.mm0, [.lit 63, .lit 63, .lit 63, .lit 63])]
  labels := [(l, 1)]

sym_walk wC1 := run code [] [2177] (atC 2175 ".LCPI660_3" 4).i (atC 2175 ".LCPI660_3" 4).S
sym_walk wC2 := run code [] [2179] (atC 2177 ".LCPI660_4" 8).i (atC 2177 ".LCPI660_4" 8).S
sym_walk wC3 := run code [] [2181] (atC 2179 ".LCPI660_5" 12).i (atC 2179 ".LCPI660_5" 12).S

/-- Directive 2181: the rest of the setup. Variable 18 is the `ProverData`, 19 the configuration; 22 to 27 words of the frame, 28 and 29 words of the configuration. -/
def atE : Cut2 where
  i := 2181
  rs := [(17, 7840), (18, 168), (19, 64)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]
  words := [fw 2072 (.ptr 2 0), fw 7824 (.var 22), fw 2064 (.var 23), fw 88 (.var 24), ⟨2, 48, 8, .var 28⟩, ⟨2, 56, 8, .var 29⟩] ++ dataW 1
  vregs := [(.mm0, [.lit 63, .lit 63, .lit 63, .lit 63])]

sym_walk wE := run code [(2245, 2453)] [2246, 2453] atE.i atE.S

end

end ProverAsm.Whir.Rec.Zero
