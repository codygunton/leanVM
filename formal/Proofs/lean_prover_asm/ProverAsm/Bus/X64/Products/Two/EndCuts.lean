module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.PathWant
public import ProverAsm.Bus.X64.Products.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Path
public meta import ProverAsm.Bus.X64.Products.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# A step of two levels: the first messages go to their words and the weights are freed, the walks

From 5067 the code copies the three messages from 672 to the words that the rounds read (`messageOff`) and frees the three buffers of the `SplitEq` at 1216, each if it has a block. At 5159 the rounds start.
-/

namespace ProverAsm.Bus.X64.Products.Two.EndW

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Frame (messageOff)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The cuts where a walk stops. -/
def cuts : List Nat := [5145, 5151, 5157, 5159]

/-- The 36 words of the three messages at 672: word `i` is ghost `22 + i`. -/
def msgW : List Write := (List.range 36).map fun i ↦ fw (672 + 8 * i) (.var (22 + i))

/-- The ranges of the words that the rounds read. -/
def msgL : List (Nat × Nat) := messageOff.map fun o ↦ (o, o + 8)

/-- The three `free`s: of the low factors, with the copy of the messages before it, of the high ones, and of the low ones eight at a time. -/
def atLo : Cut2 := freeCut 5067 5145 1216 [] msgW
@[inherit_doc atLo] def atHi : Cut2 := freeCut 5145 5151 1240 [] []
@[inherit_doc atLo] def atLo8 : Cut2 := freeCut 5151 5157 1264 [] []

sym_walk wLo := run code jumpTargets cuts atLo.i atLo.S
sym_walk wHi := run code jumpTargets cuts atHi.i atHi.S
sym_walk wLo8 := run code jumpTargets cuts atLo8.i atLo8.S

/-- The rounds' count starts at zero. -/
def atZero : Cut2 where
  i := 5157
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

def wZero : List Want := [{ stop := some (.at 5159), regs := [(.rbx, .lit 0), (.rbp, .reg .rbp), (.r13, .reg .r13)] }]

/-- The words of the messages at a leaf. -/
def copied (S : SState) : Bool := (List.range 36).all fun i ↦ hasWord atLo S 0 (messageOff.getD i 0 + 8) (.var (22 + i))

end

public section

theorem lo_ok : (PathLeaf wLo.S0 8 msgL msgL = true ∧ PathLeaf wLo.S1 0 msgL msgL = true ∧ wLo.S1.reg .rdi = some (.var 21)) ∧ copied wLo.S0 = true ∧ copied wLo.S1 = true := by decide +kernel

theorem hi_ok : PathLeaf wHi.S0 8 [] msgL = true ∧ PathLeaf wHi.S1 0 [] msgL = true ∧ wHi.S1.reg .rdi = some (.var 21) := by decide +kernel

theorem lo8_ok : PathLeaf wLo8.S0 8 [] msgL = true ∧ PathLeaf wLo8.S1 0 [] msgL = true ∧ wLo8.S1.reg .rdi = some (.var 21) := by decide +kernel

theorem zero_ok : walkOk code jumpTargets cuts atZero wZero = true ∧ stays msgL wZero = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Two.EndW
