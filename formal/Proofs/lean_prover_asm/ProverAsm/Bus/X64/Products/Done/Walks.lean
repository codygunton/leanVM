module

public import ProverAsm.Bus.X64.Products.Kit.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3
public meta import ProverAsm.Bus.X64.Products.Kit.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The end of `prove_products_with` (1358 to the return): the walks

- `atDone` (1358): the walk over the steps is done. The code writes the result and calls the drop of the three trees' levels.
- `atFree i o p ret`: the copy of a list of runs is freed, if it is not empty: its length is at `o` and its address at `p`.
- `atRet` (1392): the six registers are restored.
-/

namespace ProverAsm.Bus.X64.Products.Done

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The walk over the steps is done.** Region 1 is the result. Ghosts: 19 RBP, 20 the point's capacity, 21 its address, 22 its length, 23 to 31 the limbs of the three values. -/
def atDone : Cut2 where
  i := 1358
  rs := [(17, frameSize), (18, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19), (.rax, .var 20), (.r15, .var 21)]
  words := [fw 80 (.var 22), fw 2912 (.ptr 1 0)] ++ (List.range 9).map fun i ↦ fw (2944 + 8 * i) (.var (23 + i))
  bounds := [2944, 2976].map fun o ↦ alignFactAt 0 (o + 8) 32
  ret := 1378

/-- **The copy of a list of runs** at the word `p`, its length at `o`: region 1 is the GOT slot of `free`. -/
def atFree (i o p ret : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19)]
  words := [⟨1, 0, 8, .label "free"⟩, fw o (.var 20), fw p (.var 21)]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- **The registers come back.** Region 1 is where the six registers were pushed, with the return address after them. -/
def atRet : Cut2 where
  i := 1392
  rs := [(17, frameSize), (18, 56)]
  regs := [(.rbp, .ptr 1 40)]
  words := [⟨1, 0, 8, .var 19⟩, ⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩]

def cuts : List Nat := [1382, 1387, 1392]

sym_walk wDone := run code jumpTargets cuts atDone.i atDone.S
sym_walk wFree0 := run code jumpTargets cuts (atFree 1378 1208 1720 1382).i (atFree 1378 1208 1720 1382).S
sym_walk wFree1 := run code jumpTargets cuts (atFree 1382 1200 480 1387).i (atFree 1382 1200 480 1387).S
sym_walk wFree2 := run code jumpTargets cuts (atFree 1387 2304 632 1392).i (atFree 1387 2304 632 1392).S
sym_walk wRet := run code jumpTargets cuts atRet.i atRet.S

end

end ProverAsm.Bus.X64.Products.Done
