module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
public meta import ProverAsm.Bus.X64.Products.Two.RunsCuts

/-!
# A step of two levels: the room for the challenges (2665 to 2689 or 2773)

| cut | directive | state |
|---|---|---|
| `atRoom` | 2665 | the number of the rounds is at 2288; `malloc` of a scalar for each |
| `atGiven` | 2674 | its answer |
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit

set_option Elab.async false

@[expose] public section

/-- **The room for the challenges**: ghost 20 is the number of levels left, ghost 21 the number of rounds, ghost 22 the depth. Region 1 is the GOT slot of `malloc`. -/
def atRoom : Cut2 where
  i := 2665
  rs := [(17, frameSize), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := [⟨1, 0, 8, .label "malloc"⟩, fw 2288 (.var 21), fw 2608 (.lit 384307168202282325), fw 120 (.var 22)]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]
  ret := 2674

/-- **`malloc`'s answer** is ghost 23. -/
def atGiven : Cut2 where
  i := 2674
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20), (.rax, .var 23)]
  words := [fw 2288 (.var 21), fw 120 (.var 22)]
  ret := 8692

end

end ProverAsm.Bus.X64.Products.Two
