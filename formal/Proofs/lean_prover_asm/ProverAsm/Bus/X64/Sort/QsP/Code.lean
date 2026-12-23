module

public import ProverAsm.Bus.X64.Sort.QsP.Facts
public import ProverAsm.Bus.X64.Sort.QsL.Entry

/-!
# `quicksort<(usize, Placement)>`'s code as a Lomuto `quicksort`

`CP`: the ingested code, its jump table, the small sort's label and the walks from `QsP.Walks` with their checks.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05

set_option Elab.async false

@[expose] public section

/-- The code. -/
def CP : QsL.Code sP where
  code := code
  jt := jumpTable code
  smallL := smallSortLabel
  wE := ⟨wEntry.S0, wEntry.S1, wEntry, okELp, okESmall, regsE1.1, regsE1.2⟩

end

end ProverAsm.Bus.X64.Sort.QsP
