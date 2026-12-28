module

public import ProverX64V3Clmul.Hints.DlogAll
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss

/-!
# The g-power table's functions are placed

`HintsPlaced`: the code of `GPow`'s and `Index`'s functions, of `bounded_dlog` with `TABLE`'s initializer, and of
what they call in the program. A part of the image's placement.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64

@[expose] public section

/-- **The code of the g-power table** is in the program. -/
structure HintsPlaced [Host] : Prop extends DlogPlaced where
  find : ∃ k, Placed ProverX64V3Clmul.Execute.GPowFind.code k
  logMiss : ∃ k, Placed ProverX64V3Clmul.Execute.GPowLogMiss.code k

end

end ProverX64V3Clmul.Hints
