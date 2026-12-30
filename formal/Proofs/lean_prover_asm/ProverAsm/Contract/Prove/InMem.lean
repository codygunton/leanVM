module

public import ProverAsm.Contract.Prove.FirstCall
import all ProverAsm.Contract.Prove.FirstCall
import ProverAsm.Heavy

/-!
# The input's areas that are in memory

`InMem R d` has the bytes of `R` that are data memory in `d`. `InMem.area`: they are bytes of `R`, for a package that does not see the definition.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64

/-- A byte of the areas that is in memory is a byte of the areas. -/
public theorem InMem.area {R : BitVec 64 → Prop} {d : DataMem} {p : BitVec 64} (h : InMem R d p) : R p := h.1

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.InMem.area
