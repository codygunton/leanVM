module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Heavy

/-!
# The library of `prove`

`ProveLibraryDf`: the library's contracts, with `LibDf` (`bcmp` and the two setups return with the direction flag clear), and the stacks.

**The facts are assumptions on the process.** Nothing here shows them for glibc.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (LibDf)

@[expose] public section

/-- **The library's contracts and the stacks.** `df`: `bcmp` and the two setups return with the direction flag clear. -/
structure ProveLibraryDf [Host] (rt : Runtime) (S Sw So : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  contracts : RuntimeContracts rt rt.budget Sw tb cell off
  df : LibDf rt rt.budget tb off
  build : rt.budget + 128448 ≤ S
  layout : 2 * rt.budget + 9936 ≤ S
  once : So + 1696 ≤ S
  worker : rt.budget + 51888 ≤ Sw

end

end ProverAsm.Contract.Prove.EntryImage
