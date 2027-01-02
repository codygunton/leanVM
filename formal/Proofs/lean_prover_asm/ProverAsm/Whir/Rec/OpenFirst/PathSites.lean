module

public import ProverAsm.Whir.Rec.OpenFirst.Once
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The openings of level 0: the calls of the loop over the tree's levels (x86-64)
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open

public section

theorem site_digest : (4123, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem callee_grow : ProverX64V3Clmul.Runtime.VecVecU8GrowOne.entryLabel ∈ recCallees := callee_of_site 4135 (by decide +kernel) (by decide +kernel)

end

end ProverAsm.Whir.Rec.OpenFirst
