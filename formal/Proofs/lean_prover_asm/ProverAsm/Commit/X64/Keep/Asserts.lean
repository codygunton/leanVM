module

public import ProverAsm.Commit.X64.Keep.NewArgs
public import ProverAsm.Commit.X64.Keep.PlanArith
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.Mono

/-!
# The block's rows are a power of two

`popcnt_pow`: a power of two has one bit set, as the code's `popcnt` tests it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem popcnt_pow : ∀ k < 64,
    CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ k))) (BitVec.ofNat 64 1) = true := by
  decide +kernel

end

end ProverAsm.Commit.X64.Keep
