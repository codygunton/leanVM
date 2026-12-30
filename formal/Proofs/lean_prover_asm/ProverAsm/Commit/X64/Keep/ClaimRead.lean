module

public import Mathlib.Data.List.Dedup
public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegXadd
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Heavy
import ProverAsm.Heavy

/-!
# The length of the round constants

`rcBytes_length`: `RC` has the bytes of 24 words.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The read bytes -/

theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel

end

end ProverAsm.Commit.X64.Keep
