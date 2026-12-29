module

public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Elf.X64.Sym.Cfg.NoNew
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame
public import Elf.X64.Sym.Cfg.AccRo
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
public import ProverX64V3Clmul.Field.Inv.Call

/-!
# Part of `Keep` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.Extend.Keep`:
`add_off`.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

theorem add_off (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end ProverX64V3Clmul.Hints.ExtendProof
