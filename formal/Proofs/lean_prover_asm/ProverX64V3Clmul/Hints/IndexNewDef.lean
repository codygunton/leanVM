module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.Cfg.NoNew
public import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame
public import Elf.X64.Sym.Cfg.AccRo
public import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew

/-!
# Part of `IndexNew` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.IndexNew`:
`eq_add_of_inRange`.
-/

namespace ProverX64V3Clmul.Hints.IndexNewProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.IndexNew
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A byte of the `n` bytes from `p` is one of them. -/
theorem eq_add_of_inRange {p q : BitVec 64} {n : Nat} (h : InRange p n q) :
    q = p + BitVec.ofNat 64 (q - p).toNat ∧ (q - p).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

end

end ProverX64V3Clmul.Hints.IndexNewProof
