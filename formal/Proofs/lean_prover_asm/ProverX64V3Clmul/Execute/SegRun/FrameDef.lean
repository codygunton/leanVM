module

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import ProverX64V3Clmul.Runtime.Common

/-!
# An address in a range (x86-64)

The declarations that `ProverX64V3Clmul.Execute.SegRun.Frame` states, without that module's other imports.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

/-- A byte of a range is its base plus an offset below its length. -/
theorem inRange_addr {b q : BitVec 64} {n : Nat} (h : InRange b n q) :
    ∃ i < n, q = b + BitVec.ofNat 64 i :=
  ⟨(q - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

end

end ProverX64V3Clmul.Execute.SegRun
