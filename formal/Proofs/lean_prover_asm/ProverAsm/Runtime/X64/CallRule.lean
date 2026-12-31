module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The calling rule at a call of the C library

A call site gives the rule (`CallRule`) through `CallRule.sub`, from its function's entry, or through `CallRule.of`, from the two facts. Both ask for the alignment of
RSP, which `CallRule` does not have yet. A proof that takes the direction flag out of a contract's precondition uses `CallRule.df`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable {m m0 : MachineData} {n : Nat}

theorem CallRule.df (h : CallRule m) : m.df = false := h

/-- The rule from its two facts. -/
theorem CallRule.of (_h : (rspOf m).toNat % 16 = 8) (hd : m.df = false) : CallRule m := hd

/-- **The rule at a call `n` bytes below the function's entry `m0`**, `n` a multiple of 16: RSP at the callee's entry is the function's own at its entry, less `n`. -/
theorem CallRule.sub (h : (rspOf m0).toNat % 16 = 8) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n) (hn : n % 16 = 0) (hd : m.df = false) : CallRule m := by
  refine .of ?_ hd
  rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.CallRule.sub
