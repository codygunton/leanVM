module

public import Bridge.ProverAsm.Statement.Runtime.Basic
import ProverAsm.Heavy

/-!
# The calling rule at a call of the C library

A call site gives the rule (`CallRule`) through `CallRule.sub`, from its function's entry, or through `CallRule.of`, from the two facts. Where the callee reads the
library's data (`DataRule`), it uses `DataRule.of_inv`, or `DataRule.sub` in a function that has the rule itself. A proof that takes the direction flag out of a contract's precondition uses `CallRule.df`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable {m m0 : MachineData} {n : Nat} {rt : Runtime} {σ : RtState} {W W0 : BitVec 64 → Prop}

theorem CallRule.df (h : CallRule m) : m.df = false := h.2

/-- RSP at a function's entry. -/
theorem CallRule.align (h : CallRule m) : (rspOf m).toNat % 16 = 8 := h.1

/-- The rule from its two facts. -/
theorem CallRule.of (h : (rspOf m).toNat % 16 = 8) (hd : m.df = false) : CallRule m := ⟨h, hd⟩

/-- **The rule at a call `n` bytes below the function's entry `m0`**, `n` a multiple of 16: RSP at the callee's entry is the function's own at its entry, less `n`. -/
theorem CallRule.sub (h : CallRule m0) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n) (hn : n % 16 = 0) (hd : m.df = false) : CallRule m := by
  refine .of ?_ hd
  have h := h.align
  rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem DataRule.call (h : DataRule rt W m) : CallRule m := h.1

/-- **The rule from the runtime's invariant**: its state owns no byte that the call may write. -/
theorem DataRule.of_inv (hc : CallRule m) (hi : rt.Inv σ m.dmem) (hW : ∀ p, W p → ¬ σ.own p) : DataRule rt W m :=
  ⟨hc, fun p _ hp ↦ ⟨(hp σ m.dmem hi).2, fun hw ↦ hW p hw (hp σ m.dmem hi).1⟩⟩

/-- **The rule at a call inside a function that has it**: memory changed since the entry only where the function may write, and the callee writes no more. -/
theorem DataRule.sub (h : DataRule rt W0 m0) (hc : CallRule m) (hs : SameOutside m0.dmem m.dmem W0) (hW : ∀ p, W p → W0 p) : DataRule rt W m :=
  ⟨hc, fun p b hp ↦ ⟨(hs p (h.2 p b hp).2).trans (h.2 p b hp).1, fun hw ↦ (h.2 p b hp).2 (hW p hw)⟩⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.CallRule.sub
#guard_axioms ProverAsm.Runtime.DataRule.of_inv
#guard_axioms ProverAsm.Runtime.DataRule.sub
