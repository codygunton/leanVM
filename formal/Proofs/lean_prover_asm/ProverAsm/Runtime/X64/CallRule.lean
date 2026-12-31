module

public import Bridge.ProverAsm.Statement.Runtime.Basic
import ProverAsm.Heavy

/-!
# The calling rule at a call of the C library

A call site gives the rule (`CallRule`) through `CallRule.sub`, from its function's entry, or through `CallRule.of`, from the two facts. Where the callee reads the
library's data (`DataRule`), it uses `DataRule.of_inv`, or `DataRule.sub` in a function that has the rule itself.
A proof that takes the direction flag out of a contract's precondition uses `CallRule.df`.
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
  have := (rspOf m0).isLt
  rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The rule at a call `n` bytes below the entry, from the entry's alignment as a clause of its own. -/
theorem CallRule.of_sub (h : (rspOf m0).toNat % 16 = 8) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n) (hn : n % 16 = 0) (hd : m.df = false) : CallRule m := by
  refine .of ?_ hd
  have := (rspOf m0).isLt
  rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The rule at a tail call: RSP is the entry's. -/
theorem CallRule.same (h : CallRule m0) (hr : rspOf m = rspOf m0) (hd : m.df = false) : CallRule m :=
  .sub (n := 0) h (by rw [hr, BitVec.sub_zero]) (by decide) hd

theorem DataRule.call (h : DataRule rt W m) : CallRule m := h.1

/-- **The rule from the runtime's invariant**: its state owns no byte that the call may write. -/
theorem DataRule.of_inv (hc : CallRule m) (hi : rt.Inv σ m.dmem) (hW : ∀ p, W p → ¬ σ.own p) : DataRule rt W m :=
  ⟨hc, fun p _ hp ↦ ⟨(hp σ m.dmem hi).2, fun hw ↦ hW p hw (hp σ m.dmem hi).1⟩⟩

/-- **The rule at a call inside a function that has it**: memory changed since the entry only where the function may write, and the callee writes no more. -/
theorem DataRule.sub (h : DataRule rt W0 m0) (hc : CallRule m) (hs : SameOutside m0.dmem m.dmem W0) (hW : ∀ p, W p → W0 p) : DataRule rt W m :=
  ⟨hc, fun p b hp ↦ ⟨(hs p (h.2 p b hp).2).trans (h.2 p b hp).1, fun hw ↦ (h.2 p b hp).2 (hW p hw)⟩⟩

/-- The rule for a runtime `rt'` whose fixed bytes are fixed in `rt` too. -/
theorem DataRule.weaken {rt' : Runtime} (h : DataRule rt W m) (hf : ∀ p b, rt'.Fixes p b → rt.Fixes p b) : DataRule rt' W m :=
  ⟨h.1, fun p b hp ↦ h.2 p b (hf p b hp)⟩

/-- The rule for a callee that may write fewer bytes. -/
theorem DataRule.mono (h : DataRule rt W0 m) (hW : ∀ p, W p → W0 p) : DataRule rt W m :=
  ⟨h.1, fun p b hp ↦ ⟨(h.2 p b hp).1, fun hw ↦ (h.2 p b hp).2 (hW p hw)⟩⟩

/-- A runtime `rt'` has the fixed bytes of `rt` if each of its states has one of `rt` that owns no more and agrees on what it owns. -/
theorem Runtime.Fixes.of_inv {rt' : Runtime} (h : ∀ σ d, rt'.Inv σ d → ∃ r d1, rt.Inv r d1 ∧ ∀ q, r.own q → σ.own q ∧ d.get? q = d1.get? q)
    {p : BitVec 64} {b : Option UInt8} (hp : rt.Fixes p b) : rt'.Fixes p b := fun σ d hi ↦
  let ⟨r, d1, h1, h2⟩ := h σ d hi
  let ⟨h3, h4⟩ := hp r d1 h1
  ⟨(h2 p h3).1, (h2 p h3).2.trans h4⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.CallRule.sub
#guard_axioms ProverAsm.Runtime.DataRule.of_inv
#guard_axioms ProverAsm.Runtime.DataRule.sub
