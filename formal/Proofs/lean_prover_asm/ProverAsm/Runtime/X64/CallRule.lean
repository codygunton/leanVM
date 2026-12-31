module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The calling rule at a call

`CallRule` (`Runtime/Basic.lean`) at a call, from the caller's entry: the entry's RSP is `8` modulo `16`, and the call's RSP is
the entry's moved by a multiple of `16`.

- `CallRule.of`: from the two facts.
- `CallRule.sub`: from the entry's rule, RSP as the entry's minus a multiple of `16`, and the flag.
- `CallRule.of_sub`: from the entry's alignment as a clause of its own, RSP as the entry's minus a multiple of `16`, and the flag.
- `CallRule.same`: a tail call, at the entry's RSP.
- `CallRule.df`: the flag, out of a contract's precondition.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

theorem CallRule.of {m : MachineData} (ha : (rspOf m).toNat % 16 = 8) (hd : m.df = false) : CallRule m := by
  unfold CallRule
  first | exact ⟨ha, hd⟩ | exact (fun _ ↦ hd) ha

theorem CallRule.df {m : MachineData} (h : CallRule m) : m.df = false := by
  unfold CallRule at h
  first | exact h.2 | exact h

/-- **The calling rule at a call**: the caller's entry `m0` met it, the call's RSP is the entry's minus `n`, a multiple of `16`. -/
theorem CallRule.sub {m0 m : MachineData} {n : Nat} (h : CallRule m0) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n)
    (hn : n % 16 = 0) (hd : m.df = false) : CallRule m := by
  unfold CallRule at h ⊢
  first
  | exact ⟨by have := (rspOf m0).isLt; rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, hd⟩
  | exact (fun _ _ _ ↦ hd) h hr hn

/-- **The calling rule at a tail call**: RSP is the entry's. -/
theorem CallRule.same {m0 m : MachineData} (h : CallRule m0) (hr : rspOf m = rspOf m0) (hd : m.df = false) :
    CallRule m :=
  CallRule.sub (n := 0) h (by simp [hr]) (by decide) hd

/-- **The calling rule at a call**, from the entry's alignment as a clause of its own. -/
theorem CallRule.of_sub {m0 m : MachineData} {n : Nat} (h : (rspOf m0).toNat % 16 = 8)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 n) (hn : n % 16 = 0) (hd : m.df = false) : CallRule m := by
  refine CallRule.of ?_ hd
  have := (rspOf m0).isLt
  rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end

end ProverAsm.Runtime
