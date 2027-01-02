module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy

/-!
# The calling rule at a call of the C library

A call site gives the rule (`CallRule`) through `CallRule.sub`, from its function's entry, or through `CallRule.of`, from the two facts. Where the callee reads the
library's data (`DataRule`), it uses `DataRule.of_inv`, or `DataRule.sub` in a function that has the rule itself.
A proof that takes the direction flag out of a contract's precondition uses `CallRule.df`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **`__cxa_thread_atexit_impl`'s contract for a library that has the memory for each record**: the call returns. -/
def CxaReturnsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "__cxa_thread_atexit_impl") (fun m ↦ RtPre rt S σ m ∧ CallRule m ∧ reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec)
    (fun m m' ↦ ((∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ (reg m' .rax).setWidth 32 = 0#32) ∧ m'.df = false)

end

public section

theorem CxaReturnsSpec.spec [Host] {rt : Runtime} {S : Nat} (h : CxaReturnsSpec rt S) : CxaThreadAtexitSpec rt S := fun σ m h1 h2 h3 =>
  (h σ m ⟨h1, h2, h3⟩).mono fun _ ⟨a, b, ⟨c, d⟩, e⟩ => .inl ⟨a, b, c, d, e⟩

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

/-- **The rule at a call's entry**, the caller's RSP `R` a multiple of 16: the call pushed the return address. -/
theorem CallRule.of_push {R : BitVec 64} (h : R.toNat % 16 = 0) (hr : rspOf m = R - 8#64) (hd : m.df = false) : CallRule m := by
  refine .of ?_ hd
  rw [hr, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The RSP of a function's body, `n` bytes below its entry's with its return address counted in, is a multiple of 16. -/
theorem body_align {x : BitVec 64} {n : Nat} (h : x.toNat % 16 = 8) (hn : n % 16 = 0) : (x - BitVec.ofNat 64 n + 8#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The rule from its two parts. -/
theorem DataRule.of_data (hc : CallRule m) (hd : rt.DataOk W m.dmem) : DataRule rt W m := ⟨hc, hd⟩

/-- The fixed bytes are in place where the runtime's invariant holds, and its state owns no byte of `W`. -/
theorem Runtime.DataOk.of_inv {d : DataMem} (hi : rt.Inv σ d) (hW : ∀ p, W p → ¬ σ.own p) : rt.DataOk W d :=
  fun p _ hp ↦ ⟨(hp σ d hi).2, fun hw ↦ hW p hw (hp σ d hi).1⟩

/-- **The runtime `rt` with no fixed byte**: its one state owns nothing. A claim of the pool runs its segments at it (`RunStepIn`): the claim knows its own bytes only, so its
calls of the memory functions give the calling rule alone. The pool's proof gives the fixed bytes (`run_data`), as it has the runtime's invariant at each segment's start. -/
@[expose] def Runtime.loose (rt : Runtime) : Runtime :=
  { rt with
    Inv := fun σ _ ↦ (∀ p, ¬ σ.own p) ∧ ∀ i, σ.tls i = 0
    inv_frame := fun _ _ _ h _ ↦ h
    inv_rec := fun _ _ h i _ hi ↦ absurd (h.2 i) hi
    inv_tls := fun _ _ _ h _ i hi _ ↦ absurd (h.2 i) hi }

theorem Runtime.loose_fixes (d : DataMem) {p : BitVec 64} {b : Option UInt8} : ¬ rt.loose.Fixes p b := fun h ↦
  (h ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ d ⟨fun _ h ↦ h, fun _ ↦ rfl⟩).1

/-- Without fixed bytes the rule is the calling rule. -/
theorem DataRule.loose (h : CallRule m) : DataRule rt.loose W m := .of_data h fun _ _ hp ↦ absurd hp (Runtime.loose_fixes m.dmem)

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

/-- **The rule at a call of a copy or a fill**, from the runtime's precondition and a destination that the runtime does not own. -/
theorem DataRule.of_rt [Kraken.Labels] {S : Nat} (hc : CallRule m) (h : RtPre rt S σ m) (hd : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → ¬ σ.own q) :
    DataRule rt (CopyMem S m) m := .of_inv hc h.2.1 fun p hp ↦ hp.elim (hd p) (h.2.2.2.1 p)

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
