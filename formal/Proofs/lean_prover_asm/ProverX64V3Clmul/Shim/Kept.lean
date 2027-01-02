module

public import ProverX64V3Clmul.Shim.Exec

/-!
# `leanvm_prover_prove`: memory its cuts do not change

A held byte (`Ctx.Held`) outside the buffer, the stack and
the output's written words is as at the entry at every cut past `start` (`kept_of`): the jump
table's bytes (`jt_kept`) and the output's buffer and capacity words (`outp_kept`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement

@[expose] public section

section
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop}
variable {O : BitVec 64 → Prop} [Ctx.OutOk c O]

/-- **A held byte outside the buffer, the stack and the output's written words is the entry's**
at a cut past `start`. -/
theorem kept_of (he : EntryBase c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize O NoH A P g s (rtRel c.σ₀.own)) {a : BitVec 64} (hh : c.Held a)
    (hb : ¬ InRange c.buf c.cap a) (hs : ¬ c.Stack a) (ho : ¬ InRange (at' c.outp 16) 16 a) :
    s.data.dmem.get? a = c.m0.dmem.get? a := by
  refine (hA.frame a fun h ↦ ?_)
  rcases h with h | h | h | h
  · rw [hdirty] at h
    rcases dirty0_final he hA0 hA2 hA.fixed h with (h | h) | h
    · exact ho h
    · exact hb (by simpa using h)
    · exact hs h
  · exact h
  · rcases Ctx.OutOk.le (c := c) h with h | h | h
    · exact hh.2.1 h
    · exact hh.2.2 h
    · exact hb h
  · unfold Unm at h
    have := hh.1
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte apart from the stack object is not the entry's stack. -/
theorem not_stack (he : EntryBase c x R) {o : BitVec 64} {n : Nat}
    (hap : Apart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) o n) (hnw : NoWrap o n)
    {i : Nat} (hi : i < n) : ¬ c.Stack (o + BitVec.ofNat 64 i) := by
  intro h
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  unfold Ctx.Stack at h
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
    BitVec.toNat_ofNat, toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- Two ranges apart share no byte. -/
theorem not_inRange_of_apart {o o' : BitVec 64} {n n' : Nat} (hap : Apart o n o' n')
    (hnw : NoWrap o n) (hnw' : NoWrap o' n') {i : Nat} (hi : i < n) :
    ¬ InRange o' n' (o + BitVec.ofNat 64 i) := by
  intro h
  unfold Apart at hap
  unfold NoWrap at hnw hnw'
  rw [inRange_iff hnw', toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- Two ranges apart share no byte, where the second need be apart only if it has one. -/
theorem not_inRange_of_apart_pos {o o' : BitVec 64} {n n' : Nat} (hap : 0 < n' → Apart o n o' n')
    (hnw : NoWrap o n) (hnw' : NoWrap o' n') {i : Nat} (hi : i < n) : ¬ InRange o' n' (o + BitVec.ofNat 64 i) :=
  fun h ↦ not_inRange_of_apart (hap (by unfold InRange at h; omega)) hnw hnw' hi h

/-- **The jump table's bytes** at a cut past `start` are the entry's. -/
theorem jt_kept (he : EntryBase c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize O NoH A P g s (rtRel c.σ₀.own)) {i : Nat} (hi : i < 20) :
    s.data.dmem.get? (c.jt + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.jt + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, -, hsj, -, -, -, -, hoj, -, hjb⟩, -, -, hnwo, hnwj, hnwb⟩ := objs_apart he
  refine kept_of he hA0 hA2 hdirty hA (held_jt he hi) (not_inRange_of_apart_pos hjb hnwj hnwb hi)
    (not_stack he hsj hnwj hi) ?_
  intro h
  have hap : Apart c.jt 20 (at' c.outp 16) 16 := by
    unfold Apart at hoj ⊢
    unfold NoWrap at hnwo
    rw [at', toNat_add_ofNat _ _ (by omega)]
    omega
  exact not_inRange_of_apart hap hnwj (by unfold NoWrap at hnwo ⊢; rw [at', toNat_add_ofNat _ _ (by omega)]; omega) hi h

/-- **The output's buffer and capacity words** at a cut past `start` are the entry's. -/
theorem outp_kept (he : EntryBase c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize O NoH A P g s (rtRel c.σ₀.own)) {i : Nat} (hi : i < 16) :
    s.data.dmem.get? (c.outp + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.outp + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, hso, -, -, -, -, -, -, hob, -⟩, -, -, hnwo, -, hnwb⟩ := objs_apart he
  refine kept_of he hA0 hA2 hdirty hA (held_outp he (by omega))
    (not_inRange_of_apart_pos hob hnwo hnwb (by omega)) (not_stack he hso hnwo (by omega)) ?_
  unfold NoWrap at hnwo
  rw [at', inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end ProverX64V3Clmul.Shim
