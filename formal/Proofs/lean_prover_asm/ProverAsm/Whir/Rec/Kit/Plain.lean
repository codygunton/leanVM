module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Rec.Kit.Run
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.GotSlots
import ProverAsm.Heavy

/-!
# Calls of functions that take no block and start no job

The Keccak functions and `memcpy` write their output and their stack, and nothing of the runtime.

- `spec_step`: such a call, which returns.
- `plain_pre`: the stack, the calling rule with the library's fixed bytes, and the GOT slots, at the call.
- `plain_buf`: a buffer in the frame or in a held block, as an argument.
- `plain_back`: the cut after the call.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

public section

section
variable [Host] {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call that returns.** -/
theorem spec_step {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := h _ hP
  rw [← hpc] at h
  exact (eventually_reaches h).bind fun st' ⟨h, hr'⟩ ↦ cont st' h.1 h.2.1 h.2.2 (hr.trans hr')

end

section
variable [Host] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {F : Nat}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines own m)
include H hk

/-- **What a call finds**: its stack, the calling rule, the library's fixed bytes where `W` does not write, and the GOT slots apart from `areas`. -/
theorem plain_pre (h16 : (F + 8) % 16 = 0) (hS : 48 ≤ F) (hn : n + (F + 8) ≤ S) {W : BitVec 64 → Prop} (hW : ∀ q, W q → Mine S ps own m0 q) :
    StackOk m n ∧ m.df = false ∧ DataRule rt (fun p ↦ scratchRet m n p ∨ W p) m ∧ RtPre rt n σ' m := by
  have hrt := hk.rtPre H (Sr := n) (by omega) hn
  have hru := hk.rule H h16 (by omega)
  refine ⟨hrt.1, hru.2, ProverAsm.Runtime.DataRule.of_inv hru hrt.2.1 fun q hq ↦ hq.elim (hrt.2.2.2.1 q) fun hq ho ↦ ?_, hrt⟩
  exact (hk.mine H (by omega) (hW q hq)).2.1 (.inl ho)

/-- **An argument's buffer** that the body may write is off the call's stack. -/
theorem plain_buf (hn : n + (F + 8) ≤ S) {a : BitVec 64} {c : Nat} (h0 : 0 < c) (hm : Mapped m.dmem a c) (hw : NoWrap a c) (ho : ∀ q, InRange a c q → ¬ scratchRet m n q) : BufAt m n a c :=
  ⟨hm, hw, (offStack_of H hk (by omega) hn hw ho (by omega)).2⟩

/-- **The cut after such a call**: it wrote `W` and its own stack. `L`: the ranges of the frame that `W` has; `own'`: the blocks that it does not meet. -/
theorem plain_back (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : 48 ≤ F) (hn : n + (F + 8) ≤ S) {W : BitVec 64 → Prop} (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ W q ∨ scratch m n q) (hsv : Saved m m') (hW : ∀ q, W q → Mine S ps own m0 q) {L : List (Nat × Nat)}
    (hL : ∀ i < F + 8 + 8, W (slot m0 F i) → ∃ r ∈ L, r.1 ≤ i ∧ i < r.2) (hps : ∀ q, InRange ps proverStateBytes q → ¬ W q) (hO : ∀ b ∈ own', b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ W q) :
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines own m' ∧ FrSame m0 F (F + 8 + 8) L m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own') m.dmem m'.dmem ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hstk : ∀ q, scratch m n q → scratch m0 S q := fun q hq ↦ H.stk.mpr (by
    have h1 := (hk.callee_stk H hn).mp hq
    have h3 := H.rsp
    omega)
  refine ⟨hk.walk H (by omega) (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp) (hdf.trans hk.df.symm) hsv.2 hs fun q hq ↦ hq.elim (hW q) fun hq ↦ ?_, fun i hi hr ↦ hs _ fun hx ↦ ?_, fun b hb q hq ↦ hs _ fun hx ↦ ?_, hsv.1⟩
  · exact hk.callee_mine H (by omega) hn hq
  · rcases hx with hx | hx
    · obtain ⟨r, hm, h1, h2⟩ := hL i hi hx
      have := hr r hm
      omega
    · have h1 := (hk.callee_stk H hn).mp hx
      have h2 := H.slot_nat hA.wrap (F := F) (by omega) hi
      have h3 := H.rsp
      omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hx.elim (hps q hq) fun hx ↦ H.stk_blocks (stk_ret H (hstk q hx)) ⟨_, List.mem_cons_self, hq⟩
    · exact hx.elim ((hO b hb).2 q hq) fun hx ↦ hk.own_stk H (hO b hb).1 hq (stk_ret H (hstk q hx))

end

end

end ProverAsm.Whir.Rec.Kit
