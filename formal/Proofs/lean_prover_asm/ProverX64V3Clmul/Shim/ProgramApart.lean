module

public import ProverX64V3Clmul.Shim.Main
import ProverAsm.Heavy

/-!
# Where `leanvm_prover_prove` puts the program at the call of `cpu::prove`

The program's 216 bytes and the result's 296 bytes are two slots of the entry's frame. The program's heap blocks come
from the allocator after the entry (`RunOk.fresh`), and it had no byte of the caller's stack. So also for each other live
block, if the blocks live at the entry are off the stack (`Ctx.OffStack`).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement

@[expose] public section

/-- **The program at RSI is apart** from the result's slot at RDI and off its own heap blocks `bl`; the public input at R8 is apart from both, and off the GOT slots. -/
structure ProgramApart [Kraken.Labels] (bl : List HeapBlock) (m : MachineData) : Prop where
  res : Apart (reg m .rsi) 216 (reg m .rdi) 296
  blocks : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg m .rsi) 216 q
  pub : Apart (reg m .r8) 48 (reg m .rsi) 216
  pubRes : Apart (reg m .r8) 48 (reg m .rdi) 296
  pubGot : GotApart (reg m .r8) 48

/-- No live block of `σ` has a byte of the entry's stack: the callees', the frame, the return address. -/
def Ctx.OffStack (c : Ctx) (σ : RtState) : Prop :=
  ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) q

end

public section

/-- The program's word at 16, which `prove_execution` reads after its first writes to the result. -/
theorem ProgramApart.word [Kraken.Labels] {bl : List HeapBlock} {m : MachineData} (h : ProgramApart bl m)
    (hn : NoWrap (reg m .rsi) 216) : Apart (reg m .rsi + BitVec.ofNat 64 16) 8 (reg m .rdi) 296 := by
  have := h.res
  unfold Apart NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop} {PR : ProgramRepr} {r : Run}

/-- **A block fresh since the entry has no byte of the entry's stack.** -/
theorem fresh_off_stack (he : EntryBase c x R) {b : HeapBlock} (hb : FreshB c b) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) q := fun hs ↦ by
  have e : ∀ a : BitVec 64, q = a + BitVec.ofNat 64 (q - a).toNat := fun a ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hf := hb _ hq
  rw [← e] at hf
  obtain ⟨h1, h2⟩ := stack_byte he (j := (q - (c.base - BitVec.ofNat 64 c.S)).toNat) hs
  rw [← e] at h1 h2
  exact Ctx.not_fresh h1 h2 hf

/-- **`ProgramApart` at the call of `cpu::prove`**, whose RDI, RSI and R8 are the frame's slots at 48, 424 and 376. -/
theorem programApart_call (he : EntryBase c x R) (hr : RunOk PR c x r) {m : MachineData}
    (hrdi : reg m .rdi = c.base + BitVec.ofNat 64 48) (hrsi : reg m .rsi = c.base + BitVec.ofNat 64 424)
    (hr8 : reg m .r8 = c.base + BitVec.ofNat 64 376) : ProgramApart r.bl m where
  res := by
    have := he.rsp
    have hb := Ctx.base_toNat he
    have hfs : frameSize = 912 := rfl
    rw [hrdi, hrsi]
    unfold Apart
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  blocks b hb q hq := by
    rw [hrsi]
    exact fun h ↦ fresh_off_stack he (hr.fresh b (List.mem_append_left _ hb)) hq (stack_of_frame he (by decide) h)
  pub := by
    have := he.rsp
    have hb := Ctx.base_toNat he
    have hfs : frameSize = 912 := rfl
    rw [hr8, hrsi]
    unfold Apart
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  pubRes := by
    have := he.rsp
    have hb := Ctx.base_toNat he
    have hfs : frameSize = 912 := rfl
    rw [hr8, hrdi]
    unfold Apart
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  pubGot := by
    intro l hl i hi hin
    rw [hr8] at hin
    exact he.gotApart _ objs_stack l hl i hi (stack_of_frame he (o := 376) (n := 48) (by decide) hin)

/-- **The callee's stack and the three objects of the call of `cpu::prove` are off each live block**, if they are off the entry's stack. -/
theorem Ctx.OffStack.call (he : EntryBase c x R) {σ : RtState} (h : c.OffStack σ) {m : MachineData} (hrsp : rspOf m = c.base)
    (hrdi : reg m .rdi = c.base + BitVec.ofNat 64 48) (hrsi : reg m .rsi = c.base + BitVec.ofNat 64 424) (hr8 : reg m .r8 = c.base + BitVec.ofNat 64 376)
    {q : BitVec 64} (hq : scratchRet m c.S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q) :
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun b hb hb' ↦ by
  refine h b hb q hb' ?_
  rcases hq with hq | ⟨o, ho, hq⟩
  · have := he.rsp
    have hs := stack_toNat he
    unfold scratchRet at hq
    rw [hrsp] at hq
    rw [Sym.inRange_iff (by omega)] at hq ⊢
    omega
  · rw [hrdi, hrsi, hr8] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact stack_of_frame he (o := 48) (n := 296) (by decide) hq
    · exact stack_of_frame he (o := 424) (n := 216) (by decide) hq
    · exact stack_of_frame he (o := 376) (n := 48) (by decide) hq

end

#guard_axioms ProgramApart.word
#guard_axioms programApart_call
#guard_axioms Ctx.OffStack.call

end ProverX64V3Clmul.Shim
