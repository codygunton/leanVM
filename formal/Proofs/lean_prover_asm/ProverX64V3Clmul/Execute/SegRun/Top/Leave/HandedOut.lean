module

public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverAsm.Contract.Prove.ExecuteShared
import ProverAsm.Heavy

/-!
# The blocks that `segments::run` returns are handed out (x86-64)

`Ret.handedOut`: at the return, the objects' blocks and the error's are `HandedOut`, the word of `cpu::prove`'s contracts for the blocks of a call that
dispatches: each once, live, none of the shared memory, made of what the runtime had, of what was unmapped, or of blocks that the call may free.
`Ret.off_stack`: they are off the call's stack.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverAsm.Contract.Prove.EntryImage (HandedOut)

public section

variable [Host] {c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr} {st : MachineState}

/-- **The blocks returned are handed out**, for a call that may free the blocks `Fd` (its objects' old ones among them), where the shared memory `H` at the end is
memory of `TABLE` or that the pool's environment reads. -/
theorem Ret.handedOut (h : Ret c σ bl eb tb st) {Fd : Region → Prop} (hF : ∀ b ∈ c.bl0, Fd b) {H : BitVec 64 → Prop}
    (hH : ∀ q, H q → TableMem tb q ∨ c.E.reads (c.virt st.data.dmem) q) : HandedOut c.σ0 c.m0 Fd σ H (bl ++ eb) := by
  have so := h.base.sofar
  have pos : ∀ b ∈ bl ++ eb, 0 < b.2 := fun b hb ↦ (so.apart.2.2 b (so.live_of_lv hb)).2.2.2.2.1
  refine ⟨h.apart.2.imp_of_mem fun ha _ h1 ↦ ne_of_apart h1 (pos _ ha), fun b hb ↦ ⟨pos b hb, so.live_of_lv hb, ?_, fun i hi ↦ ?_⟩⟩
  · rintro ⟨q, hq, hin⟩
    rcases hH _ hq with h1 | h1
    · exact (so.wOk _ (.inr ⟨b, List.mem_append_right _ hb, hin⟩)).2.1 h1
    · exact (so.wOk _ (.inr ⟨b, List.mem_append_right _ hb, hin⟩)).2.2.1 h1
  · rcases so.handed b hb with h1 | h1
    · exact .inr (.inr ⟨b, hF b h1, inRange_ofLt hi⟩)
    · exact (h1.2.2 i hi).1.imp_right (Or.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hF r hr, hin⟩)

/-- **The blocks returned are off the call's stack.** -/
theorem Ret.off_stack (h : Ret c σ bl eb tb st) {b : Region} (hb : b ∈ bl ++ eb) {i : Nat} (hi : i < b.2) :
    ¬ scratchRet c.m0 (c.S + segRunFrame) (b.1 + BitVec.ofNat 64 i) :=
  (h.base.sofar.live_safe (h.base.sofar.live_of_lv hb) (inRange_ofLt hi)).2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Leave

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret.handedOut
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret.off_stack
