module

public import ProverX64V3Clmul.Trace.Append.Body.TabNext

/-!
# What `RowSet::append` gives its caller at its return (x86-64)

`AppendRet`: the state after `RowSet::append`'s `retq` (block 783), for a call with `AppendCallSite`: back in the caller, the
callee-saved registers the entry's, the runtime at `σ`, the workers' lines `l`. It says which memory the caller finds as it left
it, which is all that `finish` reads after the call, and what the six tables hold: `OutAt 6` (`Out.lean`), with the parts' blocks
(`CallG.Bp`), where a caller may put any live block that the call does not own, so each block that it frees later.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

section
variable [Kraken.Labels]

/-- **`RowSet::append`'s return**, from its entry `m` to the state `st`, the runtime at `σ`, the workers' lines `l`: back at the
return address, RSP 8 above the entry's, the callee-saved registers the entry's, the direction flag clear; the runtime in memory,
its threads the same; the call's stack mapped, not the runtime's, in no live block; the parts' blocks live, their bytes as at
the entry; `IN_TASK` `0`, not the runtime's, in no live block; with two threads or more the pool between two dispatches, no line
a block of the parts; and the six tables finished, with each byte that the call does not touch as at the
entry (`OutAt 6`). -/
structure AppendRet (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = false
  rtAt : RtAt rt σ st.data.dmem
  threads : SameThreads C.σ σ
  stk : ∀ q, scratchRet m (S + 224) q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  parts : ∀ b ∈ C.Bp, b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = m.dmem.get? q
  it : WordAt st.data.dmem C.it 1 0 ∧ ¬ σ.own C.it ∧ ¬ InLive σ C.it
  way : 2 ≤ C.T → PoolWayFree rt C m σ l st.data.dmem ∧ ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ∉ C.Bp
  out : OutAt 6 S C m σ st.data.dmem

/-- **`RowSet::append`'s return, the strong form** (`AppendRetOff.toRet`), from its entry `m` to the state `st`, the runtime at `σ`, the workers' lines `l`: back at the
return address, RSP 8 above the entry's, the callee-saved registers the entry's, the direction flag clear; the runtime in memory,
its threads the same; the call's stack mapped, not the runtime's, in no live block; the parts' blocks live, their bytes as at
the entry; `IN_TASK` `0`, not the runtime's, in no live block; with two threads or more the pool between two dispatches, no line
a block of the parts; and the six tables finished, with each byte that the call does not touch as at the
entry (`OutAtOff 6`). -/
structure AppendRetOff (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = false
  rtAt : RtAt rt σ st.data.dmem
  threads : SameThreads C.σ σ
  stk : ∀ q, scratchRet m (S + 224) q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  parts : ∀ b ∈ C.Bp, b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = m.dmem.get? q
  it : WordAt st.data.dmem C.it 1 0 ∧ ¬ σ.own C.it ∧ ¬ InLive σ C.it
  way : 2 ≤ C.T → PoolWayFreeNew rt C m σ l st.data.dmem ∧ ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ∉ C.Bp
  out : OutAtOff 6 S C m σ st.data.dmem

end

end

public section

theorem AppendRetOff.toRet [Kraken.Labels] {rt : Runtime} {S : Nat} {C : CallG} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
    {st : MachineState} (r : AppendRetOff rt S C m σ l st) : AppendRet rt S C m σ l st :=
  ⟨r.pc, r.rsp, r.regs, r.df, r.rtAt, r.threads, r.stk, r.parts, r.it, fun hT ↦ (r.way hT).imp_left PoolWayFreeNew.toFree, r.out.toOutAt⟩

end

end ProverX64V3Clmul.Trace.Append.Body
