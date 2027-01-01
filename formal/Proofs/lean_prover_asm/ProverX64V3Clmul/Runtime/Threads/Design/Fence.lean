import Bridge.ProverAsm.Statement.Runtime.Machine

/-!
# Which instruction orders the store buffer (threads, trusted text)

Of one thread's instructions: the locked accesses, `mfence` and `sfence`, the streaming store, and the place of each in
a laid out program (`InstrAt`). They need nothing of the thread model, so a sequential proof of a C library function
can state `NtFenced` of its run: every streaming store of a call is followed, before the call returns, by a fence.
`Design/X64.lean` takes that of `memcpy`, `memmove` and `memset` (`MemCalls`, its `fenced` clause).
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime

/-- The instruction `i`, spanning `p`, accesses the `w` bytes at `a` by a LOCKED access: a `lock`-prefixed
read-modify-write or an `xchg` with memory (atomic without a prefix). These also drain the store buffer. -/
def Locked [Kraken.Labels] (i : Instr) (regs : Reg64s) (fs : UInt64) (p : Std.Rco Int64) (a : BitVec 64) (w : Nat) : Prop :=
  match i with
  | .regular as ow (.lock _ e) => ow.bytes = w ∧ operandAddr as e regs fs p = a
  | .regular as ow (.xchg (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs fs p = a
  | _ => False

/-- An `mfence`. -/
def MFence (i : Instr) : Prop :=
  match i with
  | .regular _ _ (.fence .m) => True
  | _ => False

/-- An `sfence`. -/
def SFence (i : Instr) : Prop :=
  match i with
  | .regular _ _ (.fence .s) => True
  | _ => False

/-- A streaming store. Kraken's only one is `vmovntdq`. -/
def NtStore (i : Instr) : Prop :=
  match i with
  | .avx _ _ (.vmovntdq _ _) => True
  | _ => False

/-- The directive at `st.pc` is the instruction `i`, spanning `p`, and `P i p` holds. -/
def InstrAt (exe : Executable) (st : MachineState) (P : Instr → Std.Rco Int64 → Prop) : Prop :=
  ∃ k i sz, exe.program[k]? = some { directive := .instr i, size := sz } ∧ 0 < sz ∧ exe.addrOf k = st.pc ∧
    P i ⟨exe.addrOf k, exe.addrOf (k + 1)⟩

/-- The instruction at `st` drains the store buffer: a locked access or an `mfence`. -/
def FlushAt [Kraken.Labels] (exe : Executable) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ (∃ a w, Locked i st.data.regs st.data.fsBase p a w) ∨ MFence i

/-- **The instruction at `st` orders the streaming stores before it ahead of every later store**: an `sfence`
(Intel SDM vol. 3A, 11.10; AMD64 APM vol. 2, 7.4.2), or one that drains the store buffer (`FlushAt`: an `mfence` or a
locked access, Intel SDM vol. 3A, 9.2.2; APM vol. 2, 7.1.3). -/
def FenceAt [Kraken.Labels] (exe : Executable) (st : MachineState) : Prop :=
  InstrAt exe st (fun i _ ↦ SFence i) ∨ FlushAt exe st

/-- **No streaming store of a call is left unfenced at its return.** `tr` is a run of the call in the laid out code
`exe`, as a sequential proof has it: its states from the call's entry (`tr[0]`) to its return (the last), each the
end of `exe`'s step from the one before. Every state of `tr` before the return that is at a streaming store
(`NtStore`) is followed, still before the return, by a state at a fence (`FenceAt`). A run with no streaming store
meets it. -/
def NtFenced [Kraken.Labels] (exe : Executable) (tr : List MachineState) : Prop :=
  ∀ k s, k + 1 < tr.length → tr[k]? = some s → InstrAt exe s (fun i _ ↦ NtStore i) →
    ∃ k' s', k < k' ∧ k' + 1 < tr.length ∧ tr[k']? = some s' ∧ FenceAt exe s'

end ProverAsm.Threads.X64
