import ProverX64V3Clmul.Runtime.Witness.Joint.AppendReturn
import ProverX64V3Clmul.Trace.Append.Body.RowAppendTarget
import ProverAsm.Heavy

/-!
# C6.05 to C6.08: the four parts of `RowSet::append`, from a state with two threads (x86-64)

`c605_to_c608_two` runs the state of `append_return_two` (`AppendReturn.lean`: the entry of `RowSet::append`, a ready pool of two threads, two parts with one `XOR` row each) through the four rows. Each row is applied at
the states that the row before it reaches, and its premises on the host are those of `AppendMet` there:

- C6.05 (`AppendResizeTasks`) at the body's first cut, which `append_start` reaches from the entry, and whose growths, `malloc` and `reserve` have their contracts at the entry's stack;
- C6.06 (`AppendXorMul`) at the head of the `XOR` copies, where C6.05 ends;
- C6.07 (`AppendSetDeref`) at the start of the `SET` copies with the pool's lock free, where C6.06 ends;
- C6.08 (`AppendJumpKeccak`) at the start of the `JUMP` copies, where C6.07 ends.

Each row's end is a state of the next row's premises, or a failed allocation (`AllocAbort`). The library is a model on one thread: the second thread is in the runtime's state and in the pool's memory.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append ProverX64V3Clmul.Trace.Append.Body
open ProverX64V3Clmul.Execute.RowSetAppend (b521Offset)
open Deployment.C6.Target

attribute [local instance high] instLabelsOfHost

/-- **C6.05 to C6.08 from one state with two threads.** At the entry of `RowSet::append` of `append_return_two` all premises of the four rows on the host hold (`AppendMet`); the run reaches the body's first cut (the premise
state of C6.05); and each row's theorem is applied at the states of the row before it: the head of the `XOR` copies (C6.06), the start of the `SET` copies with the pool's lock free (C6.07), the start of the `JUMP` copies (C6.08), and
the return of `RowSet::append` with the appended rows. Every step but the first may end at a failed allocation instead. -/
theorem c605_to_c608_two : ∃ (_ : Host) (rt : Runtime) (S Sw Sd Sappend : Nat) (tb cell : BitVec 64) (off K0 KD KS KT : Nat) (C : CallG) (st : MachineState),
    AppendMet rt S Sw Sd Sappend tb cell off K0 KD KS KT C st ∧ TopologyAt 2 st.data.dmem ∧ C.T = 2 ∧
    (AppendCallPre rt Sappend Sw Sd C st.data ∧ Eventually (step1 Host.exe) (AtStart K0 rt Sappend C st.data) st) ∧
    Eventually (step1 Host.exe) (fun out ↦ AtCopied K0 rt Sappend C st.data out ∨ AllocAbort out) st ∧
    Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ d σ l, SetStartAt K0 rt Sappend C st.data d σ l out ∧
      (2 ≤ C.T → LockFree C d.dmem ∧ EntryClosed C d.dmem ∧ ResultFree C d.dmem)) st ∧
    Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ σ' l', NextAt .deref .jump (K0 + b521Offset) rt Sappend C st.data σ' l' out) st ∧
    Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ σ' l', AppendRet rt Sappend C st.data σ' l' out) st := by
  obtain ⟨_, rt, S, Sw, Sd, Sappend, tb, cell, off, K0, KD, KS, KT, C, st, h, h2, hT, -⟩ := append_return_two
  have hP := h.site.toAppendCallPre
  have h1 : Eventually (step1 Host.exe) (AtStart K0 rt Sappend C st.data) st := append_start h.code hP h.entry
  have h3 : Eventually (step1 Host.exe) (fun out ↦ AtCopied K0 rt Sappend C st.data out ∨ AllocAbort out) st :=
    h1.bind fun _ hs ↦ AppendResizeTasks_holds h.code h.grow h.malloc h.reserve hP hs
  have h4 : Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ d σ l, SetStartAt K0 rt Sappend C st.data d σ l out ∧
      (2 ≤ C.T → LockFree C d.dmem ∧ EntryClosed C d.dmem ∧ ResultFree C d.dmem)) st :=
    h3.bind fun _ hs ↦ hs.elim (AppendXorMul_holds h.code h.drow h.drain h.free h.grow h.malloc h.reserve h.frame h.budget h.site · h.tls h.plt)
      fun ha ↦ .done _ (.inl ha)
  have h5 : Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ σ' l', NextAt .deref .jump (K0 + b521Offset) rt Sappend C st.data σ' l' out) st :=
    h4.bind fun _ hs ↦ hs.elim (fun ha ↦ .done _ (.inl ha)) fun ⟨d, σ, l, hS, hl⟩ ↦
      AppendSetDeref_holds h.code h.srow h.drow h.drain h.free h.grow h.malloc h.reserve h.frame h.budget h.site hS hl
  have h6 : Eventually (step1 Host.exe) (fun out ↦ AllocAbort out ∨ ∃ σ' l', AppendRet rt Sappend C st.data σ' l' out) st :=
    h5.bind fun _ hs ↦ hs.elim (fun ha ↦ .done _ (.inl ha)) fun ⟨σ, l, hN⟩ ↦
      AppendJumpKeccak_holds h.code h.drow h.krow h.drain h.free h.grow h.malloc h.reserve h.frame h.budget h.site hN
  exact ⟨_, rt, S, Sw, Sd, Sappend, tb, cell, off, K0, KD, KS, KT, C, st, h, h2, hT, ⟨hP, h1⟩, h3, h4, h5, h6⟩

#guard_axioms c605_to_c608_two

end ProverX64V3Clmul.Runtime.Witness.Joint
