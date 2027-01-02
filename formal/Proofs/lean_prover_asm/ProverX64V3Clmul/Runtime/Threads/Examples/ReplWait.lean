import ProverX64V3Clmul.Runtime.Threads.Examples.WaitRun
import ProverX64V3Clmul.Runtime.Threads.Examples.StartEx
import ProverX64V3Clmul.Runtime.Threads.Examples.MemOf
import ProverX64V3Clmul.Runtime.Threads.Start.TextOff
import ProverX64V3Clmul.Ntt.Replicate.FnOpen

/-!
# `replicate`'s wait, waiting for ever (threads, the examples)

The wait of `source::replicate`'s dispatch (`ReplicateFn.repl_quiet`, directives 109 to 127) as `WaitRun`'s site:

- `repl_offLib`: its states are at no place of the library (`replicate` holds no data and ends in an instruction);
- `replM`, `replT0`: the call of `drain` (RSP `sp` holding the return address `k + 109`, R14 and RDI the pool, R12 the
  closing bit) and thread 0 just back from it;
- `repl_enter`: thread 0 there is in the wait's invariant, on a memory whose counts are mapped and whose entry word is
  open;
- `replThr`, `replThr_stack`: that thread 0 in `exL`'s first block and stack (`start_global_of`'s `z`).
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverX64V3Clmul.Ntt.ReplicateFn

section
variable [Host]

set_option maxRecDepth 100000 in
omit [Host] in
theorem repl_runCode : Start.RunCode ProverX64V3Clmul.Ntt.SourceReplicate.code = true := by decide +kernel

omit [Host] in
theorem repl_len : 128 ≤ ProverX64V3Clmul.Ntt.SourceReplicate.code.length := by decide +kernel

/-- **The wait's states are at no place of the library.** -/
theorem repl_offLib {lib : Int64 → Prop} (hT : TextOk lib) {k : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k) {p : BitVec 64} {m : MachineData} :
    ∀ st, Quiet.Inv (waitCtx p m) (k + 109) waitTable st → ¬ lib st.pc := by
  rintro st ⟨x, hx, hpc, -⟩
  have h18 : x.1 ≤ 18 := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wait_regs x hx)).1
  rw [hpc, Nat.add_assoc]
  exact Start.not_lib_code hT hp repl_runCode (by have := repl_len; omega)

/-- The call of `drain` at the wait: RSP `sp` holding the return address `k + 109`, R14 and RDI the pool `p`, R12
the closing bit. -/
def replM (k : Nat) (p sp : BitVec 64) : MachineData :=
  { regs := (((({} : Reg64s).set64 .rsp sp).set64 .r14 p).set64 .rdi p).set64 .r12 (BitVec.ofNat 64 (2 ^ 63)),
    dmem := fillW sp (byteOf (Host.addrOf (k + 109)).toBitVec.toNat) 8 ∅
    fsBase := 0 }

/-- Thread 0 back from `drain` at the wait's first directive, RSP `sp + 8`. -/
def replSt (k : Nat) (p sp : BitVec 64) : MachineState :=
  ⟨{ regs := (replM k p sp).regs.set64 .rsp (sp + 8#64), fsBase := 0 }, Host.addrOf (k + 109)⟩

/-- `QuietOpen`'s `J` the wait needs: the callee-saved registers as at the call. -/
def replJ (m : MachineData) (st : MachineState) : Prop :=
  ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g

theorem replM_ret (k : Nat) (p sp : BitVec 64) :
    retOf (replM k p sp) = Host.addrOf (k + 109) := by
  have hw : WordAt (replM k p sp).dmem (rspOf (replM k p sp)) 8 (Host.addrOf (k + 109)).toBitVec.toNat := by
    have := wordAt_of_bytes (d := (replM k p sp).dmem) (a := sp) (v := (Host.addrOf (k + 109)).toBitVec.toNat)
      (n := 8) fun i hi ↦ fillW_at _ (by decide) hi
    have hlt := (Host.addrOf (k + 109)).toBitVec.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at this
    have hr : rspOf (replM k p sp) = sp := by simp [rspOf, replM, get64_set64_self, get64_set64_ne]
    rw [hr]
    exact this
  rw [LibcWitness.retOf_word hw]
  rfl

/-- **The wait's site at the call `replM`**: `QuietWait` with `replJ`. -/
theorem repl_quietAt {k : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k) {p sp : BitVec 64}
    (hnw : p.toNat + (poolExited + 8) ≤ 2 ^ 64) :
    QuietWait Host.exe p (waitCtx p (replM k p sp)).Slot (replM k p sp) (replJ (replM k p sp))
      (Host.addrOf (k + 127)) (Quiet.Inv (waitCtx p (replM k p sp)) (k + 109) waitTable) :=
  repl_quiet hp (fun _ h _ _ _ g hg ↦ h g hg)
    ⟨by simp [replM, get64_set64_self, get64_set64_ne], by show Reg64.r14 ≠ .rsp; decide, hnw,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    (by simp [replM, get64_set64_self]) (replM_ret k p sp)

/-- **Thread 0 back from `drain` is in the wait's invariant**, on a memory `d` whose counts are mapped and whose
entry word is open. -/
theorem repl_enter {k : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k) {p sp : BitVec 64}
    (hnw : p.toNat + (poolExited + 8) ≤ 2 ^ 64) {d : DataMem}
    (hc : ∀ q, Counts p q → (d.get? q).isSome) {v : Nat} (hv : v < entryClosed)
    (he : WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v) :
    Quiet.Inv (waitCtx p (replM k p sp)) (k + 109) waitTable (view (replSt k p sp) d) :=
  (repl_quietAt (sp := sp) hp hnw).enter ⟨replM k p sp, Kraken.label! ProverAsm.Runtime.drainLabel⟩ _
    (fun _ _ ↦ rfl) rfl
    rfl (by simp [replM, NativeRustcX64.reg, get64_set64_self, get64_set64_ne]) (replM_ret k p sp).symm
    (by simp [replSt, view, rspOf, replM, get64_set64_self, get64_set64_ne])
    (fun g hg ↦ by
      have hne : g ≠ .rsp := by rintro rfl; simp [calleeSaved] at hg
      simp [replSt, view, replM, get64_set64_ne _ _ (Ne.symm hne)])
    rfl (fun q hq ↦ by obtain ⟨o, ho, -⟩ := hq; exact nomatch ho) hc ⟨v, hv, he⟩

/-- The RSP of thread 0's call of `drain` in the example: in the middle of `exL`'s first stack. -/
def exSp0 : BitVec 64 := 0x60008000#64

/-- **Thread 0 of the example**: back from `drain` at replicate's wait (`replSt`, the call's RSP `exSp0`), running,
its block `exL`'s first. -/
def replThr (k : Nat) (p : BitVec 64) : Thr MachineState := ⟨replSt k p exSp0, exL.tb 0, .run⟩

/-- Thread 0's RSP and return address are in `exL`'s first stack. -/
theorem replThr_stack (k : Nat) (p : BitVec 64) :
    InRange (exL.stack 0).1 (exL.stack 0).2 (rspOf (replThr k p).st.data) ∧
      InRange (exL.stack 0).1 (exL.stack 0).2 (rspOf (replThr k p).st.data + 7#64) := by
  simp only [replThr, replSt, rspOf, get64_set64_self, InRange, exL, exSp0]
  decide

end

end ProverAsm.Threads.Examples
