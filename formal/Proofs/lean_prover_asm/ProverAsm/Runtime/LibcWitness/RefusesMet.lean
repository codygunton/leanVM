import ProverX64V3Clmul.Runtime.TraceBack
import Bridge.ProverAsm.Statement.Runtime.Alloc
import ProverAsm.Heavy

/-!
# A library that answers refuses some request

`refuses_of_malloc`: where `malloc` meets its contract, an execution that calls it with `2 ^ 61` bytes or more, at a state that the contract allows, shows `Host.refuses`: no live block is so large, so the null pointer is the one answer.
`refuses_of_state`: so if the library answers each call, one state with a call of the runtime gives `Host.refuses`. A host with `¬ Host.refuses` has no library that both answers and meets the contracts, and an example on such a host is empty.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

theorem refuses_of_malloc [Host] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {r : Nat → MachineState} (h : MallocSpec rt S) (hm : RtPre rt S σ m) (hc : CallRule m) (hb : m.fsBase = Host.tp) (hn : 2 ^ 61 ≤ (reg m .rdi).toNat)
    (hr : Trace r) (h0 : r 0 = ⟨m, Kraken.label! "malloc"⟩) : Host.refuses := by
  obtain ⟨j, -, -, -, ⟨σ', hp, h1 | h1, -⟩, -⟩ := (h σ m ⟨hm, by omega, hc⟩).along_trace hr (by rw [h0]; exact hb) h0
  · exact h1.2.2
  · have hl := hp.2.2.1.2.2 (reg (r j).data .rax, (reg m .rdi).toNat) (by rw [h1.2.2.2]; exact List.mem_cons_self)
    exact absurd hl.2.2.2.1 (Nat.not_lt.2 hn)

/-- `m` with `2 ^ 61` in RDI. -/
def askBig (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rdi 0x2000000000000000#64 }

/-- The same from one state `m` of a call of the runtime, whatever its RDI is, for a library that answers each call (`hlv`). -/
theorem refuses_of_state [Host] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (h : MallocSpec rt S) (hm : RtPre rt S σ m) (hc : CallRule m) (hb : m.fsBase = Host.tp)
    (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) : Host.refuses := by
  obtain ⟨r, hr, h0⟩ := trace_exists hlv ⟨askBig m, Kraken.label! "malloc"⟩
  have e : rspOf (askBig m) = rspOf m := by
    show (m.regs.set64 .rdi _).get64 .rsp = m.regs.get64 .rsp
    exact Sym.get64_set64_ne _ _ (by decide)
  have e1 : reg (askBig m) .rdi = 0x2000000000000000#64 := by
    show (m.regs.set64 .rdi _).get64 .rdi = _
    exact Sym.get64_set64_self _ _ _
  refine refuses_of_malloc (m := askBig m) (σ := σ) h ?_ ⟨e ▸ hc.1, hc.2⟩ hb (by rw [e1]; decide) hr h0
  unfold RtPre StackOk GotOffStack scratchRet at hm ⊢
  rw [e]
  exact hm

end ProverAsm.Runtime.LibcWitness

#guard_axioms ProverAsm.Runtime.LibcWitness.refuses_of_malloc
#guard_axioms ProverAsm.Runtime.LibcWitness.refuses_of_state
