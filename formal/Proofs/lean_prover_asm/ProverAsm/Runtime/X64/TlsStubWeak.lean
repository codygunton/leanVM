module

public import ProverAsm.Runtime.X64.TlsStubRun
import all ProverAsm.Runtime.X64.TlsStub

/-!
# The open `__tls_get_addr` meets the contract with an open slot
-/

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

/-- The return address's bytes are part of the callee's stack. -/
theorem ret_mapped {m : MachineData} {S : Nat} (hs : StackOk m S) (i : Nat) (hi : i < 8) :
    (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome := by
  have := hs.2.2 (S + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this

/-- The index's second word is part of the index. -/
theorem second_mapped {d : DataMem} {a : BitVec 64} (hm : Mapped d a 16) (i : Nat) (hi : i < 8) :
    (d.get? (a + 8#64 + BitVec.ofNat 64 i)).isSome := by
  have := hm (8 + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The callee-saved registers do not change. -/
theorem cur_saved {m o : MachineData} {a v s : BitVec 64} {d : DataMem} (co : Cur m a v (m.regs.get64 .rcx) s d o)
    {r : Reg64} (hr : calleeSaved r = true) : o.regs.get64 r = m.regs.get64 r := by
  have h := co.get r
  cases r <;> first | exact absurd hr (by decide) | exact h

/-- The state at the return meets the contract's postcondition, with the memory of the call. -/
theorem cur_post [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {m o : MachineData} {v s : BitVec 64} {d : DataMem}
    (co : Cur m (result tb m) v (m.regs.get64 .rcx) s d o) (h : RtPre rt S σ m) (hdf : m.df = false) :
    TlsPost rt S σ tb m { o with dmem := m.dmem } := by
  have hp : RtPost rt S σ σ (fun _ ↦ False) m { o with dmem := m.dmem } :=
    ⟨⟨fun _ hr ↦ cur_saved co hr, fun _ _ h ↦ h⟩, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1, rfl, rfl⟩
  exact ⟨⟨σ, hp, rfl, co.at_rax, fun _ _ h ↦ h⟩, co.df.trans hdf⟩

public section
variable [Host] {k : Nat} {tb : BitVec 64} {back : Int64}

/-- **The function meets the contract with an open slot**, in each runtime, for each caller. -/
theorem stub_weak (hp : NativeRustcX64.Placed (stub tb back) k) (rt : Runtime) (S : Nat) : TlsGetAddrWeak rt S tb :=
  fun _ m hm ↦ (stub_reach hp (second_mapped hm.2.1) (ret_mapped hm.1.1)).mono fun st ⟨v, d, h1, h2, e⟩ ↦ by
    have co := Cur.out m (result tb m) v d
    generalize out m (result tb m) v d = o at co e
    subst e
    exact ⟨rfl, co.at_rsp, m.dmem, cur_post co hm.1 hm.2.2.2, co.mem ▸ h1, co.mem ▸ h2⟩

end

end ProverAsm.Runtime.TlsRun
