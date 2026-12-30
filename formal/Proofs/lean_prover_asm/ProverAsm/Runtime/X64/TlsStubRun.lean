module

public import ProverAsm.Runtime.X64.TlsStubHead
import all ProverAsm.Runtime.X64.TlsStub
import all ProverAsm.Runtime.X64.TlsStubHead

/-!
# What the open `__tls_get_addr` does

- `stub_reach`: for each caller, the return is at its own return address, and only RDI and the 8 bytes of the return
  address are open (`Ret`).
- `stub_can`: at `back`, each value of RDI and of the 8 bytes is an outcome.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

public section
variable [Host] {Q : MachineState → Prop} {k : Nat} {m : MachineData} {tb : BitVec 64} {back : Int64}

/-- **What the function does for each caller** with its `tls_index` and its return address mapped: the caller goes on at
its own return address, and only RDI and the return address's 8 bytes are open. -/
theorem stub_reach (hp : NativeRustcX64.Placed (stub tb back) k)
    (hidx : ∀ i < 8, (m.dmem.get? (reg m .rdi + 8#64 + BitVec.ofNat 64 i)).isSome)
    (hstk : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome) :
    Eventually (step1 Host.exe) (Ret tb m) ⟨m, Kraken.label! "__tls_get_addr"⟩ := by
  rw [show Kraken.label! "__tls_get_addr" = Host.addrOf k from hp.label (j := 0) rfl]
  refine head_back back_eventually hp.1 (fun _ _ ↦ trivial) (hp.label (j := 9) rfl) hidx hstk
    (fun _ v ↦ .done _ ⟨v, _, fun _ _ ↦ rfl, fun _ h ↦ h, rfl⟩) fun hb v m1 c1 ↦ ?_
  obtain ⟨-, -, h1, h2, h3, h4⟩ := stub_parts hp.1
  refine run_open h1 fun x ↦ ?_
  have c2 := c1.rdi x
  generalize rput m1 .rdi x = m2 at c2 ⊢
  have r2 : rspOf m2 = rspOf m := c2.at_rsp
  refine back_eventually h2.cons.1 trivial (into_store (by rw [c2.mem, r2]; exact load_word hstk)) (run_open h3 fun y ↦ ?_)
  rw [c2.mem, r2, show m2.regs.get64 .rdi = x from c2.at_rdi]
  exact end_back back_eventually h4 (fun _ _ ↦ trivial) ((c2.dmem _).rdi y)
    (.done _ ⟨y, _, sameOutside_storeInt _ _ _, kept_storeInt _ _ _, by rw [hb]⟩)

/-- **At `back` each value of RDI and of the 8 bytes is an outcome**, with no state of `Q` in the function. -/
theorem stub_can (hp : NativeRustcX64.Placed (stub tb back) k) (hQ : ∀ j < 30, ∀ m', ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    (hidx : ∀ i < 8, (m.dmem.get? (reg m .rdi + 8#64 + BitVec.ofNat 64 i)).isSome)
    (hstk : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome) (hb : retOf m = back) (v y : BitVec 64) :
    Can (step1 Host.exe) Q ⟨m, Kraken.label! "__tls_get_addr"⟩
      ⟨out m (result tb m) v (Mem.storeInt m.dmem (rspOf m) 8 y.toInt), back⟩ := by
  rw [show Kraken.label! "__tls_get_addr" = Host.addrOf k from hp.label (j := 0) rfl]
  refine head_back back_can hp.1 (fun j hj ↦ hQ j (by omega)) (hp.label (j := 9) rfl) hidx hstk
    (fun h ↦ absurd hb h) fun _ v0 m1 c1 ↦ ?_
  obtain ⟨-, -, h1, h2, h3, h4⟩ := stub_parts hp.1
  refine can_open h1 (fun j hj ↦ Nat.add_assoc k 11 j ▸ hQ (11 + j) (by omega)) y ?_
  have c2 := c1.rdi y
  generalize rput m1 .rdi y = m2 at c2 ⊢
  have r2 : rspOf m2 = rspOf m := c2.at_rsp
  refine back_can h2.cons.1 (hQ 19 (by decide)) (into_store (by rw [c2.mem, r2]; exact load_word hstk)) ?_
  rw [c2.mem, r2, show m2.regs.get64 .rdi = y from c2.at_rdi]
  refine can_open h3 (fun j hj ↦ Nat.add_assoc k 20 j ▸ hQ (20 + j) (by omega)) v ?_
  exact end_back back_can h4 (fun j hj ↦ Nat.add_assoc k 28 j ▸ hQ (28 + j) (by omega)) ((c2.dmem _).rdi v) (.refl _)

end

end ProverAsm.Runtime.TlsRun
