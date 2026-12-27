module

public import ProverAsm.Runtime.X64.CallR

/-!
# A claim's steps as a step relation with its bytes

`Conf.claim`: the steps of a claim's code within `Rd` and `Wr` (`RunStepIn`), as `LocalJob.walk` takes them. A call of
`memcpy` or `memset` is one step (`memcpyR_claim`, `memsetR_claim`). The runtime's own functions have no step: a
segment ends at them, so a call counts none of the runtime's bytes here.

`MemcpySpec.toR`, `MemsetSpec.toR`: the contracts under the machine's steps.
-/

namespace ProverAsm.Runtime.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {rt : Runtime} {S : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **A claim's steps** within `Rd` and `Wr` (`RunStepIn`). -/
def Conf.claim (rt : Runtime) (Rd Wr : BitVec 64 → Prop) : Conf where
  tr := RunStepIn Host.exe rt Rd Wr
  Rd := Rd
  Wr := Wr
  X _ _ _ := False
  lift _ _ h := .inl (step1Acc_iff.mp h)
  back _ _ _ h := h.elim

/-- `memcpy` is one step of a claim. -/
theorem memcpyR_claim (hS : rt.budget ≤ S) : MemcpyR (Conf.claim rt Rd Wr) S :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ .step _ _
    (.inr (.inl ⟨S, hS, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩)) fun _ h ↦ .done _ h

/-- `memset` is one step of a claim. -/
theorem memsetR_claim (hS : rt.budget ≤ S) : MemsetR (Conf.claim rt Rd Wr) S :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ .step _ _
    (.inr (.inr (.inr (.inl ⟨S, hS, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩)))) fun _ h ↦ .done _ h

theorem _root_.ProverAsm.Runtime.MemcpySpec.toR (h : MemcpySpec S) : MemcpyR Conf.all S :=
  fun m hm ↦ h m ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem _root_.ProverAsm.Runtime.MemsetSpec.toR (h : MemsetSpec S) : MemsetR Conf.all S :=
  fun m hm ↦ h m ⟨hm.1, hm.2.1, hm.2.2.1⟩

end

end ProverAsm.Runtime.X64
