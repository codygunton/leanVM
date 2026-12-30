module

public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Model.End.Repr
import ProverAsm.Heavy

/-!
# The trace of a run in memory

`RunTrace`: the trace of a run lies in memory as a `cpu::trace::Trace` (`Contract.Layout.TraceAt`). `Moved` says that
memory has the same bytes at another address; `Moved.vecAt` moves a `Vec`'s words.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout LeanVM.Parameters
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Model.Orch (Execution)
open ProverAsm.Model.Witness.Tables (Trace)

@[expose] public section

/-! ## Bytes moved to another address -/

/-- `d'` reads at the `n` bytes from `a'` what `d` reads at those from `a`. -/
def Moved (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

section
variable {d d' : DataMem} {a a' : BitVec 64} {n : Nat}

theorem Moved.sub (h : Moved d d' a a' n) {o k : Nat} (hk : o + k ≤ n) : Moved d d' (off a o) (off a' o) k :=
  fun i hi ↦ by rw [addr_add, addr_add]; exact h (o + i) (by omega)

theorem Moved.take (h : Moved d d' a a' n) {k : Nat} (hk : k ≤ n) : Moved d d' a a' k := fun i hi ↦ h i (by omega)

theorem Moved.vecAt (h : Moved d d' a a' 24) {p : BitVec 64} {k : Nat} (hv : VecAt d a p k) : VecAt d' a' p k := by
  obtain ⟨cap, h0, h1, h2, h3⟩ := hv
  exact ⟨cap, usizeAt_congr h0 (h.take (by omega)), usizeAt_congr h1 (h.sub (by omega)),
    usizeAt_congr h2 (h.sub (by omega)), h3⟩

end

/-! ## The trace -/

/-- **A run's `cpu::trace::Trace`**: its tables' rows, each bytecode slot's execution count, and `counts`. -/
structure RunTrace where
  rows : Trace
  bytecodeCount : Array Nat
  counts : Nat

end

end ProverAsm.Contract.Prove
