import ProverAsm.Commit.X64.Keep.CalleesNamed
import ProverAsm.Heavy

/-!
# C4.01: `AdditiveNttF64::standard` with the calls that fail

`standard_named` proves `Deployment.C4.Target.C401` (`c401`). No text was fixed in advance for this row.
-/

namespace Deployment.C4.Target
open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Contract.Commit.Room
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverX64V3Clmul.Field.Inv

/-- C4.01: `AdditiveNttF64::standard`. The text was not fixed in advance.
Scope: "The domain constructor under placement, inverse, allocation and size premises."
Covered: the statement is `standard`'s contract (`StandardSpec`) from its placed code, `F64::inv`'s contract, the
allocator's and the C library's contracts, and the stack bounds. Its only stop is a null answer of one of its three
allocations (`standardStage`). -/
def C401 [Host] : Prop :=
  ∀ {k : Nat} {rt : Runtime} {S : Nat}, Placed code k → ∀ {Sc : Nat}, 6648 + Sc ≤ S → invStack ≤ Sc →
    MallocSpec rt Sc → MemcpySpec rt Sc → MemsetSpec rt Sc →
    Spec (Kraken.label! ProverAsm.Commit.X64.Standard.invLabel) InvPre InvPost → FreeSpec rt S →
    ∀ σ dim m, StandardPre rt S σ dim m → Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ StandardPost rt S σ dim m s.data) ∨
        StageStop (standardStage k) ⟨m, Kraken.label! standardLabel⟩ s) ⟨m, Kraken.label! standardLabel⟩

/-- **`standard`'s contract**, in the row's target. -/
theorem c401 [Host] : Deployment.C4.Target.C401 := fun hp _ hSc hSi hmal hmc hms hinv hfree _ _ m hm ↦
  (ProverAsm.Commit.X64.Keep.standard_named hp hSc hSi hmal hmc hms hinv hfree m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

#guard_axioms C401
#guard_axioms c401

end Deployment.C4.Target
