import ProverAsm.Commit.X64.Keep.CalleesNamed
import ProverAsm.Heavy

/-!
# C5.02: `MerkleBuilder::new` with the calls that fail

`new_named` proves `Deployment.C5.Target.C502` (`c502`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Commit.MerkleBuilderNew

/-- C5.02: `MerkleBuilder::new`. The text was not fixed in advance.
Scope: "The conditional Merkle constructor. Does not prove the caller's transform windows."
Covered: the statement is `MerkleBuilder::new`'s contract (`NewSpec`) from its placed code and the contracts of
`malloc`, `calloc` and `keccak_f`, with its stops named: one of `new`'s four allocations returned null (`newStage`), or, for
arguments that `new`'s assertions do not allow (`¬ NewArgs`), any stop entry. `commit_named`, the commitment from 3267 to 3673, has
such arguments at its call, and there the null answers are the only stops. -/
def C502 [Host] : Prop :=
  ∀ {k : Nat}, Placed code k → Kraken.label! newLabel = Host.addrOf k →
    ∀ {rt : Runtime} {S Srt lanes : Nat}, 608 + ProverAsm.Commit.X64.Merkle.Sc Srt ≤ S → MallocSpec rt Srt →
      CallocSpec rt Srt → ProverAsm.Statement.Keccak.KeccakFSpec → ∀ σ nl rw dw lw m, NewPre rt S σ nl rw dw lw m →
      Eventually (step1 Host.exe) (fun s ↦
        (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ NewPostAligned rt S σ lanes nl rw dw lw m s.data) ∨
          StageStop (newStage k) ⟨m, Kraken.label! newLabel⟩ s ∨ (AtStop s ∧ ¬ NewArgs nl rw dw lw)) ⟨m, Kraken.label! newLabel⟩

/-- **`new`'s contract**, in the row's target. -/
theorem c502 [Host] : Deployment.C5.Target.C502 := by
  intro k hp hent rt S Srt lanes hS hmal hcal hkf σ nl rw dw lw m hm
  by_cases ha : NewArgs nl rw dw lw
  · exact (ProverAsm.Commit.X64.Keep.new_named hp hent hS hmal hcal hkf ha m hm).mono fun _ ↦ Or.imp_right .inl
  · exact (ProverAsm.Commit.X64.Merkle.new_specT hp hent hS hmal hcal hkf nl σ rw dw lw m hm).mono fun _ ↦ Or.imp_right fun h ↦ .inr ⟨h.1, ha⟩

#guard_axioms C502
#guard_axioms c502

end Deployment.C5.Target
