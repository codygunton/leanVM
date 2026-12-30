module

public import ProverAsm.Commit.X64.Ood.Entry.Chain
public import ProverAsm.Commit.X64.Ood.Entry.FromReturn
import ProverAsm.Heavy

/-!
# From the return of the trace's drop (2658) to the end of `ood_sample`

**`return_ood`**: `commit_chain` without the call that drops the trace: `return_commit` from 2658 to 3267, then `commit_ood_stop`.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (ImageSource commitCode CommitCode jobStack commitStack commit_fits stack_eqs)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m : MachineData} {k : Nat} {iv pi : Digest256}
  {p w : BitVec 64} {len : Nat} {bs : List (BitVec 64 × Nat)}

/-- **From 2658 to 3748**: `return_commit`, then `commit_keeping` and `ood_sample`, or a stop. `m3` is the state at 3267, where the commitment starts, with the runtime at `σ3`. -/
theorem return_ood {S0 Sw tlsOff : Nat} {tb : BitVec 64} (hP : CodePlaced commitCode) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell tlsOff) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m) (hl : LateIn S σ bs iv pi p len w m) (hI : ImageSource S σ T cell sc m)
    (hmsg : proveCommitLoc.msg m ≠ 0) :
    let sponge := announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)
    let proof := announcedBytes (sizesOf m)
    Eventually (step1 Host.exe) (fun s ↦ (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ3 m3 pv,
      (Still S σ m [] σ3 m3 ∧ ∀ q, InRegions (pv.block 1) q → Lent σ m [] q) ∧ rspOf m3 = rspOf m ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m ∧
      CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3 ∧ OodEntry S σ3 T pool wp cell sc msg sponge proof pv 8 m3 ∧
      OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 s.data) ∨ AtStop s) ⟨m, Host.addrOf (k + 2658)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨_, hpx⟩ := hC.duplex
  obtain ⟨_, hpg⟩ := hC.reserveBytes
  obtain ⟨_, hph⟩ := hC.finishGrowBytes
  have hRC := hR
  obtain ⟨⟨⟨hbud, -⟩, -, -, -, -, -, hmal, -, hrea, -⟩, -⟩ := hRC
  obtain ⟨-, -, -, he⟩ := commit_fits hbud hSw hS
  have hd1 := he.sample
  have hd2 := he.ood
  have hf : frameSize = 112 := rfl
  obtain ⟨-, -, -, hn⟩ := stack_eqs S0
  refine (return_commit hp hpx hpg hph hmal hrea (by omega) (by omega) h e hl).bind fun s hs ↦ ?_
  rcases hs with ⟨hpc, σ3, pv, hr, hmsg3, hst, hc, ho⟩ | hs
  swap
  · exact .done _ (.inr hs.atStop)
  obtain ⟨m3, pc⟩ := s
  obtain rfl : pc = _ := hpc
  dsimp only at hr hmsg3 hst hc ho
  have hI3 := hI.still hst.1 h.2.2.2.1.1 e.frame.1 e.frame.2.1 (fun _ hb ↦ absurd hb List.not_mem_nil) h.2.2.2.2.2.2.2.2.1 hr
  exact (commit_ood_stop hP hp hR hSw hS htb hoff hc ho hI3 (hmsg3 ▸ hmsg) hbc).mono fun _ hs ↦
    hs.imp_left fun ⟨hpc, hq⟩ ↦ ⟨hpc, σ3, m3, pv, hst, hr, hmsg3, hc, ho, hq⟩

end

#guard_axioms return_ood

end ProverAsm.Commit.X64.Ood.Entry
