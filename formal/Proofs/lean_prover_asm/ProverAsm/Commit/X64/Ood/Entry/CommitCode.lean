module

public import ProverAsm.Commit.X64.Ood.Entry.CommitPlaced
public import ProverAsm.Commit.X64.Keep.KeepPlaced
public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Commit.X64.Keep.StackBudget
import ProverAsm.Heavy

/-!
# From `commit_keeping`'s start to `ood_sample`'s stop, with one placement premise and one stack bound

`commit_ood_code` is `commit_ood_placed` with

- one premise for the code of all callees (`CodePlaced commitCode`);
- the runtime's contracts as the end statements have them (`RuntimeContracts`), at the budget `S0`;
- the stack bounds from `commit_fits`: `jobStack S0 ≤ Sw` and `commitStack S0 ≤ S`;
- the sink's part (`KeepOpen`) from its placed code and the loaded image (`keepOpen_image`).

Open premises, each with no proof yet: `TransformSpecOnce InHole` (`transform`'s contract at these stacks),
`ImageSource` (the loaded image at 3267), `OodEntry` and `CommitPre` (the state at 3267), and that the message is not at
the null address.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverAsm.Commit.X64.Keep (commitCode CommitCode sinkStack jobStack transformStack commitStack commit_fits)
open ProverAsm.Commit.X64.Absorb (CodePlaced absorbCode)
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

section
variable [Host] {rt : Runtime} {S0 Sw S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {off : Nat}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- **`commit_keeping` and `ood_sample`, from the caller's host and the runtime's contracts.** `k` is the place of
`prove_execution`. -/
theorem commit_ood_code (hP : CodePlaced commitCode)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hI : Keep.ImageSource S σ0 T cell sc m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0)
    (htr : TransformSpecOnce InHole rt (transformStack S0) (sinkStack S0) cell tb off) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      AtStop s) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨⟨⟨hb, -⟩, -, hmc, -, hms, -, hmal, hcal, hrea, hpma, hfree, -, htls, hplt, -⟩, hdr, honce⟩ := hR
  obtain ⟨hs, hj, -, he⟩ := commit_fits hb hSw hS
  obtain ⟨_, hpN⟩ := hC.builderNew
  obtain ⟨_, hpK⟩ := hC.sink.keccakF
  obtain ⟨_, hpS⟩ := hC.standard
  obtain ⟨_, hpI⟩ := hC.f64Inv
  obtain ⟨_, hpG⟩ := hC.frobenius
  obtain ⟨_, hpF⟩ := hC.builderFinish
  obtain ⟨_, hpD⟩ := hC.progressDrop
  obtain ⟨_, hpa⟩ := hC.addRoot
  obtain ⟨_, hpv⟩ := hC.sampleVec
  obtain ⟨_, hpx⟩ := hC.duplex
  obtain ⟨_, hpg⟩ := hC.reserveBytes
  obtain ⟨_, hph⟩ := hC.finishGrowBytes
  obtain ⟨_, hpm⟩ := hC.evalPar
  obtain ⟨_, hpt⟩ := hC.claimShim
  obtain ⟨_, hpr⟩ := hC.evalParRow
  obtain ⟨_, hpe⟩ := hC.eval
  obtain ⟨_, hpp⟩ := hC.packedEq
  obtain ⟨_, hpl⟩ := hC.foldLadder
  obtain ⟨_, hpf⟩ := hC.fillEqTable
  obtain ⟨_, hpd⟩ := hC.fillEqDoubling
  obtain ⟨_, hpj⟩ := hC.claimShim2
  exact commit_ood_placed hp hpN hpK hpS hpI hpG hpF hpD hpa hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hb
    hmal hrea hpma hfree htls hplt (hdr _ hj.evalRuntime hj.evalWorkers) he.eval he.sample he.ood htb hoff h e hcal hmc
    hms he.standard he.transform htr
    (Keep.keepOpen_image (hP.mono (List.subset_append_left _ _)) (honce _) hcal hms hmc hb hs.absorb h
      (Nat.le_trans (Nat.le_add_left _ _) he.runtime) hI hmsg)

end

end

#guard_axioms commit_ood_code

end ProverAsm.Commit.X64.Ood.Entry
