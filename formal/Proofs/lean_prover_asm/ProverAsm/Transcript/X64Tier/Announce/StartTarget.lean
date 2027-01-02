import ProverAsm.Transcript.X64Tier.Announce.Start
import ProverAsm.Contract.Prove.TranscriptSizes
import ProverAsm.Runtime.X64.AllocStop
import Spec.LeanIsa
import Spec.Verifier.Lib
import ProverAsm.Heavy

/-!
# C3.02: the seed and the eight sizes announced

`C302InitAnnounce` is the run of `prove_execution` from the transcript's start (2950) to the commitment's start (3267), with the
sponge and the bytes of the eight sizes in schema order. `start_spec_placed` proves the walk; `sizesOf_eq`, `announced_eq` and
`announcedBytes_eq` turn its frame words into the sizes' scalars.
-/

namespace Deployment.C3.Target
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Transcript ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches frameAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul

/-- C3.02, `cpu/mod.rs::prove_execution`, `announce_public`, and `Spec/Verifier/Transcript.lean`:
from `.LBB325_466` (2950), raw seed duplex at 2981 and eight sizes in schema order to
commit entry 3267. `StartPre` at the actual IV and public input binds the
read buffers, live frame and constants; `ProveSizes` comes from the pre-prologue
projection of C5.01, not from the finished packet. Runtime supplies allocation and
caller stack bounds. The walk calls only `duplex`, the reserve and `finish_grow`,
whose one stop is a failed allocation, so the run's only stop is `AllocStop`. -/
def C302InitAnnounce [Host] : Prop :=
  ∀ k kd kr kf rt S Sr σ (program : LeanIsaProgram) (pi : PublicInput) logMem (rows : Vector Nat 6) ρ m,
    Placed Prove.CpuProveExecution.code k → Placed Transcript.FiatShamirStateDuplex.code kd →
    Placed Runtime.ReserveFiatShamir.code kr → Placed Runtime.FinishGrowFiatShamir.code kf →
    MallocSpec rt Sr → ReallocSpec rt Sr → duplexStack + 16 ≤ S → Sr + 96 ≤ S →
    let iv := LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords program)
    let digest := LeanVM.publicInputDigest pi
    let xs := sizeScalars logMem rows ρ
    StartPre rt S σ iv digest m → ProveSizes logMem rows ρ m →
    Eventually (step1 Host.exe) (fun st =>
      (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
        StartPost rt S σ iv digest m st.data σ' pv ∧
        ProverStateAt σ' st.data.dmem (frameAt m 960) (xs.foldl observed (seeded iv digest))
          (xs.flatMap E.toBytes) [] (heapOf pv)) ∨ AllocStop st) ⟨m, Host.addrOf (k + 2950)⟩

theorem C302InitAnnounce_holds [Host] : C302InitAnnounce := by
  intro k kd kr kf rt S Sr σ program pi logMem rows ρ m hp hd hr hf hmal hre hSd hSr iv digest xs hpre hz
  refine (ProverAsm.Transcript.X64Tier.Announce.start_spec_placed hp hd hr hf hmal hre hSd hSr hpre).mono fun st h ↦ h.imp ?_ id
  rintro ⟨hpc, σ', pv, hpost⟩
  refine ⟨hpc, σ', pv, hpost, ?_⟩
  have h := hpost.post.ps
  rwa [announced_eq, announcedBytes_eq, sizesOf_eq hz] at h

#guard_axioms C302InitAnnounce_holds

end Deployment.C3.Target
