module

public import ProverAsm.Commit.X64.Ood.Entry.Room
public import ProverAsm.Commit.X64.Keep.RunRoom
public import ProverAsm.Commit.X64.Keep.CommitField
public import ProverAsm.Commit.X64.Keep.FinishPlaced
import ProverAsm.Heavy

/-!
# From the commitment's start to `ood_sample`'s stop with room in the heap

`commit_ood_room` is the run of `prove_execution` from 3267 to 3748 on one state, for the placed code: the commitment,
`add_root` and `ood_sample`. The heap has the room that the run takes (`commitOodRoom`), and the run says where it can
stop: a failed allocation where `Full` allows it, or a start whose sizes make the code panic. So with `Full` false and
sizes that fit, the run does not stop.

`transform`'s run is a premise with its room (`TransformTo`): it takes at most `t` bytes for a window.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep ProverAsm.Contract.Commit.Room
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Commit.MleEvalPar (ParFits)
open ProverX64V3Clmul.Mle.EvalPar (claimStack SmallTable)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

/-- **The room that 3267 to 3748 takes**: the commitment's blocks, `t` bytes for each of at most two windows, the nodes
that `finish` keeps, and `oodRoom`. -/
def commitOodRoom (m : MachineData) (t len cap T : Nat) : Nat :=
  commitRoom m + (2 * t + (blockRoom (finBytes m) + oodRoom len cap (proveCommitLoc.logN m) T))

section
variable [Host] {rt : Runtime} {S0 S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {off : Nat}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- **From the commitment's start to `ood_sample`'s stop with room for `commitOodRoom` bytes** (3267 to 3748). `R r` is
the runtime with room for `r` bytes, and `rt` the one where the premises of `transform` hold.

- `hR`: the allocator's contract with room (`RoomsM`). `htls`, `hdr`: `__tls_get_addr` and the dispatch of
  `mle_eval_par` at each room.
- `htr`: `transform`'s run from the commitment's calls, which takes at most `t` bytes of the room.
- `hok`, `hbig`, `hn26`, `hT`, `hcap`: the sizes for which `ood_sample` takes no assert and no other path.

The run ends with `OodStop` and room for `a` bytes. It stops only if an allocation fails, which only `Full` allows, or
if the sizes of the start are not `Sized`. -/
theorem commit_ood_room (hP : CodePlaced commitCode)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {R : Nat → Runtime} {Full : Prop}
    (hR : RoomsM R Full S0) (hw : ∀ r, Weaker (R r) rt) (hb : rt.budget ≤ S0) (hfit : ∀ r, (R r).budget ≤ S0)
    (hmc : MemcpySpec rt S0) (hms : MemsetSpec rt S0) (hcal : CallocSpec rt S0) (htls : ∀ r, TlsGetAddrSpec (R r) S0 tb)
    (hplt : PltJmp "__tls_get_addr")
    (hdr : ∀ r, ProverX64V3Clmul.Pool.MleEvalPar.MleDrain (R r) (claimStack S0) cell off) {t a : Nat}
    (htr : ∀ r, TransformTo (fun s => AtStop s ∧ Full ∧ AllocStop s) (R (t + r)) rt (R r) (transformStack S0)
      (sinkStack S0) 4 σ0 T pool wp cell sc msg m0)
    (hS : commitStack S0 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre (R (commitOodRoom m0 t proof.length pv.cap.toNat T + a)) S σ0 T pool wp cell sc proveCommitLoc msg
      m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hI : ImageSource S σ0 T cell sc m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0) (hok : ParFits msg.length (proveCommitLoc.logN m0))
    (hbig : ¬ SmallTable msg.length (proveCommitLoc.logN m0)) (hn26 : proveCommitLoc.logN m0 < 26) (hT0 : 0 < T)
    (hT : FewThreads T) (hcap : capB proof.length pv.cap.toNat < 2 ^ 63) (hfin : 0 < finBytes m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧
      OodStop (R a) S σ0 T pool wp cell sc msg sponge proof m0 s.data) ∨ KeepStop Full m0 s ∨ (Full ∧ AllocStop s))
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨hs, hj, -, he⟩ := commit_fits hb (Nat.le_refl _) hS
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
  obtain ⟨_, hpp⟩ := hC.packedEq
  obtain ⟨_, hpf⟩ := hC.fillEqTable
  obtain ⟨_, hpd⟩ := hC.fillEqDoubling
  have hr1 := he.runtime
  have hrw : ∀ x y, Weaker (R (x + y)) (R y) := fun _ _ => hR.weak (Nat.le_add_left _ _)
  generalize ho : oodRoom proof.length pv.cap.toNat (proveCommitLoc.logN m0) T + a = o at *
  have hroom : commitOodRoom m0 t proof.length pv.cap.toNat T + a =
      commitRoom m0 + (2 * t + (blockRoom (finBytes m0) + o)) := by
    rw [← ho]
    simp only [commitOodRoom, Nat.add_assoc]
  rw [hroom] at h
  have hrt := h.weak (hw _)
  refine (keep_run_room (R := fun i => R (i * t + (blockRoom (finBytes m0) + o))) (W := 2) (rtF := R o)
    (Stp := fun s => AtStop s ∧ Full ∧ AllocStop s) hp (fun _ => hw _)
    (fun i => hR.weak (Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.le_succ i)) _))
    (by rw [Nat.zero_mul, Nat.zero_add]; exact hrw _ _) (keepCallees_placed hP hR.toRooms hb _ (MemcpySpec.weak (hw _) hmc) (MemsetSpec.weak (hw _) hms) hR.free hS hrt)
    (fun g hg => ?_) hr1 (by rw [Nat.zero_mul, Nat.zero_add]; exact hR.free _) hr1 (MemcpySpec.weak (hw _) hmc) he.finish ?_ he.transform
    (by decide) (by decide) (fun i _ => ?_) h (.of_ood hrt (by omega) e hmsg)
    (keepOpen_image (hP.mono (List.subset_append_left _ _)) hcal hms hmc hb hs.absorb hrt (by omega) hI)).bind
      fun s hs => ?_
  · rcases hg with hg | hg
    · rw [hg]; decide
    · rw [hg.1]; decide
  · rw [Nat.zero_mul, Nat.zero_add]
    exact finishSpecHIn_placed (hrw _ _) hpF hpD (hR.realloc _ _ hfin) (hR.free _)
  · have := htr (i * t + (blockRoom (finBytes m0) + o))
    rwa [show t + (i * t + (blockRoom (finBytes m0) + o)) = (i + 1) * t + (blockRoom (finBytes m0) + o) by
      rw [Nat.succ_mul]; omega] at this
  rcases hs with ⟨hpc, hq, hdf⟩ | hs | hs
  · obtain ⟨m1, pc⟩ := s
    simp only at hpc
    subst hpc
    subst ho
    exact (entry_ood_room hp hpa hpv hpx hpg hph hpm hpt hpr hpp hpf hpd hR hfit htls hplt hdr he.eval he.sample he.ood
      htb hoff rfl hok hbig hn26 hT0 hT hcap (h.weak ((hrw _ _).trans ((hrw _ _).trans (hrw _ _)))) e hq hdf).mono
      fun _ hs => hs.imp_right .inr
  · exact .done _ (.inr (.inl hs))
  · exact .done _ (.inr (.inr hs.2))

end

end

#guard_axioms commit_ood_room

end ProverAsm.Commit.X64.Ood.Entry
