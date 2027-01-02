import ProverAsm.Commit.X64.Keep.CommitCode
import ProverAsm.Commit.X64.Keep.CommitNamed
import ProverAsm.Commit.X64.Keep.KeepPlaced
import ProverAsm.Heavy

/-!
# C5.04: the commitment's calls of `transform` with the real Merkle sink

`RealSinkEntry` is the run from the commitment's start (3267) to its first call of `transform`. `RealSinkEntryAtLoop` is the run from the head of the
loop over the windows to the call for the next window. In both the state at the call has all premises of `transform`'s contract (`TransformCall`), with
the placed code of the sink.
-/

namespace Deployment.C5.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep

/-- **C5.04, the first call.** From `commit_keeping`'s start (3267) the run reaches the call of `transform` at 3567, whose return address is 3568, or a
failed allocation with its cause.

The premises are the placed code of the commitment, of its sink and of its callees, the library's contracts, the sizes of the build with a rate of at most `4`,
and the facts at 3267: `CommitPre`, `KeepTls` and the loaded image. Neither `transform`'s contract nor a fact of the sink at the call is a premise.
`TransformCall` has them: the job's contract and its steps for the builder at hand, and `TransformPreOnce`.

A stop is a named stop of the commitment (`commitStage`, with no allocation of `transform`) for the run from `entry`: the window's `malloc` (3496) answered null, or an allocation inside
`new` (3313) or `standard` (3316) did, and the run is at `handle_error`. No panic is an end. `kf` is the place of `finish`, which the stage names; no call
of it is on this way. -/
def RealSinkEntry [Host] : Prop :=
  ∀ (rt : Runtime) (S S0 Sw Sr Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
      (sc : Scratches) (msg : List K) (m : MachineData) (k kn ks kf : Nat) (entry : MachineState),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    ProverAsm.Commit.X64.Absorb.CodePlaced commitCode →
    Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks →
    CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m →
    KeepTls S σ T pool wp cell sc msg m → ImageSource S σ T cell sc m →
    ProverAsm.Contract.Prove.CommitSizes msg m → proveCommitLoc.rate m ≤ 4 →
    RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off → commitStack S0 ≤ S →
    ProverAsm.Commit.X64.Absorb.absorbStack S0 ≤ Ss → Sr + 8 ≤ S →
    Reaches entry ⟨m, Host.addrOf (k + 3267)⟩ →
    Eventually (step1 Host.exe) (fun st => StageStop (commitStage [] k kn ks kf) entry st ∨
      st.pc = Kraken.label! transformLabel ∧ retOf st.data = Host.addrOf (k + 3568) ∧
        TransformCall rt Sr Ss 4 σ T pool wp cell sc msg m st.data)
      ⟨m, Host.addrOf (k + 3267)⟩

/-- **C5.04, each later call.** From the head of the loop over the windows (the cut `cL`) the run reaches the call of `transform` for the next window,
with the same facts as at the first one.

The premises name the state at the loop's head: the builder's blocks `pin`, and `JInst`, the Merkle model of the builder after the windows that are done.
It is not shown here that `transform`'s return gives this state again for a second window. -/
def RealSinkEntryAtLoop [Host] : Prop :=
  ∀ (rt : Runtime) (S S0 Sw Sr Ss : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
      (sc : Scratches) (msg : List K) (m : MachineData) (k : Nat) (pin : JPins) cx
      (g : Nat → BitVec 64) (st : MachineState),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    ProverAsm.Commit.X64.Absorb.CodePlaced commitCode →
    RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off → 8 ≤ S → Sr + 8 ≤ S →
    ProverAsm.Commit.X64.Absorb.absorbStack S0 ≤ Ss →
    CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m →
    KeepTls S σ0 T pool wp cell sc msg m → ImageSource S σ0 T cell sc m →
    KeepCtx cx T 4 m msg → (∃ σ d, PinStart rt σ0 T pool wp cell 4 sc m pin σ d) →
    let J := JInst σ0 T sc 4 m (keepModel cx σ0 T sc 4 m msg pin) pin
    At2 k m 8 (OutK S σ0 pool wp T sc m) (fun _ _ => False) cL
      (PL rt σ0 T pool wp cell sc m J) g st (relK σ0 T sc m) →
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! transformLabel ∧
      retOf s.data = Host.addrOf (k + 3568) ∧ TransformCall rt Sr Ss 4 σ0 T pool wp cell sc msg m s.data) st

section
variable [Host]

/-- The sink's facts that `commit_keeping`'s proof asks at the start, from the placed code, the library and the loaded image. -/
theorem keepOpen_commit {rt : Runtime} {S S0 Sw Ss : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}
    {m : MachineData} (hP : ProverAsm.Commit.X64.Absorb.CodePlaced commitCode) (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off)
    (hSs : ProverAsm.Commit.X64.Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m) (hS : 8 ≤ S)
    (hI : ImageSource S σ T cell sc m) : KeepOpen rt S Ss 4 σ T pool wp cell sc msg m := by
  obtain ⟨⟨⟨hbud, -⟩, -, hmc, -, hms, -, -, hcal, -⟩, -⟩ := hR
  exact keepOpen_image (hP.mono (List.subset_append_left _ _)) hcal hms hmc hbud hSs h hS hI

theorem RealSinkEntry_holds : RealSinkEntry := by
  intro rt S S0 Sw Sr Ss σ T pool wp cell sc msg m k kn ks kf entry hp hP hkn hks h ho hI hz h4 hR hS0 hSs hSr h0
  have hS : 8 ≤ S := by omega
  have hopen := keepOpen_commit hP hR hSs h hS hI
  obtain ⟨⟨⟨hb, -⟩, -, hmc, -, hms, -, hmal, hcal, -, -, hfree, -⟩, -, -⟩ := hR
  obtain ⟨cx, hcx⟩ := exists_keepCtx h (by decide) (by decide : 4 ≤ 512)
  refine (untied h0 ((keep_to_windows_named (Tr := SubSite.place transformLabel (ClaimStop [])) (kf := kf)
    (J := fun pin => JInst σ T sc 4 m (keepModel cx σ T sc 4 m msg pin) pin) (CommitCode.of_placed hP) hp hkn hks hmc hms hmal hcal hfree hb hS0 h
    (sized_of_sizes hz h4) (jStart fun _ _ _ hps => keepModel_start h hS hcx hps)).bind fun s hs => hs.elim (fun ⟨pin, hpin, _, hL⟩ => ?_)
      fun hs => .done _ (.inr hs))).mono fun _ => Or.symm
  obtain ⟨a, hsink, hst, hcomp, hpre, hready, -, -⟩ := keep_job .rfl hSr h ho hopen hcx hpin
  have hJF : JFrame σ T sc m (JInst σ T sc 4 m (keepModel cx σ T sc 4 m msg pin) pin) := have ⟨_, _, hps⟩ := hpin; jFrame (keepModel_frame hps)
  refine (cL_call hp h hSr hJF hready hL).mono fun s ⟨hpc, hret, b, w, buf, ev, tb, σ, lines, hc⟩ => .inl ?_
  have ⟨hb1, hw0, hwb, _, _, _, hrt, _, _, _, _, hAw, hc'⟩ := id hc
  exact ⟨hpc, hret, b, w, buf, σ, lines, cx, pin, a, hb1, hw0, hwb, hrt, hpin, hsink, hst ⟨_, hc'.2.2.2.2.1.1⟩, hcomp, hAw,
    hpre b w buf ev tb σ lines s.data hc⟩

theorem RealSinkEntryAtLoop_holds : RealSinkEntryAtLoop := by
  intro rt S S0 Sw Sr Ss σ0 T pool wp cell sc msg m k pin cx g st hp hP hR hS hSr hSs h ho hI hcx hpin J hA
  obtain ⟨a, hsink, hst, hcomp, hpre, hready, -, -⟩ := keep_job .rfl hSr h ho (keepOpen_commit hP hR hSs h hS hI) hcx hpin
  have hJF : JFrame σ0 T sc m J := have ⟨_, _, hps⟩ := hpin; jFrame (keepModel_frame hps)
  refine (cL_call hp h hSr hJF hready hA).mono fun s ⟨hpc, hret, b, w, buf, ev, tb, σ, lines, hc⟩ => ?_
  have ⟨hb1, hw0, hwb, _, _, _, hrt, _, _, _, _, hAw, hc'⟩ := id hc
  exact ⟨hpc, hret, b, w, buf, σ, lines, cx, pin, a, hb1, hw0, hwb, hrt, hpin, hsink, hst ⟨_, hc'.2.2.2.2.1.1⟩, hcomp, hAw,
    hpre b w buf ev tb σ lines s.data hc⟩

end

#guard_axioms RealSinkEntry_holds
#guard_axioms RealSinkEntryAtLoop_holds

end Deployment.C5.Target
