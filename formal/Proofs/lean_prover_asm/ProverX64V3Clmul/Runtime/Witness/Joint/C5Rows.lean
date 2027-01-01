import ProverX64V3Clmul.Runtime.Witness.Joint.OodEntry
import ProverAsm.Commit.X64.Keep.SinkEntryTarget
import ProverAsm.Commit.X64.Keep.WindowsTarget
import ProverAsm.Commit.X64.Ood.Entry.PacketTarget
import ProverAsm.Commit.X64.Ood.Entry.PostRootTarget
import ProverAsm.Commit.X64.Ood.Entry.Room
import ProverAsm.Runtime.LibcWitness.RoomRealloc
import ProverAsm.Heavy

/-!
# C5.04 to C5.07 on the joint host: the premises hold together

The host is `hostS`, with the runtime `wrt 64`, two threads and a message of 1024 words.

- `c504_c505_premises`: the premises of `RealSinkEntry` and of `KeepWindowsAndFinish` at `TwoState.mC`.
- `c504_loop_premises`: the premises of `RealSinkEntryAtLoop`. The state at the loop's head is one that the run from `mC` reaches with room in the
  heap, before the first window.
- `c506_premises`: the premises of `PostRootToMle` at `mC` and `TwoState.mPost`.
- `c507_premises`: the premises of `OodPacketAt3748`. The state at 3677 is one that the run from `mPost` reaches with room in the heap.

`mPost` is built (`CommitPost.lean`). It is not shown that the run from `mC` ends there. The loop's head after a first window is not shown to be
reached.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Commit.X64.Keep
open ProverAsm.Commit.X64.Absorb (CodePlaced absorbStack)
open ProverAsm.Statement.TranscriptTier (addRootStack duplexStack DuplexSpec ReserveSpec)
open ProverAsm.Contract.Commit.Room (Weaker NewSpecAt)
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalParSpecAlloc MleEvalParSpecIn ParFits)
open ProverAsm.Transcript.X64Tier.SampleVec (CallSpec)
open ProverAsm.Witness.TwoState (sT mC mPost spongeZ)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The callees' contracts -/

/-- `add_root`'s contract with the hole left alone. -/
theorem addRootH_joint : ProverAsm.Commit.X64.AddRootSpecH (wrt 64) 144 := by
  obtain ⟨_, ha⟩ := placedS_Transcript_ProverStateAddRoot
  obtain ⟨_, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨_, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ProverAsm.Commit.X64.addRootSpecH_of fun _ σ sp pr op hp r =>
    ProverAsm.Transcript.X64Tier.AddRoot.add_root_stop_placed ha hx hg hh h.malloc.hold h.realloc.hold (by decide) σ sp pr op hp r

/-- `duplex`'s contract. -/
theorem duplex_joint : DuplexSpec := by
  obtain ⟨_, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  exact ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hx

/-- `sample_vec`'s contract at a call site, for the stack that `ood_sample` has. -/
theorem sampleVec_joint : CallSpec (wrt 64) 65528 := by
  obtain ⟨_, hv⟩ := placedS_Transcript_ProverStateSampleVec
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ProverAsm.Transcript.X64Tier.SampleVec.sampleVec_spec hv h.malloc duplex_joint (by decide) (by decide)

/-- `reserve`'s contract for the same stack. -/
theorem reserve_joint : ProverAsm.Runtime.X64.ReserveFs.ReserveGrowSpec (wrt 64) 65528 := by
  obtain ⟨_, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  exact ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hg hh h.malloc h.realloc (by decide)

/-- `mle_eval_par`'s contract for the same stack. -/
theorem mleEvalPar_joint : MleEvalParSpecAlloc (wrt 64) 65528 WarmProve.cellW (scJ.tbs 0) scJ.off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := mle_premises
  rw [show scJ.tbs 0 = EntryProve.tbP from WarmProve.tb_eq.symm]
  exact ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_alloc_libc h.evalPar h.rows h.row h.eval h.packed h.ladder h.fill h.doubling h.job h.fits h.malloc
    h.memalign h.free h.tls h.plt h.drain (by rw [(ProverX64V3Clmul.Mle.EvalPar.closed_budget 64).2.2.2.2.2.2.2]; decide)

/-! ## C5.06 -/

/-- **The premises of `PostRootToMle` hold together**: at the start `mC` and the end `mPost` of the commitment, for 65536 bytes of stack. -/
theorem c506_premises : ∃ (k km : Nat) (m0 m1 : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km ∧ ProverAsm.Commit.X64.AddRootSpecH (wrt 64) 144 ∧ addRootStack 144 + 8 ≤ 65536 ∧
    CallSpec (wrt 64) 65528 ∧ 65528 + 8 ≤ 65536 ∧
    CommitPre (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m0 ∧
    ProverAsm.Contract.Prove.CommitSizes (Commit.zs 1024) m0 ∧
    OodEntry 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ 0 m0 ∧
    CommitEnd (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) m0 m1 ∧ m1.df = false := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨km, hm⟩ := placedS_Field_MultilinearMleEvalPar
  obtain ⟨_⟩ := WarmProve.end_exists
  exact ⟨k, km, mC slotOf (startOf cellsAt), mPost slotOf (startOf cellsAt), hk, hm, addRootH_joint, by decide, sampleVec_joint, by decide,
    TwoState.commit_pre_two factsS threadsS (Nat.le_refl _), TwoState.commitSizes_two, TwoState.ood_entry_two factsS threadsS (Nat.le_refl _),
    TwoState.commit_end_two (TwoState.rt_post factsS) factsS threadsS (Nat.le_refl _), rfl⟩

/-- So `PostRootToMle` speaks of a run on this host. -/
example : ∃ k m1, Eventually (step1 Host.exe) (fun s => AtStop s ∨ s.pc = Host.addrOf (k + 3677)) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  obtain ⟨k, km, m0, m1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := c506_premises
  exact ⟨k, m1, (Deployment.C5.Target.PostRootToMle_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 m1 k km h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).mono fun _ h => h.imp And.left And.left⟩

/-! ## C5.07 -/

/-- **A state at 3677**: with room in the heap, the run from `mPost` at 3673 does not stop, so it reaches one. -/
theorem atOodHeld_joint : ∃ m0 m, CommitPre (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m0 ∧
    OodEntry 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ 0 m0 ∧
    AtOodHeld (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ m0 m := by
  obtain ⟨_, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨_, ha⟩ := placedS_Transcript_ProverStateAddRoot
  obtain ⟨_, hx⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨_, hg⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hh⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨_⟩ := WarmProve.end_exists
  have h := TwoState.commit_pre_two (S := 65536) factsS threadsS (Nat.le_refl _)
  have e := TwoState.ood_entry_two (S := 65536) factsS threadsS (Nat.le_refl _)
  have hr := root_room (p := 0) (pv := ⟨0, 0⟩) (proof := []) (a := 0) ha hx hg hh (roomsM_host 64 64 h1 flagsS h2 h3) (by decide)
  have hq := TwoState.commit_end_two (S := 65536) (TwoState.rt_post_room factsS
    (r := ProverAsm.Contract.Commit.Room.blockRoom (capA ([] : List UInt8).length (0 : UInt64).toNat) + 0) (by decide)) factsS threadsS (Nat.le_refl _)
  obtain ⟨st, hs⟩ := SetupRun.reached (ood_entryIn hk (wrtR_weak (Nat.zero_le _)) hr (by decide)
    (h.of_inv (TwoState.inv_start factsS (by decide))) e hq rfl)
  rcases hs with ⟨-, ⟨σ', lines, buf, cap, hpre, haft, hho, hwd, hdat⟩, -⟩ | hs
  · exact ⟨_, st.data, h, e, σ', lines, buf, cap, ProverAsm.Commit.X64.Ood.oodPre_weak (wrtR_wrt 64 0) hpre, { haft with rt := ProverAsm.Commit.X64.Ood.dispatchRt_weak (wrtR_wrt 64 0) haft.rt },
      hho, hwd, hdat⟩
  · exact hs.1.elim

/-- **The premises of `OodPacketAt3748` hold together**, for the condition under which `mle_eval_par` stops only at a failed allocation. -/
theorem c507_premises : ∃ (k : Nat) (m0 m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ 65528 + 8 ≤ 65536 ∧
    duplexStack + 8 ≤ 65536 ∧ CallSpec (wrt 64) 65528 ∧
    MleEvalParSpecIn (AllocStopIf (FewThreads 2 ∧ ParFits (Commit.zs 1024).length (proveCommitLoc.logN m0))) (wrt 64) (wrt 64) 65528 WarmProve.cellW (scJ.tbs 0)
      scJ.off 2 (Commit.zs 1024).length (proveCommitLoc.logN m0) ∧ DuplexSpec ∧
    ProverAsm.Runtime.X64.ReserveFs.ReserveStop (FewThreads 2 ∧ ParFits (Commit.zs 1024).length (proveCommitLoc.logN m0)) (wrt 64) 65528 ∧
    CommitPre (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m0 ∧
    OodEntry 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ 0 m0 ∧
    AtOodHeld (wrt 64) 65536 sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) spongeZ [] ⟨0, 0⟩ m0 m := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨m0, m, h1, h2, h3⟩ := atOodHeld_joint
  exact ⟨k, m0, m, hk, by decide, by decide, sampleVec_joint, mleEvalPar_joint.toIn _ _ _, duplex_joint, reserve_joint _, h1, h2, h3⟩

/-- So `OodPacketAt3748` speaks of a run on this host. -/
example : ∃ k m, Eventually (step1 Host.exe) (fun s => AtStop s ∨ s.pc = Host.addrOf (k + 3748)) ⟨m, Host.addrOf (k + 3677)⟩ := by
  obtain ⟨k, m0, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := c507_premises
  exact ⟨k, m, (Deployment.C5.Target.OodPacketAt3748_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 m k _ (fun _ => by decide) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mono fun _ h => h.imp And.left And.left⟩

/-! ## C5.04 -/

/-- The contracts of the library on the host, with `SCRATCH`'s names of the call state. -/
theorem contracts_joint (Sw : Nat) : RuntimeContracts (wrt 64) 64 Sw (scJ.tbs 0) WarmProve.cellW scJ.off := by
  rw [show scJ.tbs 0 = EntryProve.tbP from WarmProve.tb_eq.symm]
  exact stand_contracts (Nat.le_refl 64) Sw

/-- **The premises of `RealSinkEntry` and of `KeepWindowsAndFinish` hold together**, at the commitment's start `mC`, on the stack of `commit_fits`, for the
run that starts there. -/
theorem c504_c505_premises : ∃ (k kn ks kf kg kc : Nat) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ CodePlaced commitCode ∧
    Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn ∧ Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks ∧
    Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf ∧ Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg ∧
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc ∧
    CommitPre (wrt 64) (commitStack 64) sT 2 Two.pE Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m ∧
    KeepTls (commitStack 64) sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) m ∧
    ImageSource (commitStack 64) sT 2 WarmProve.cellW scJ m ∧ ProverAsm.Contract.Prove.CommitSizes (Commit.zs 1024) m ∧ proveCommitLoc.rate m ≤ 4 ∧
    RuntimeContracts (wrt 64) 64 (jobStack 64) (scJ.tbs 0) WarmProve.cellW scJ.off ∧ (wrt 64).budget = 64 ∧ BcmpSpecDf 64 ∧
    transformStack 64 + 8 ≤ commitStack 64 ∧ Reaches ⟨m, Host.addrOf (k + 3267)⟩ ⟨m, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨_⟩ := WarmProve.end_exists
  have hC := CommitCode.of_placed commit_placedS
  obtain ⟨kn, h1⟩ := hC.builderNew
  obtain ⟨ks, h2⟩ := hC.standard
  obtain ⟨kf, h3⟩ := hC.builderFinish
  obtain ⟨kg, h4⟩ := hC.finishGrow
  obtain ⟨kc, h5⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (commit_placedS.mono (List.subset_append_left _ _))).onceClosure
  obtain ⟨p1, p2, p3⟩ := TwoState.commit_premises_two (G := slotOf) factsS threadsS
  obtain ⟨-, -, -, he⟩ := commit_fits (Nat.le_refl 64) (Nat.le_refl _) (Nat.le_refl (commitStack 64))
  exact ⟨k, kn, ks, kf, kg, kc, mC slotOf (startOf cellsAt), hk, commit_placedS, h1, h2, h3, h4, h5, p1, p2, p3, TwoState.commitSizes_two, TwoState.commitRate_two,
    contracts_joint _, rfl, stand_bcmp 64, he.transform, .refl _⟩

/-- So `RealSinkEntry` speaks of a run on this host. -/
example : ∃ k kn ks kf m, Eventually (step1 Host.exe) (fun s => StageStop (commitStage [] k kn ks kf) ⟨m, Host.addrOf (k + 3267)⟩ s ∨ s.pc = Kraken.label! transformLabel)
    ⟨m, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨k, kn, ks, kf, _, _, m, h1, h2, h3, h4, -, -, -, h6, h7, h8, h9, h10, h11, -, -, h14, h15⟩ := c504_c505_premises
  exact ⟨k, kn, ks, kf, m, (Deployment.C5.Target.RealSinkEntry_holds _ _ _ _ _ _ _ _ _ _ _ _ _ m k kn ks kf _ h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 (Nat.le_refl _)
    (Nat.le_refl _) h14 h15).mono fun _ h => h.imp_right And.left⟩

/-- So does `KeepWindowsAndFinish`. -/
example : ∃ k kn ks kf kg kc m, Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 3673) ∨ StageStop (commitStage (transformCalls kg kc) k kn ks kf) ⟨m, Host.addrOf (k + 3267)⟩ s)
    ⟨m, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨k, kn, ks, kf, kg, kc, m, h1, h2, h3, h4, h5, g1, g2, h6, h7, h8, h9, h10, h11, h12, h13, -, h15⟩ := c504_c505_premises
  exact ⟨k, kn, ks, kf, kg, kc, m, (Deployment.C5.Target.KeepWindowsAndFinish_holds _ _ _ _ _ _ _ _ _ _ _ m k kn ks kf kg kc _ h1 h2 h3 h4 h5 g1 g2 h11 h12 h13 (Nat.le_refl _) (Nat.le_refl _)
    h6 h7 h8 h9 h10 h15).bind fun _ hs => hs.elim (fun ⟨_, _, _, h⟩ => h.run.mono fun _ h => h.imp_left And.left) fun hs => .done _ (.inr hs)⟩

/-- **The premises of `RealSinkEntryAtLoop` hold together**: with room in the heap the run from `mC` reaches the loop's head, before its first
window. -/
theorem c504_loop_premises : ∃ (k : Nat) (m : MachineData) (pin : JPins) (cx : _) (g : Nat → BitVec 64) (st : MachineState),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ CodePlaced commitCode ∧
    RuntimeContracts (wrt 64) 64 (jobStack 64) (scJ.tbs 0) WarmProve.cellW scJ.off ∧ 8 ≤ commitStack 64 ∧ transformStack 64 + 8 ≤ commitStack 64 ∧
    absorbStack 64 ≤ absorbStack 64 ∧
    CommitPre (wrt 64) (commitStack 64) sT 2 Two.pE Two.wE WarmProve.cellW scJ proveCommitLoc (Commit.zs 1024) m ∧
    KeepTls (commitStack 64) sT 2 Two.pE Two.wE WarmProve.cellW scJ (Commit.zs 1024) m ∧
    ImageSource (commitStack 64) sT 2 WarmProve.cellW scJ m ∧ KeepCtx cx 2 4 m (Commit.zs 1024) ∧
    (∃ σ d, PinStart (wrt 64) sT 2 Two.pE Two.wE WarmProve.cellW 4 scJ m pin σ d) ∧
    At2 k m 8 (OutK (commitStack 64) sT Two.pE Two.wE 2 scJ m) (fun _ _ => False) cL
      (PL (wrt 64) sT 2 Two.pE Two.wE WarmProve.cellW scJ m (JInst sT 2 scJ 4 m (keepModel cx sT 2 scJ 4 m (Commit.zs 1024) pin) pin)) g st
      (relK sT 2 scJ m) := by
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  have hL := cContracts (B := 64) (S := 64) h1 flagsS h2 h3
  have hroom := rooms_host 64 64 h1 flagsS h3
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨p1, p2, p3⟩ := TwoState.commit_premises_two (G := slotOf) factsS threadsS
  obtain ⟨-, -, -, he⟩ := commit_fits (Nat.le_refl 64) (Nat.le_refl _) (Nat.le_refl (commitStack 64))
  have hr := he.runtime
  have hw : Weaker (wrtR 64 0x1000000) (wrt 64) := wrtR_wrt _ _
  have hc := keepCallees_placed (F := False) commit_placedS hroom.1 (Nat.le_refl 64) 0x1000000 (MemcpySpec.weak hw hL.memcpy)
    (MemsetSpec.weak hw hL.memset) hroom.2 (Nat.le_refl _) p1
  have p0 := p1.of_inv (TwoState.room_start factsS)
  obtain ⟨cx, hcx⟩ := exists_keepCtx (lanes := 4) p1 (by decide) (by decide)
  obtain ⟨st, hs⟩ := SetupRun.reached (keep_to_windows hk p0 hc
    (J := fun pin => JInst sT 2 scJ 4 _ (keepModel cx sT 2 scJ 4 _ (Commit.zs 1024) pin) pin)
    (jStart fun _ _ _ hps => keepModel_start (p0.weak hc.weaker) (by omega) hcx hps))
  rcases hs with ⟨pin, ⟨σ, d, hps⟩, g, hA⟩ | hs
  · exact ⟨k, _, pin, cx, g, st, hk, commit_placedS, contracts_joint _, by omega, he.transform, Nat.le_refl _, p1, p2, p3, hcx,
      ⟨σ, d, hps.weak hw⟩, At2.weaken hA fun h => h.weak hw⟩
  · exact (hs.2.elim (fun h => h.1) fun h => h TwoState.sized_two).elim

/-- So `RealSinkEntryAtLoop` speaks of a run on this host, which does not stop. -/
example : ∃ st, Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! transformLabel) st := by
  obtain ⟨k, m, pin, cx, g, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := c504_loop_premises
  exact ⟨st, (Deployment.C5.Target.RealSinkEntryAtLoop_holds _ _ _ _ _ _ _ _ _ _ _ _ _ m k pin cx g st h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).mono fun _ h => h.1⟩

#guard_axioms c504_c505_premises
#guard_axioms c504_loop_premises
#guard_axioms c506_premises
#guard_axioms c507_premises

end ProverX64V3Clmul.Runtime.Witness.Joint
