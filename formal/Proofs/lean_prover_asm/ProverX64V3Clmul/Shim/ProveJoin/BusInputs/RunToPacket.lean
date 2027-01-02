import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Carry
import ProverAsm.Commit.X64.Ood.Entry.ToPacketTarget
import ProverAsm.Heavy

/-!
# The run from the end of the build to the packet, at its end (2656 to 3748, x86-64)

`run_to_packet` joins the cuts of `build_to_packet` into one run to 3748, and says there what the run left (`Carried`), the commitment and the out-of-domain value (`StopAt`), that the words of `keptWords` are as at 2656, and that the frame has the public input's lanes. Each stop is one of the stages of the transcript's start, of the commitment and of the out-of-domain value.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Contract.Layout (DropTraceSpecNoStop traceBlocks)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Contract.Prove.EntryImage (At2656)
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open Deployment.C5.Target

variable [Host]

/-- The stops of the run from `s0` at 2656: of the transcript's start; of the commitment, from its start at 3267; or an end `Eo root` after 3673, in the state `root`. -/
def RunStops (Gt Gc : Stage) (Eo : MachineState → MachineState → Prop) (k : Nat) (s0 st : MachineState) : Prop :=
  StageStop Gt s0 st ∨ (∃ commit, Reaches s0 commit ∧ commit.pc = Host.addrOf (k + 3267) ∧ StageStop Gc commit st) ∨ ∃ root, Reaches s0 root ∧ root.pc = Host.addrOf (k + 3673) ∧ Eo root st

/-- The cuts of `PacketRun` as one run. -/
theorem PacketRun.flat {Gt Gc : Stage} {Eo : MachineState → MachineState → Prop} {k kc S T n : Nat} {rt : Runtime} {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {s0 commit : MachineState} (h0 : Reaches s0 commit) (hpc : commit.pc = Host.addrOf (k + 3267)) (h : PacketRun Gc Eo k kc rt S σ T pool wp cell sc msg sponge proof pv n commit) :
    Eventually (step1 Host.exe) (fun st ↦ RunStops Gt Gc Eo k s0 st ∨ st.pc = Host.addrOf (k + 3748) ∧ OodStop rt S σ T pool wp cell sc msg sponge proof commit.data st.data ∧
      KsAt st.data.dmem (proveCommitLoc.msg commit.data) msg ∧ WordsKept commit.data st.data lateWords ∧ reg st.data .rbp = BitVec.ofNat 64 (frameWord commit.data 1696)) commit := by
  have gc : ∀ {st}, StageStop Gc commit st → RunStops Gt Gc Eo k s0 st := fun h ↦ .inr (.inl ⟨_, h0, hpc, h⟩)
  refine (eventually_reaches h).bind fun s1 ⟨h, r1⟩ ↦ ?_
  rcases h with h | ⟨-, -, _, _, -, -, h⟩
  · exact .done _ (.inl (gc h))
  refine (eventually_reaches h).bind fun s2 ⟨h, r2⟩ ↦ ?_
  rcases h with h | ⟨-, h⟩
  · exact .done _ (.inl (gc h))
  refine (eventually_reaches h).bind fun root ⟨h, r3⟩ ↦ ?_
  rcases h with h | ⟨hroot, -, h⟩
  · exact .done _ (.inl (gc h))
  have eo : ∀ {st}, Eo root st → RunStops Gt Gc Eo k s0 st := fun h ↦ .inr (.inr ⟨_, h0.trans (r1.trans (r2.trans r3)), hroot, h⟩)
  refine h.bind fun s4 h ↦ ?_
  rcases h with h | ⟨-, -, h⟩
  · exact .done _ (.inl (eo h))
  refine h.bind fun s5 h ↦ ?_
  rcases h with h | ⟨-, -, -, h⟩
  · exact .done _ (.inl (eo h))
  refine h.bind fun s6 h ↦ ?_
  rcases h with h | ⟨-, h⟩
  · exact .done _ (.inl (eo h))
  refine h.bind fun s7 h ↦ ?_
  rcases h with h | ⟨-, -, -, -, _, _, _, -, -, h⟩
  · exact .done _ (.inl (eo h))
  refine h.bind fun s8 h ↦ ?_
  rcases h with h | ⟨-, h⟩
  · exact .done _ (.inl (eo h))
  refine h.mono fun st h ↦ ?_
  rcases h with h | ⟨h1, h2, h3, -, h4, h5⟩
  · exact .inl (eo h)
  · exact .inr ⟨h1, h2, h3, h4, h5⟩

/-- **From the end of the build (2656) to the packet (3748), in one run.** The premises are those of `build_to_packet`. At 3748, with the runtime at `σ'` and the scratches' lines `lines`: what the run left since 2656, the facts of `ood_sample`'s end from the state `m3` at 3267, where the message's address, its size and the rate are as at 2656, and the kept words. -/
theorem run_to_packet {Eo : MachineState → MachineState → Prop} {k kn ks kf kg kc kv kh : Nat} {M : SubSite} (hEo : ∀ root s, StageStop (oodCallStage kh kv M) root s → Eo root s)
    (hP : ProverAsm.Commit.X64.Absorb.CodePlaced commitCode) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf) (hkg : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    (hkc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc) (hkv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hkh : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh) {rt : Runtime} {S S0 Sw Sd : Nat}
    {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {iv pi : Digest256} {p : BitVec 64} {len : Nat} {w : BitVec 64}
    {m : MachineData} (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw)
    (hS : commitStack S0 ≤ S) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S)
    (hmle : MleEnds M rt (transformStack S0) cell (sc.tbs 0) sc.off T msg.length (proveCommitLoc.logN m))
    (b : At2656 rt S σ T pool wp cell sc msg iv pi p len w m) (hI : ImageSource S σ T cell sc m) (h4 : proveCommitLoc.rate m ≤ 4) :
    Eventually (step1 Host.exe) (fun st ↦ RunStops (transcriptStage kh) (commitStage (transformCalls kg kc) k kn ks kf) Eo k ⟨m, Host.addrOf (k + 2656)⟩ st ∨
      st.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines σ3 m3, Carried rt S σ T pool wp cell sc (traceBlocks m.dmem (frameAt m 536)) m σ' lines st.data ∧
        StopAt rt S σ3 T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) m3 σ' lines (Given σ T sc (traceBlocks m.dmem (frameAt m 536)) m) st.data ∧
        (rspOf m3 = rspOf m ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m ∧ proveCommitLoc.logN m3 = proveCommitLoc.logN m ∧ proveCommitLoc.rate m3 = proveCommitLoc.rate m) ∧
        KsAt st.data.dmem (proveCommitLoc.msg m) msg ∧ WordsKept m st.data ∧ (∀ w ∈ inputSlots pi, WordAt st.data.dmem (frameAt m w.1) 8 w.2.toNat) ∧ reg st.data .rbp = BitVec.ofNat 64 (frameWord m3 1696)) ⟨m, Host.addrOf (k + 2656)⟩ := by
  refine (eventually_reaches (build_to_packet_input hEo hP hp hkn hks hkf hkg hkc hkv hkh hR hbudget hbc hSw hS hdrop hSd hmle b hI h4)).bind fun commit ⟨h, r0⟩ ↦ ?_
  rcases h with h | ⟨hpc, σ3, pv, hi, e1, e2, e3, -, -, he, hw, ⟨hst, hpv⟩, h⟩
  · exact .done _ (.inl (.inl h))
  refine (PacketRun.flat r0 hpc h).mono fun st h ↦ h.imp_right ?_
  rintro ⟨h1, h2, h3, h5, h6⟩
  obtain ⟨σ', lines, hC, hA⟩ := carried_of_stop hst hpv hw.1 b.commit.2.2.2.1.2.2.1 b.commit.2.2.2.2.1 b.start.frame b.lend he h2
  have hin : ∀ w ∈ inputSlots pi, WordAt st.data.dmem (frameAt m w.1) 8 w.2.toNat := fun w hx ↦ by
    have hl : w.1 ∈ lateWords := (by decide : ∀ o ∈ [912, 1336, 128, 904], o ∈ lateWords) w.1 (List.mem_map_of_mem (f := Prod.fst) hx)
    refine (hi w hx).of_agree fun i h8 ↦ ?_
    have h := h5.2 w.1 hl i h8
    rwa [show frameAt commit.data w.1 = frameAt m w.1 by unfold frameAt; rw [hw.1]] at h
  exact ⟨h1, σ', lines, σ3, commit.data, hC, hA, ⟨hw.1, e1, e2, e3⟩, e1 ▸ h3, hw.trans h5.early, hin, h6⟩

#guard_axioms PacketRun.flat
#guard_axioms run_to_packet

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
