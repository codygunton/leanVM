import ProverX64V3Clmul.Shim.ProveJoin.PiecesTarget
import ProverX64V3Clmul.Shim.ExecuteJoin.EachRun
import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Commit.X64.Rows.Backing
import ProverAsm.Heavy

/-!
# C5.08 on each execution: the text

`PacketReturn`: each execution of `leanvm_prover_prove` from a legal entry goes through the cuts of the commitment, in their order, to the packet at 3748 of `prove_execution`; or, after the last cut that it passed, it is at an end with a name.
**It has no proof yet.** `buildEnd_to_packet` (`EachCommitTarget.lean`) proves its second half, from the end of the build (`FromBuild`), if the caller's buffer at 3748 is as at the entry.

**An end excuses only its own part of the run.** Up to 2656 the ends are those of `FrontEnd`; from 2656 on each part has its one stage, and the failed call is one of a possible run from the state of `r` at the part's start. So a stop of the build is no excuse after 2656, and nothing is one after 3748.

**`2 ^ 56` threads or more.** If the count of threads that `TOPOLOGY` has in memory at 3673 is `2 ^ 56` or more, the computation of a capacity in `mle_eval_par` can overflow, and the code then stops at a panic. So for such a count, and only for it, a stop entry after 3673 is an end (`StopIf`). The count is the one in memory (`TopologyAt`), and nothing in the premises bounds it.

**An end counts only inside the call** (`NotLeft`): no place before it is at the return address of the call, at whatever RSP.

**What the text does not say.**
- That a run can succeed: that is `PacketRoutes`, a text of its own, also with no proof.
- That `r` was not at the address of the next cut, with other facts, before an end. The library's contracts do not say through which addresses a call runs.
- Which request failed, where the end is inside a dispatch of `execute_with` (`FrontEnd.task`): it can be another thread's, and `r` is the states of one thread. The open piece is `CauseOfExecute`.
- That the contract of `transform`'s sink holds at the first host: `TransformCallTo` has it at the host with data at the return address of the call (`exitOf`).
- That the failed call of a stage is a call of `r`: it is one of a possible run to the very state of `r`.

`waits_refused`, `wrong_packet_refused`: what the two texts refuse. `ProverEnd.packetCall_runs`, `ProverEnd.packetCall_runs_warm`: on a model host a legal first call and a legal later call, with a pool of two threads, have an execution, so the premises of `PacketReturn` do not exclude each other.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Closed (NoMemory NotLeft)
open ProverAsm.Statement.EachRun
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Statement.TranscriptTier (rootObserved)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)

section
variable [Host]

/-- **The pool at the end of the build**, against the entry: a count that `TOPOLOGY` has stays; a pool that is there stays, with its threads; a call that finds none makes the threads that it has more. -/
def PoolOf (c : PacketCall) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (built : MachineState) : Prop :=
  (∀ T0, TopologyAt T0 c.b.m0.dmem → T = T0) ∧ (¬ PoolUninit c.b.m0.dmem → SameThreads c.b.σ₀ σ) ∧
    (T = 1 ∨ 2 ≤ T ∧ PoolAt pool wp T built.data.dmem ∧ (PoolUninit c.b.m0.dmem → ∀ i, 0 < i → i < T → c.b.σ₀.tls i = 0 ∧ σ.tls i ≠ 0) ∧ (¬ PoolUninit c.b.m0.dmem → PoolAt pool wp T c.b.m0.dmem))

/-- **The packet at 3748**, in the state `st`: the claim, the point, the proof and the `ProverData` (`OodStop`), the committed words still at their address, and the 168 bytes of the `ProverData` as they were at 3677, in the state `rooted`.

- `rsp`, `kept`: the frame is where it was at 2656, in the state `built`, and its words `keptWords` are as they were there; `rbp`: RBP is the word at 1696;
- `buffer`: the caller's buffer, of `cap` bytes, is as at the entry of Prove. The 32 bytes of the output's struct are not: `start` writes there;
- `backing`: the `ProverData` has the plan of this commitment, made for the `T` threads of the process, from which the opening rebuilds rows. -/
structure Packet (c : PacketCall) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (msg : List K) (sponge : Sponge) (proof : List UInt8) (built commit rooted : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (c.cd + 3748)
  stop : OodStop c.b.rt (execStack c.b + 8) σ T pool wp (c.tb + addrOf workerIdDtpoffLabel) sc msg sponge proof commit st.data
  words : KsAt st.data.dmem (proveCommitLoc.msg commit) msg
  data : ∀ i < 168, st.data.dmem.get? (frameAt rooted 2192 + BitVec.ofNat 64 i) = rooted.dmem.get? (frameAt rooted 2720 + BitVec.ofNat 64 i)
  rsp : rspOf st.data = rspOf built
  rbp : WordAt st.data.dmem (frameAt st.data 1696) 8 (reg st.data .rbp).toNat
  kept : ∀ o ∈ keptWords, ∀ i < 8, st.data.dmem.get? (frameAt st.data o + BitVec.ofNat 64 i) = built.dmem.get? (frameAt built o + BitVec.ofNat 64 i)
  buffer : ∀ q, InRange c.b.buf c.b.cap q → st.data.dmem.get? q = c.b.m0.dmem.get? q
  backing : Deployment.C4.Target.DataBacking st.data.dmem (frameAt st.data 2192) T (proveCommitLoc.logN commit) (proveCommitLoc.rate commit) msg

/-- **The execution `r` from the end of the build, at its place `b`, to the packet**, each cut at its place. `G`, `ends`: as in `ToPacket`. -/
def FromBuild (c : PacketCall) (G : Stage) (r : Nat → MachineState) (ends : Prop) (b T : Nat) (pool wp : BitVec 64) (sc : Scratches) (msg : List K) : Prop :=
    let S := execStack c.b + 8
    let cell := c.tb + addrOf workerIdDtpoffLabel
    let sponge := announced (ProverAsm.Statement.Transcript.seeded (fiatShamirIv (bytecodeWords c.x.prog)) (publicInputDigest c.x.input)) (sizesOf (r b).data)
    let proof := announcedBytes (sizesOf (r b).data)
    -- the start of the commitment: 3267
    Next r (fun j ↦ ends ∧ StageStop (transcriptStage c.kh) (r b) (r j)) b fun m ↦ (r m).pc = Host.addrOf (c.cd + 3267) ∧ ∃ σ' pv,
      let commit := (r m).data
      let E := fun j ↦ ends ∧ StageStop (commitStage (transformCalls c.kg c.kc) c.cd c.kn c.ks c.kf) (r m) (r j)
      proveCommitLoc.msg commit = proveCommitLoc.msg (r b).data ∧ proveCommitLoc.logN commit = c.W.layout.stackLog ∧ proveCommitLoc.rate commit = c.x.rho ∧
      CommitPre c.b.rt S σ' T pool wp cell sc proveCommitLoc msg commit ∧ ImageSource S σ' T cell sc commit ∧ OodEntry S σ' T pool wp cell sc msg sponge proof pv 8 commit ∧
      -- the first call of `transform` and its return: 3567, 3568
      Next r E m fun t ↦ (r t).pc = Kraken.label! transformLabel ∧ retOf (r t).data = Host.addrOf (c.cd + 3568) ∧
        (∃ Sr Ss, Sr + 8 ≤ S ∧ @TransformCallTo (exitOf c.b) (@ClaimNull (exitOf c.b) (@ProverAsm.Commit.X64.Once.boxCalls (exitOf c.b) c.kc)) c.b.rt Sr Ss 4 σ' T pool wp cell sc msg commit (r t).data) ∧
      Next r E t fun t' ↦ BackFrom (r t).data (r t') ∧
      -- the result of the commitment: 3673
      Next r E t' fun q ↦ (r q).pc = Host.addrOf (c.cd + 3673) ∧ CommitEnd c.b.rt S σ' T pool wp cell sc msg commit (r q).data ∧
      let E := fun j ↦ ends ∧ StopIf (oodCallStage c.kh c.kv (SubSite.stage mleEvalParLabel G)) (∀ n, TopologyAt n (r q).data.dmem → FewThreads n) (r q) (r j)
      -- the root in the transcript: 3677
      Next r E q fun a ↦ (r a).pc = Host.addrOf (c.cd + 3677) ∧ AtOodHeld c.b.rt S σ' T pool wp cell sc msg sponge proof pv commit (r a).data ∧
      let point := (sampledN (rootObserved sponge (commitRoot commit msg)) c.W.layout.stackLog).1
      -- `sample_vec` and its return: 3680, 3681
      Next r E a fun s ↦ (r s).pc = Kraken.label! ProverAsm.Statement.TranscriptTier.sampleVecSym ∧ retOf (r s).data = Host.addrOf (c.cd + 3681) ∧ reg (r s).data .rdi = frameAt commit 320 ∧
      Next r E s fun s' ↦ BackFrom (r s).data (r s') ∧ ProverAsm.Statement.VecEAt (fun _ ↦ True) (r s').data.dmem (frameAt commit 320) point ∧
      -- `mle_eval_par` and its return: 3689, 3690
      Next r E s' fun v ↦ (r v).pc = Kraken.label! mleEvalParLabel ∧ retOf (r v).data = Host.addrOf (c.cd + 3690) ∧ reg (r v).data .rdi = frameAt commit 1344 ∧ reg (r v).data .rsi = proveCommitLoc.msg commit ∧
        ∃ Se σe lines, Se + 8 ≤ S ∧ MleEvalParPre c.b.rt Se σe T pool wp cell { sc with lines := lines } msg point (r v).data ∧
      Next r E v fun v' ↦ BackFrom (r v).data (r v') ∧ MleEvalParPost c.b.rt Se σe T pool wp cell { sc with lines := lines } msg point (r v).data (r v').data ∧
      -- the packet: 3748
      Next r E v' fun z ↦ Packet c σ' T pool wp sc msg sponge proof (r b).data commit (r a).data (r z)

/-- **The execution `r` from the entry to the packet**, each cut at its place, `T` threads with `route T`. `G`: the stage of `mle_eval_par`. `ends`: whether an end may take the place of a cut. -/
def ToPacket (c : PacketCall) (G : Stage) (e : BitVec 64) (r : Nat → MachineState) (ends : Prop) (route : Nat → Prop) : Prop :=
  let S := execStack c.b + 8
  -- the start of the build: 118
  Next r (fun j ↦ ends ∧ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) 0 fun s ↦ (r s).pc = Host.addrOf (c.cd + 118) ∧
  -- the end of the build: 2656
  Next r (fun j ↦ ends ∧ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) s fun b ↦ ∃ σ T pool wp sc msg p len w, route T ∧
    AtBuildEnd c.cd c.b.rt S σ T pool wp c.tb c.off sc msg c.x c.W p len w (r b) ∧ PoolOf c σ T pool wp (r b) ∧
    FromBuild c G r ends b T pool wp sc msg

/-! ## The text -/

/-- `r` is an execution of the call `c`. -/
abbrev PacketCall.Runs (c : PacketCall) (e : BitVec 64) (r : Nat → MachineState) : Prop := RunToExit c.b c.Sw c.S c.tb c.off e r

/-- **C5.08, which has no proof yet**: each execution of each legal call comes to the packet, or to an end with a name. That a run can succeed is `PacketRoutes`. -/
def PacketReturn : Prop := ∀ c : PacketCall, c.Legal → ∀ km ke kp kf, EvalPlaces km ke kp kf → ∀ e r, c.Runs e r → ToPacket c (failStage (evalParCalls km ke kp kf)) e r True fun _ ↦ True

/-- **A call that succeeds**: it is legal, it has an execution, and each of its executions comes to the packet, with no end in the place of a cut. -/
def Succeeds (c : PacketCall) (route : Nat → Prop) : Prop :=
  c.Legal ∧ (∃ e r, c.Runs e r) ∧ ∀ e r, c.Runs e r → ToPacket c (failStage []) e r False route

/-- **C5.08:routes, which has no proof**: three calls that succeed on one host: with one thread; a first call, which makes the pool; and a call that finds a pool. -/
def PacketRoutes : Prop :=
  (∃ c, Succeeds c (· = 1)) ∧ (∃ c, PoolUninit c.b.m0.dmem ∧ Succeeds c (2 ≤ ·)) ∧ ∃ c, ¬ PoolUninit c.b.m0.dmem ∧ Succeeds c (2 ≤ ·)

/-! ## What the texts refuse -/

variable {c : PacketCall} {G : Stage} {e : BitVec 64} {r : Nat → MachineState} {route : Nat → Prop}

/-- **An execution that never comes to the end of the build is refused**, if it has no end of the front (`front_refused`). What it waits for does not matter. -/
theorem waits_refused {km ke kp kf : Nat} (hc : c.Legal) (hk : EvalPlaces km ke kp kf) (hr : c.Runs e r) (never : ∀ i, (r i).pc ≠ Host.addrOf (c.cd + 2656)) (none : ∀ j, ¬ FrontEnd c.b c.cd c.ka c.kR c.kl e r j) : ¬ PacketReturn := fun h ↦ by
  obtain ⟨_, -, -, h | ⟨-, j, -, -, h | ⟨_, _, _, _, _, _, _, _, _, -, hb, -⟩⟩⟩ := h c hc km ke kp kf hk e r hr
  · exact none _ h.2
  · exact none _ h.2
  · exact never j hb.pc

/-- **A call is no success if at 3748 the `ProverData` is never the one of 3677.** -/
theorem wrong_packet_refused (h : ToPacket c G e r False route)
    (wrong : ∀ a z, a ≤ z → (r a).pc = Host.addrOf (c.cd + 3677) → (r z).pc = Host.addrOf (c.cd + 3748) →
      ∃ i < 168, (r z).data.dmem.get? (frameAt (r a).data 2192 + BitVec.ofNat 64 i) ≠ (r a).data.dmem.get? (frameAt (r a).data 2720 + BitVec.ofNat 64 i)) : False := by
  obtain ⟨_, -, -, h | ⟨-, b, -, -, h | ⟨_, _, _, _, _, _, _, _, _, -, -, -, h⟩⟩⟩ := h
  · exact h.1
  · exact h.1
  obtain ⟨m, -, -, h | ⟨-, _, _, -, -, -, -, -, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨t, -, -, h | ⟨-, -, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨t', -, -, h | ⟨-, h⟩⟩ := h
  · exact h.1
  obtain ⟨q, -, -, h | ⟨-, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨a, -, -, h | ⟨ha, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨s, h1, -, h | ⟨-, -, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨s', h2, -, h | ⟨-, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨v, h3, -, h | ⟨-, -, -, -, _, _, _, -, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨v', h4, -, h | ⟨-, -, h⟩⟩ := h
  · exact h.1
  obtain ⟨z, h5, -, h | h⟩ := h
  · exact h.1
  obtain ⟨i, hi, hn⟩ := wrong a z (by omega) ha h.pc
  exact hn (h.data i hi)

end

#guard_axioms waits_refused
#guard_axioms wrong_packet_refused

end Deployment.C5.Target
