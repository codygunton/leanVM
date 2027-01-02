import ProverAsm.Commit.X64.Ood.StageNamed
import ProverAsm.Commit.X64.Ood.Entry.Chain
import ProverAsm.Commit.X64.Ood.Entry.PacketTarget
import ProverAsm.Commit.X64.Ood.Entry.PreCommitTarget
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# C5.08, its second half: from the build's end to the packet at 3748

`build_to_packet` is the run of `cpu::prove_execution` from 2656 to 3748 in the nested form of C5.08: the commitment's start (3267), the first call of `transform`
(3567) and its return (3568), the commitment's end (3673), the state with the root in the transcript (3677), the calls of `sample_vec` and of `mle_eval_par` with their
returns, and 3748. Each stop on the way is a named stop of the stage of its part, for the run from the start of that part:

- the growth of the proof in the transcript's start (`transcriptStage`);
- the commitment (`commitStage`);
- `add_root`, `sample_vec`, `mle_eval_par` and the growth of the proof (`oodCallStage`).

The premises are the placed code, the library's contracts, the facts at 2656 (`At2656` and the loaded image), and two contracts that are not proved here: the drop of
the trace (`DropTraceSpecNoStop`), and `mle_eval_par` with named ends (`MleEnds`).
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Contract.Layout (DropTraceSpecNoStop traceBlocks)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Contract.Prove (CommitSizes)
open ProverAsm.Contract.Prove.EntryImage (At2656)
open ProverAsm.Contract.Transcript (sizesOf sizeSlots announced announcedBytes)
open ProverAsm.Statement.TranscriptTier (rootObserved)

section
variable [Host]

/-- **The run from 3267 to 3748 with its cuts.** `commit` is the state at 3267, `n` the log-size of the committed stack, `Gc` the stage of the commitment, and `Eo root` the ends after 3673, where the state is `root`. At 3748 the words of `lateWords` are as at 3267, and RBP is the one at 1696. -/
def PacketRun (Gc : Stage) (Eo : MachineState → MachineState → Prop) (k kc : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (sponge : Sponge) (proof : List UInt8) (pv : ProverAsm.Statement.TranscriptTier.VecHdr) (n : Nat) (commit : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun transform => StageStop Gc commit transform ∨
    transform.pc = Kraken.label! transformLabel ∧ retOf transform.data = Host.addrOf (k + 3568) ∧
    ∃ Sr Ss, Sr + 8 ≤ S ∧
      TransformCallTo (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc)) rt Sr Ss 4 σ T pool wp cell sc msg commit.data transform.data ∧
      Eventually (step1 Host.exe) (fun transformed => StageStop Gc commit transformed ∨
        RetOf (fun _ _ => True) transform.data transformed ∧
        Eventually (step1 Host.exe) (fun root => StageStop Gc commit root ∨
          root.pc = Host.addrOf (k + 3673) ∧
          CommitEnd rt S σ T pool wp cell sc msg commit.data root.data ∧
          Eventually (step1 Host.exe) (fun rooted => Eo root rooted ∨
            rooted.pc = Host.addrOf (k + 3677) ∧
            AtOodHeld rt S σ T pool wp cell sc msg sponge proof pv commit.data rooted.data ∧
            let point := (sampledN (rootObserved sponge (commitRoot commit.data msg)) n).1
            Eventually (step1 Host.exe) (fun sample => Eo root sample ∨
              sample.pc = Kraken.label! ProverAsm.Statement.TranscriptTier.sampleVecSym ∧
              retOf sample.data = Host.addrOf (k + 3681) ∧
              reg sample.data .rdi = frameAt commit.data 320 ∧
              Eventually (step1 Host.exe) (fun sampled => Eo root sampled ∨
                RetOf (fun _ d => ProverAsm.Statement.VecEAt (fun _ => True) d.dmem (frameAt commit.data 320) point) sample.data sampled ∧
                Eventually (step1 Host.exe) (fun eval => Eo root eval ∨
                  eval.pc = Kraken.label! mleEvalParLabel ∧ retOf eval.data = Host.addrOf (k + 3690) ∧
                  reg eval.data .rdi = frameAt commit.data 1344 ∧
                  reg eval.data .rsi = proveCommitLoc.msg commit.data ∧
                  ∃ Se σe lines, Se + 8 ≤ S ∧
                    let evalSc := { sc with lines := lines }
                    MleEvalParPre rt Se σe T pool wp cell evalSc msg point eval.data ∧
                    Eventually (step1 Host.exe) (fun evaluated => Eo root evaluated ∨
                      RetOf (MleEvalParPost rt Se σe T pool wp cell evalSc msg point) eval.data evaluated ∧
                      Eventually (step1 Host.exe) (fun st => Eo root st ∨
                        st.pc = Host.addrOf (k + 3748) ∧
                        OodStop rt S σ T pool wp cell sc msg sponge proof commit.data st.data ∧
                        KsAt st.data.dmem (proveCommitLoc.msg commit.data) msg ∧
                        (∀ i < 168, st.data.dmem.get? (frameAt rooted.data 2192 + BitVec.ofNat 64 i) =
                          rooted.data.dmem.get? (frameAt rooted.data 2720 + BitVec.ofNat 64 i)) ∧
                        WordsKept commit.data st.data lateWords ∧ reg st.data .rbp = BitVec.ofNat 64 (frameWord commit.data 1696))
                        evaluated) eval) sampled) sample) rooted) root) transformed) transform) commit

/-- A piece of the run from a state that `s0` reaches: each state at its end is reached from `s0` too. -/
theorem from_reached {Q R : MachineState → Prop} {s0 a : MachineState} (h0 : Reaches s0 a) (h : Eventually (step1 Host.exe) Q a)
    (hR : ∀ s, Reaches s0 s → Q s → R s) : Eventually (step1 Host.exe) R a :=
  (eventually_reaches h).mono fun _ ⟨hq, hr⟩ => hR _ (h0.trans hr) hq

theorem Tied.named {G : Stage} {s0 s : MachineState} (h : Tied G s0 s) (hr : Reaches s0 s) : StageStop G s0 s := h.resolve_right fun hn => hn hr

omit [Host] in
/-- The proof after the sizes has 192 bytes. -/
theorem announcedBytes_length [Kraken.Labels] (m : MachineData) : (announcedBytes (sizesOf m)).length = 192 := by
  simp [announcedBytes, sizesOf, sizeSlots, E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- **From the rooted state to the packet**: `ood_sample` with its cuts, the stops named. -/
theorem rooted_to_packet {N : MachineState → Prop} {k kv kh kr kx Sr S : Nat} {M : SubSite} {s0 : MachineState}
    (hN : ∀ s, StageStop (oodCallStage kh kv M) s0 s → N s)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx) (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh) {rt : Runtime} {S0 : Nat}
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hS0 : S0 + 112 ≤ Sr) (hSr : Sr + 8 ≤ S) (hSd : 408 ≤ Sr)
    {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64} {m0 : MachineData} (hlen : proof.length = 192)
    (hmle : ∀ n, n = proveCommitLoc.logN m0 → MleEnds M rt Sr cell (sc.tbs 0) sc.off T msg.length n)
    (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m0) (e : OodEntry S σ T pool wp cell sc msg sponge proof pv p m0) {rooted : MachineState}
    (hpc : rooted.pc = Host.addrOf (k + 3677)) (hat : AtOodHeld rt S σ T pool wp cell sc msg sponge proof pv m0 rooted.data)
    (hmsg : proveOodLoc.stack rooted.data = proveCommitLoc.msg m0) (hkept : WordsKept m0 rooted.data lateWords) (h0 : Reaches s0 rooted) :
    let point := (sampledN (rootObserved sponge (commitRoot m0 msg)) (proveCommitLoc.logN m0)).1
    Eventually (step1 Host.exe) (fun sample => N sample ∨
      sample.pc = Kraken.label! ProverAsm.Statement.TranscriptTier.sampleVecSym ∧
      retOf sample.data = Host.addrOf (k + 3681) ∧
      reg sample.data .rdi = frameAt m0 320 ∧
      Eventually (step1 Host.exe) (fun sampled => N sampled ∨
        RetOf (fun _ d => ProverAsm.Statement.VecEAt (fun _ => True) d.dmem (frameAt m0 320) point) sample.data sampled ∧
        Eventually (step1 Host.exe) (fun eval => N eval ∨
          eval.pc = Kraken.label! mleEvalParLabel ∧ retOf eval.data = Host.addrOf (k + 3690) ∧
          reg eval.data .rdi = frameAt m0 1344 ∧
          reg eval.data .rsi = proveCommitLoc.msg m0 ∧
          ∃ Se σe lines, Se + 8 ≤ S ∧
            let evalSc := { sc with lines := lines }
            MleEvalParPre rt Se σe T pool wp cell evalSc msg point eval.data ∧
            Eventually (step1 Host.exe) (fun evaluated => N evaluated ∨
              RetOf (MleEvalParPost rt Se σe T pool wp cell evalSc msg point) eval.data evaluated ∧
              Eventually (step1 Host.exe) (fun st => N st ∨
                st.pc = Host.addrOf (k + 3748) ∧
                OodStop rt S σ T pool wp cell sc msg sponge proof m0 st.data ∧
                KsAt st.data.dmem (proveCommitLoc.msg m0) msg ∧
                (∀ i < 168, st.data.dmem.get? (frameAt rooted.data 2192 + BitVec.ofNat 64 i) =
                  rooted.data.dmem.get? (frameAt rooted.data 2720 + BitVec.ofNat 64 i)) ∧
                WordsKept m0 st.data lateWords ∧ reg st.data .rbp = BitVec.ofNat 64 (frameWord m0 1696))
                evaluated) eval) sampled) sample) rooted := by
  obtain ⟨m, pc⟩ := rooted
  obtain rfl : pc = _ := hpc
  obtain ⟨σ', lines, buf, cap, hpre, ha, hho, hw, hdat⟩ := hat
  have hS : 8 ≤ S := by omega
  have hfa : ∀ o, frameAt m o = frameAt m0 o := fun o => by unfold frameAt; rw [ha.rsp]
  have hlog : proveOodLoc.logN m = proveCommitLoc.logN m0 := hw.1
  have hl : (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m0 msg)).length = 224 := by
    rw [List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes, hlen]
  have hrun := ood_cutsIn (sc := { sc with lines := lines }) (Stp := Tied (oodCallStage kh kv M) s0) (B := fun _ => True) hp .rfl .rfl .rfl hS hSr
    (by simp only [ProverAsm.Statement.TranscriptTier.duplexStack]; omega)
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx) (sampleVec_tied (by simp [oodCallStage]) hpv hpx hmal hS0 hSd)
    (mleEvalPar_tied (by simp [oodCallStage]) (hmle _ hlog))
    (fun σ v hc hlt => reserveIn_full (reserveFull_tied (by simp [oodCallStage]) hpr hph hmal hre (by omega)) σ v (by rw [hc]; exact hlt) (by omega)) hpre
  dsimp only
  rw [show zOf (rootObserved sponge (commitRoot m0 msg)) m = sampledN (rootObserved sponge (commitRoot m0 msg)) (proveCommitLoc.logN m0) by rw [← hlog],
    hfa, hfa, show proveOodLoc.stack m = proveCommitLoc.msg m0 from hmsg] at hrun
  refine from_reached h0 hrun fun sample h1 ⟨a1, a2, a3, hs1⟩ => .inr ⟨a1, a2, a3, from_reached h1 hs1 fun sampled h2 hs => ?_⟩
  rcases hs with ⟨b1, hs2⟩ | hs
  swap
  · exact .inl (hN _ (Tied.named hs h2))
  refine .inr ⟨b1, from_reached h2 hs2 fun eval h3 ⟨c1, c2, c3, c4, σe, c5, hs3⟩ =>
    .inr ⟨c1, c2, c3, c4, Sr, σe, lines, hSr, c5, from_reached h3 hs3 fun evaluated h4 hs => ?_⟩⟩
  rcases hs with ⟨d1, hs4⟩ | hs
  swap
  · exact .inl (hN _ (Tied.named hs h4))
  refine .inr ⟨d1, from_reached h4 hs4 fun st h5 hs => ?_⟩
  rcases hs with ⟨hpc, hend⟩ | hs
  · obtain ⟨_, hpost, hmore, -⟩ := id hend
    exact .inr ⟨hpc, ood_stop hS h e hpre ha hho hw hdat hend, message_to_end hS h e ha hpost, hmore.data, words_to_end h.2.2.2.1 hS e ha hkept hpost⟩
  · exact .inl (hN _ (Tied.named hs h5))

/-- **From the commitment's start to the packet**, the stops named. -/
theorem commit_to_packet {Eo : MachineState → MachineState → Prop} {k kn ks kf kg kc kv kh : Nat} {M : SubSite} (hEo : ∀ root s, StageStop (oodCallStage kh kv M) root s → Eo root s)
    (hP : ProverAsm.Commit.X64.Absorb.CodePlaced commitCode) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hkn : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn) (hks : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks)
    (hkf : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf) (hkg : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    (hkc : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc) (hkv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hkh : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh) {rt : Runtime} {S S0 Sw : Nat}
    {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {p : BitVec 64} {m0 : MachineData}
    (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off) (hbudget : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S)
    (hlen : proof.length = 192) (hmle : MleEnds M rt (transformStack S0) cell (sc.tbs 0) sc.off T msg.length (proveCommitLoc.logN m0))
    (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m0) (e : OodEntry S σ T pool wp cell sc msg sponge proof pv p m0)
    (hmsg : proveCommitLoc.msg m0 ≠ 0) (hI : ImageSource S σ T cell sc m0) (hz : CommitSizes msg m0) (h4 : proveCommitLoc.rate m0 ≤ 4) :
    PacketRun (commitStage (transformCalls kg kc) k kn ks kf) Eo k kc rt S σ T pool wp cell sc msg sponge proof pv (proveCommitLoc.logN m0) ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨ka, hpa⟩ := hC.addRoot
  obtain ⟨kx, hpx⟩ := hC.duplex
  obtain ⟨kr, hpr⟩ := hC.reserveBytes
  have hRC := hR
  obtain ⟨⟨-, -, -, -, -, -, hmal, -, hrea, -⟩, -⟩ := hRC
  obtain ⟨-, -, hn, hn'⟩ := stack_eqs S0
  have hS8 : 8 ≤ S := by omega
  have h0 : Reaches ⟨m0, Host.addrOf (k + 3267)⟩ ⟨m0, Host.addrOf (k + 3267)⟩ := .refl _
  refine from_reached h0 (commit_visits_ret hP hp hkn hks hkf hkg hkc hR hbudget hbc hSw hS rfl rfl h (.of_ood h hS8 e hmsg) hI (sized_of_sizes hz h4) h0)
    fun transform h1 hs => ?_
  rcases hs with ⟨cx, pin, -, hv⟩ | hs
  swap
  · exact .inl hs
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos pin.b))
  rw [hw] at hv
  obtain ⟨⟨a1, a2, σt, lines, a, hc⟩, hv⟩ := hv
  refine .inr ⟨a1, a2, transformStack S0, sinkStack S0, by omega, ⟨_, _, _, _, _, _, _, _, hc⟩, from_reached h1 hv fun transformed h2 hs => ?_⟩
  rcases hs with ⟨⟨b1, b2⟩, hv⟩ | hs
  swap
  · exact .inl hs
  have hroot := hv.bind fun _ hs => hs.elim (fun hv => hv.visits.run) fun hs => .done _ (.inr hs)
  refine .inr ⟨⟨b1, b2, trivial⟩, from_reached h2 hroot fun root h3 hs => ?_⟩
  rcases hs with ⟨c1, c2, c3⟩ | hs
  swap
  · exact .inl hs
  refine .inr ⟨c1, c2, ?_⟩
  obtain ⟨m1, pc⟩ := root
  obtain rfl : pc = _ := c1
  refine from_reached (.refl _) (ood_entry_msgIn hp .rfl (addRoot_tied (G := oodCallStage kh kv M) (s0 := ⟨m1, Host.addrOf (k + 3673)⟩) List.mem_cons_self hpa hpx hpr hkh hmal hrea (Nat.le_refl _) (by omega))
    (by show 72 + 8 + max ProverAsm.Statement.TranscriptTier.duplexStack (S0 + 80) + 8 ≤ S; simp only [ProverAsm.Statement.TranscriptTier.duplexStack]; omega)
    h e c2 c3) fun rooted h4 hs => ?_
  rcases hs with ⟨d1, ⟨d2, d3, d4⟩, -⟩ | hs
  swap
  · exact .inl (hEo _ _ (Tied.named hs h4))
  exact .inr ⟨d1, d2, rooted_to_packet (N := Eo ⟨m1, Host.addrOf (k + 3673)⟩) (hEo _) hp hkv hpx hpr hkh hmal hrea (by omega) (by omega) (by omega) hlen (fun n hn => hn ▸ hmle) h e d1 d2 d3 d4 h4⟩

/-- The public input's digest in the frame, from the transcript's start on: `(offset from RSP, lane)`. -/
def inputSlots (pi : Digest256) : List (Nat × BitVec 64) := [(912, pi[0].toBitVec), (1336, pi[1].toBitVec), (128, pi[2].toBitVec), (904, pi[3].toBitVec)]

omit [Host] in
/-- The transcript's start writes them. -/
theorem inputSlots_mem [Kraken.Labels] (pi : Digest256) (m : MachineData) : ∀ w ∈ inputSlots pi, w ∈ ProverAsm.Contract.Transcript.initWords pi m :=
  List.forall_mem_cons.2 ⟨.tail _ (.tail _ (.head _)), List.forall_mem_cons.2 ⟨.tail _ (.tail _ (.tail _ (.head _))), List.forall_mem_cons.2 ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
    List.forall_mem_cons.2 ⟨.tail _ (.head _), fun _ h => nomatch h⟩⟩⟩⟩

/-- **From the build's end to the packet**, the stops named, with the public input's lanes in the frame at the commitment's start. -/
theorem build_to_packet_input {Eo : MachineState → MachineState → Prop} {k kn ks kf kg kc kv kh : Nat} {M : SubSite} (hEo : ∀ root s, StageStop (oodCallStage kh kv M) root s → Eo root s)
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
    Eventually (step1 Host.exe) (fun commit => StageStop (transcriptStage kh) ⟨m, Host.addrOf (k + 2656)⟩ commit ∨ commit.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
      (∀ w ∈ inputSlots pi, WordAt commit.data.dmem (frameAt m w.1) 8 w.2.toNat) ∧
      proveCommitLoc.msg commit.data = proveCommitLoc.msg m ∧
      proveCommitLoc.logN commit.data = proveCommitLoc.logN m ∧ proveCommitLoc.rate commit.data = proveCommitLoc.rate m ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg commit.data ∧
      ImageSource S σ' T cell sc commit.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) pv 8 commit.data ∧
      WordsKept m commit.data ∧
      (Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' commit.data ∧ ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q) ∧
      PacketRun (commitStage (transformCalls kg kc) k kn ks kf) Eo k kc rt S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) pv
        (proveCommitLoc.logN m) commit) ⟨m, Host.addrOf (k + 2656)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨_, hpx⟩ := hC.duplex
  obtain ⟨_, hpr⟩ := hC.reserveBytes
  have hRC := hR
  obtain ⟨⟨-, -, -, -, -, -, hmal, -, hrea, -⟩, -⟩ := hRC
  obtain ⟨-, -, -, hn⟩ := stack_eqs S0
  refine from_reached (.refl _) (drop_commit_to (Sr := S0 + 80) hp hpx (reserveFull_tied (G := transcriptStage kh) (s0 := ⟨m, Host.addrOf (k + 2656)⟩) List.mem_cons_self hpr hkh hmal hrea (Nat.le_refl _)) hdrop hSd
    (by simp only [ProverAsm.Statement.TranscriptTier.duplexStack]; omega) (by omega) b.commit b.start b.trace b.regions b.lend b.late) fun st h1 hs => ?_
  rcases hs with ⟨hpc, σ1, m1, σ', pv, hr1, -, hmsg, hst, hq, hc, he, hfr⟩ | hs
  swap
  · exact .inl (Tied.named hs h1)
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at hmsg hst hq hc he hfr
  have hr : rspOf d = rspOf m := hq.post.rsp.trans hr1
  have hword : ∀ o ∈ sizeSlots ++ [1840, 1992, 2000], frameWord d o = frameWord m o := fun o hm => by
    show wordOf d.dmem (frameAt d o) 8 = wordOf m.dmem (frameAt m o) 8
    rw [show frameAt d o = frameAt m o by unfold frameAt; rw [hr]]
    refine wordOf_congr fun i hi => ?_
    rw [show frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) from addr_add _ _ _]
    exact hfr _ (late_slots.1 o hm i hi).1 (late_slots.1 o hm i hi).2
  have hlog : proveCommitLoc.logN d = proveCommitLoc.logN m := hword 1992 (by decide)
  have hrate : proveCommitLoc.rate d = proveCommitLoc.rate m := hword 136 (by decide)
  have hI' := hI.still hst.1 b.commit.2.2.2.1.1 b.start.frame.1 b.start.frame.2.1 b.lend.live b.commit.2.2.2.2.2.2.2.2.1 hr
  have hkept : WordsKept m d := ⟨hr, fun o ho i hi => by
    have hl := (by decide +kernel : ∀ o ∈ keptWords, ∀ i < 8, (8 ≤ o + i ∧ o + i < 2888) ∧ ∀ s ∈ lateSlots, o + i < s.1 ∨ s.1 + s.2 ≤ o + i) o ho i hi
    rw [show frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) from addr_add _ _ _]
    exact hfr _ hl.1 hl.2⟩
  refine .inr ⟨rfl, σ', pv, fun w hw => ?_, hmsg, hlog, hrate, hc, hI', he, hkept, hst, ?_⟩
  · rw [show frameAt m w.1 = frameAt m1 w.1 by unfold frameAt; rw [hr1]]
    exact hq.words w (inputSlots_mem _ _ w hw)
  rw [← hlog]
  have hlen := announcedBytes_length m
  rw [← hlog] at hmle
  have hmsg0 : proveCommitLoc.msg d ≠ 0 := by rw [hmsg]; exact b.msgNe
  rw [← hrate] at h4
  generalize announcedBytes (sizesOf m) = proof at he hlen ⊢
  exact commit_to_packet hEo hP hp hkn hks hkf hkg hkc hkv hkh hR hbudget hbc hSw hS hlen hmle hc he hmsg0 hI'
    (b.sizes.of_words fun o hm => hword o (List.mem_append_right _ hm)) h4

/-- **From the build's end to the packet**, the stops named. -/
theorem build_to_packet {Eo : MachineState → MachineState → Prop} {k kn ks kf kg kc kv kh : Nat} {M : SubSite} (hEo : ∀ root s, StageStop (oodCallStage kh kv M) root s → Eo root s)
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
    Eventually (step1 Host.exe) (fun commit => StageStop (transcriptStage kh) ⟨m, Host.addrOf (k + 2656)⟩ commit ∨ commit.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
      proveCommitLoc.msg commit.data = proveCommitLoc.msg m ∧
      proveCommitLoc.logN commit.data = proveCommitLoc.logN m ∧ proveCommitLoc.rate commit.data = proveCommitLoc.rate m ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg commit.data ∧
      ImageSource S σ' T cell sc commit.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) pv 8 commit.data ∧
      WordsKept m commit.data ∧
      (Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ' commit.data ∧ ∀ q, InRegions (pv.block 1) q → Lent σ m (traceBlocks m.dmem (frameAt m 536)) q) ∧
      PacketRun (commitStage (transformCalls kg kc) k kn ks kf) Eo k kc rt S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) pv
        (proveCommitLoc.logN m) commit) ⟨m, Host.addrOf (k + 2656)⟩ :=
  (build_to_packet_input hEo hP hp hkn hks hkf hkg hkc hkv hkh hR hbudget hbc hSw hS hdrop hSd hmle b hI h4).mono fun _ h => h.imp_right fun ⟨h1, σ', pv, _, h2⟩ => ⟨h1, σ', pv, h2⟩

end

#guard_axioms rooted_to_packet
#guard_axioms commit_to_packet
#guard_axioms build_to_packet_input
#guard_axioms build_to_packet

end Deployment.C5.Target
