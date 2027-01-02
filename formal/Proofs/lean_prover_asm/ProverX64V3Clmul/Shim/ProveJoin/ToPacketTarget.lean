import ProverAsm.Commit.X64.Ood.Entry.ToPacketTarget
import ProverAsm.Contract.Prove.Handoff.RetainedLate
import ProverAsm.Contract.Prove.ReferenceStack
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverX64V3Clmul.Shim.P0910.Build
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverX64V3Clmul.Runtime.MetPlaces
import ProverAsm.Runtime.X64.Reach
import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Heavy

/-!
# C5.08: one call of Prove from its entry to the packet at 3748 (x86-64)

- `prove_to_buildEnd_each`: each execution `r` of `leanvm_prover_prove` from a legal entry comes to the end of the build (2656) with what the commitment needs (`AtBuildEnd`), or has an end of `BuildEach`
  before it (`EarlierEnd`). `RunRows.reference` says that the committed words are those of the reference witness `W`.
- `AtBuildEnd.run`: each way on from the end of the build goes through the commitment, the call and the return of `transform`, the root, the calls and returns of `sample_vec` and `mle_eval_par`, to the packet at
  3748, or to an end of the part that it is in (`CommitRun`).

`EachTarget.lean` has the text on each execution.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace PoolOwn OrOff)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)

section
variable [Host]

/-- **The places of the code that the stops of the commitment name**: `finish_grow` of the transcript's crate at `kh`, `sample_vec` at `kv`, `MerkleBuilder::new` at `kn`, `standard` at `ks`,
`MerkleBuilder::finish` at `kf`, `finish_grow` of the standard library at `kg`, and the closure of the sink's `Once` at `kc`. -/
structure CommitPlaces (kn ks kf kg kc kv kh : Nat) : Prop where
  new : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn
  standard : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks
  finish : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf
  grow : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg
  once : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc
  sampleVec : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv
  growBytes : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh

/-- The places of the four functions whose allocations `evalParCalls` names: `mle_eval_par`, `mle_eval`, `packed_eq` and `fill_eq_table`. -/
structure EvalPlaces (km ke kp kf : Nat) : Prop where
  par : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km
  eval : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke
  packed : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp
  fill : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf

/-- **The run from the end of the build to the packet**: the commitment's start at 3267, and from there `PacketRun`. `Gt`, `Gc`: the stages of the transcript's start and of the commitment; `Eo root`: the ends after 3673, where the state is `root`. -/
def CommitRun (Gt Gc : Stage) (Eo : MachineState → MachineState → Prop) (k kc : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K) (iv pi : LeanVM.Protocol.Digest256)
    (built : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun commit => StageStop Gt built commit ∨ commit.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
    proveCommitLoc.msg commit.data = proveCommitLoc.msg built.data ∧
    proveCommitLoc.logN commit.data = proveCommitLoc.logN built.data ∧ proveCommitLoc.rate commit.data = proveCommitLoc.rate built.data ∧
    CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg commit.data ∧
    ImageSource S σ' T cell sc commit.data ∧
    OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf built.data)) (announcedBytes (sizesOf built.data)) pv 8 commit.data ∧
    WordsKept built.data commit.data ∧
    (Still S σ built.data (traceBlocks built.data.dmem (frameAt built.data 536)) σ' commit.data ∧ ∀ q, InRegions (pv.block 1) q → Lent σ built.data (traceBlocks built.data.dmem (frameAt built.data 536)) q) ∧
    PacketRun Gc Eo k kc rt S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf built.data)) (announcedBytes (sizesOf built.data)) pv
      (proveCommitLoc.logN built.data) commit) built

/-- **The end of the build (2656)** in the state `built`, for the input `x` and the reference witness `W`: what the commitment needs (`At2656`, the loaded image), the pool, and the message `msg`, which is `W`'s
stack without some of the zeros at its end. -/
structure AtBuildEnd (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb : BitVec 64) (tlsOff : Nat) (sc : Scratches) (msg : List K) (x : ProverAsm.Statement.Input)
    (W : LeanVM.Prover.Witness) (p : BitVec 64) (len : Nat) (w : BitVec 64) (built : MachineState) : Prop where
  pc : built.pc = Host.addrOf (k + 2656)
  tbs : sc.tbs 0 = tb
  off : sc.off = tlsOff
  threads : T < 2 ^ 64
  ready : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc built.data.dmem
  start : At2656 rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc msg (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) p len w built.data
  image : ImageSource S σ T (tb + addrOf workerIdDtpoffLabel) sc built.data
  logN : proveCommitLoc.logN built.data = W.layout.stackLog
  rate : proveCommitLoc.rate built.data = x.rho
  sizes : sizesOf built.data = ((W.layout.logMemory :: W.rows) ++ [x.rho]).map (BitVec.ofNat 64)
  msgLe : msg.length ≤ 2 ^ W.layout.stackLog
  words : ∀ i < 2 ^ W.layout.stackLog, msg.getD i 0 = W.stack.getD i 0

variable {b : ProverX64V3Clmul.Shim.Ctx} {H M : BitVec 64 → Prop} {σ : RtState} {tb cell : BitVec 64} {tlsOff cd So Sw : Nat} {a : BuildArgs} {x : ProverAsm.Statement.Input}
  {hold : List (BitVec 64 × Nat)} {ex : Execution x.prog} {W : LeanVM.Prover.Witness}

/-- **What stays over the build**, from the start `m` with the runtime at `σ`, the ready state's memory `M` and the arguments `a`, to its end `m'`: where the kept memory comes from (`RetainedAt`), what is as at the start (`StaysAt`), and the frame is the same. `freed`: the blocks that the trace's drop hands back next; `pool`: a count and a pool that were there at the start are those of the end (`PoolFrom`). -/
structure KeptTo (S : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (σ' : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m' : MachineData) : Prop where
  retained : RetainedAt σ M m σ' tb tlsOff T pool wp sc m'
  stays : StaysAt S σ M tb (buildFreed a m) m σ' T pool wp sc m'
  rsp : rspOf m' = rspOf m
  freed : ∀ b ∈ traceBlocks m'.dmem (frameAt m' 536), b ∈ buildFreed a m
  pool : PoolFrom σ m.dmem σ' T pool wp

/-- **The packet at the end of the build has what the commitment needs.** -/
theorem RetainedCut.atBuildEnd {rt : Runtime} {S : Nat} {pi : BitVec 64} {m cut : MachineData} {stop : MachineState} {Rp : ReplayFacts x.prog x.input ex}
    (h : RetainedCut rt S cd σ M tb tlsOff x pi hold a m cut stop) (hpc : stop.pc = Host.addrOf (cd + 2656)) (F : Entry rt S σ tb tlsOff x pi ex.memory Rp.steps hold a m)
    (R : BuildRest S σ tb tlsOff a m) (h8 : 8 ≤ S) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (hW : witness? x.prog x.input ex = some W) :
    ∃ σ' T pool wp sc msg p len, AtBuildEnd cd rt S σ' T pool wp tb tlsOff sc msg x W p len pi stop ∧ KeptTo S σ M tb tlsOff a m σ' T pool wp sc stop.data := by
  obtain ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, h3, hfr, P, -, -, hlend, hreg, Kp, hf, hst, hpf, -⟩ := h
  have hL := P.late Kp F R h8 ⟨chunk, h1, h2⟩ hf
  obtain ⟨hs, hle, hmu, hmem, hrows⟩ := F.rows.reference F.layout Rp.replay hW h1 h2
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨hrsp, -, -, -, htb, hoff, hT, hP, -, -, -, -, -, -, -, -, -, -, -, -, -, hmsg, hp0, -, -, -, -, -, -, -, -, -, hlog, -, -, -, hslots, hsizes, -, hlate⟩ := P
  have e536 : proveBuildLoc.trace m = frameAt stop.data 536 := by
    show off (rspOf m) 536 = off (rspOf stop.data) 536
    rw [hrsp]
  rw [e536] at hfr h3 hlend hreg hlate
  have hrate : proveCommitLoc.rate stop.data = x.rho := by
    show wordOf stop.data.dmem (rspOf stop.data + BitVec.ofNat 64 136) 8 = _
    rw [hrsp, ← F.rate.1]
    exact (hslots (frameAt m 136, 8, (reg m .r13).toNat) (by simp [proveBuildLoc])).2
  refine ⟨σb, T, pool, wp, sc, w.q.toList, _, _, ⟨hpc, htb, hoff, hT, hP,
    ⟨hL.state.commitPre (R.image.callImage F.runtime.1 h8 F.frame.top) hw, hL.start, ⟨_, _, _, h3⟩, hreg, hlend, hlate, by rw [hmsg]; exact hp0, hL.state.sizes⟩,
    hL.image, hlog.trans hmu, hrate, ?_, by rw [Array.length_toList]; exact hle, fun i hi => ?_⟩, Kp, hst, hrsp, fun b hb => List.mem_append_right _ (hfr ▸ hb), hpf⟩
  · rw [hsizes, hmem, hrows]
    rfl
  · rw [hs]
    simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList, Array.getElem?_append]
    split_ifs with hlt
    · rfl
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_replicate]
      split_ifs <;> rfl

/-- A stop of a stage of failed allocations is a stop entry. -/
theorem failStage_stop {calls : List (Label × Int64)} {s0 st : MachineState} (h : StageStop (failStage calls) s0 st) : AtStop st := by
  cases h with
  | lib mem at_ =>
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact (show FailStop st from at_).atStop
  | sub mem => exact nomatch mem
  | claim mem => exact nomatch mem
  | record mem => exact nomatch mem

/-- **`mle_eval_par` returns, or its run has a named end**: for a table that fits and fewer than `2^56` threads, an end of its stage; for any count of threads, a stop entry. -/
theorem mleEnds_of {cd : Nat} (K : ProverAsm.Contract.Prove.PlacedCode.RunCode cd) {rt : Runtime} {S0 Sw : Nat} {cell tb : BitVec 64} {off T len n km ke kp kf : Nat} (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hSw : jobStack S0 ≤ Sw) (hk : EvalPlaces km ke kp kf) (hp : ParFits len n) :
    (FewThreads T → MleEnds (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kf))) rt (transformStack S0) cell tb off T len n) ∧
      MleEnds (SubSite.place mleEvalParLabel AtStop) rt (transformStack S0) cell tb off T len n := by
  have hC := CommitCode.of_placed K.commit
  obtain ⟨_, h2⟩ := hC.claimShim
  obtain ⟨_, h3⟩ := hC.evalParRow
  obtain ⟨_, h6⟩ := hC.foldLadder
  obtain ⟨_, h8⟩ := hC.fillEqDoubling
  obtain ⟨_, h9⟩ := hC.claimShim2
  obtain ⟨⟨hfit, -, -, -, -, -, hmal, -, -, hpma, hfree, -, htls, hplt, -⟩, hdr, -⟩ := hR
  obtain ⟨-, hj, -, he⟩ := commit_fits hfit.1 hSw (Nat.le_refl (commitStack S0))
  have hs := ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_named_libc hk.par h2 h3 hk.eval hk.packed h6 hk.fill h8 h9 hfit.1 hmal hpma hfree htls hplt (hdr _ hj.evalRuntime hj.evalWorkers) he.eval
  refine ⟨fun hT => ⟨rfl, fun σ pool wp sc table point a1 a2 a3 a4 m hm => ?_⟩, rfl, fun σ pool wp sc table point a1 a2 a3 a4 m hm => ?_⟩
  · exact (hs σ T pool wp sc table point a1 a2 m hm).mono fun _ h => h.imp_right fun h => h.named ⟨hT, by rw [a3, a4]; exact hp.takes⟩
  · exact (eventually_reaches (hs σ T pool wp sc table point a1 a2 m hm)).mono fun _ ⟨h, hr⟩ => h.imp_right fun h => ⟨hr, h.elim (failStage_stop) (·.2)⟩

/-- **From the end of the build to the packet**: each part has its own stage, and the ends after 3673 are those of `oodCallStage`, or any stop entry where there are `2^56` threads or more. -/
theorem AtBuildEnd.run {kn ks kf kg kc kv kh km ke kp kq : Nat} (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hk : CommitPlaces kn ks kf kg kc kv kh) (hq : EvalPlaces km ke kp kq) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) (hcell : cell = tb + addrOf workerIdDtpoffLabel) {σ' : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    {msg : List K} {p w : BitVec 64} {len : Nat} {built : MachineState} (hρ : x.rho ≤ 4) (h : AtBuildEnd cd b.rt (execStack b + 8) σ' T pool wp tb tlsOff sc msg x W p len w built) :
    CommitRun (transcriptStage kh) (commitStage (transformCalls kg kc) cd kn ks kf) (StopIf (oodCallStage kh kv (SubSite.stage mleEvalParLabel (failStage (evalParCalls km ke kp kq)))) (FewThreads T)) cd kc b.rt (execStack b + 8) σ' T pool wp cell sc msg (fiatShamirIv (bytecodeWords x.prog))
      (publicInputDigest x.input) built := by
  subst hcell
  have K := runCode hl hm hcd
  have b1 := B.build
  have b2 := B.worker
  obtain ⟨e1, e2, e3, e4⟩ := stack_eqs b.rt.budget
  have hS : execStack b = b.S - 3968 := rfl
  obtain ⟨_, hd⟩ := K.dropTrace
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨m, pc⟩ := built
  obtain rfl : pc = _ := h.pc
  have hlog := h.logN
  have htb := h.tbs
  have hoff := h.off
  have hrate := h.rate
  dsimp only at hlog hrate
  subst htb hoff
  have hz := h.start.sizes
  have hmle := mleEnds_of (T := T) K B.contracts (show jobStack b.rt.budget ≤ Sw by omega) hq (show ParFits msg.length (proveCommitLoc.logN m) from by
    refine ⟨by rw [hlog]; exact h.msgLe, Nat.le_trans (by decide) hz.logGe, ?_⟩
    have h16 : 16 ≤ proveCommitLoc.logN m := hz.logGe
    rw [Nat.min_eq_right (Nat.le_trans (by decide : 10 ≤ 16) h16), hz.words]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by have h16 : 16 ≤ frameWord m 1992 := hz.logGe; show 10 ≤ frameWord m 1992 - 6; omega)) _))
  have run : ∀ M Eo, (∀ root s, StageStop (oodCallStage kh kv M) root s → Eo root s) → MleEnds M b.rt (transformStack b.rt.budget) (sc.tbs 0 + addrOf workerIdDtpoffLabel) (sc.tbs 0) sc.off T msg.length (proveCommitLoc.logN m) →
      CommitRun (transcriptStage kh) (commitStage (transformCalls kg kc) cd kn ks kf) Eo cd kc b.rt (execStack b + 8) σ' T pool wp (sc.tbs 0 + addrOf workerIdDtpoffLabel) sc msg (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) ⟨m, Host.addrOf (cd + 2656)⟩ := fun M Eo hEo hmle => by
    exact build_to_packet hEo K.commit hcd hk.new hk.standard hk.finish hk.grow hk.once hk.sampleVec hk.growBytes B.contracts rfl B.df.bcmp (by omega) (by omega)
      (ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop hd hlib.2.2.2.2.2.2.2.2.1 (Nat.le_refl _)) (by omega) hmle h.start h.image (by rw [hrate]; exact hρ)
  by_cases hT : FewThreads T
  · exact run _ _ (fun _ _ h => .inl h) (hmle.1 hT)
  refine run _ _ (fun root s h => ?_) hmle.2
  cases h with
  | lib mem => exact nomatch mem
  | claim mem => exact nomatch mem
  | record mem => exact nomatch mem
  | sub mem call entry ends =>
    simp only [oodCallStage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .inl (.sub (by simp [oodCallStage]) call entry ends)
    · exact .inl (.sub (by simp [oodCallStage]) call entry ends)
    · exact .inr ⟨hT, ends.2⟩
    · exact .inl (.sub (by simp [oodCallStage]) call entry ends)

/-- **From the start of the build (118) to its end**, or a stop of the build, in the execution `r`. -/
theorem start_to_end {r : Nat → MachineState} {i1 : Nat} {pi : BitVec 64} {Rp : ReplayFacts x.prog x.input ex} (h118 : (r i1).pc = Host.addrOf (cd + 118)) (F : Entry b.rt (execStack b + 8) σ tb tlsOff x pi ex.memory Rp.steps hold a (r i1).data)
    (hR : BuildRest (execStack b + 8) σ tb tlsOff a (r i1).data) (hpow : ProgramPowersAt σ (r i1).data.dmem) (hready : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M (r i1).data.dmem) (hsafe : MemSafe proveImageAll σ M) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (hW : witness? x.prog x.input ex = some W) :
    ∃ i, i1 ≤ i ∧ (BuildStopOf (PoolOwn r b.rt tb tlsOff) b.rt cd tb tlsOff (r i1).data (r i) ∨
      ∃ σ' T pool wp sc msg p len, AtBuildEnd cd b.rt (execStack b + 8) σ' T pool wp tb tlsOff sc msg x W p len pi (r i) ∧ KeptTo (execStack b + 8) σ M tb tlsOff a (r i1).data σ' T pool wp sc (r i).data) := by
  have b1 := B.build
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb tlsOff :=
    ColdLibsDf.of_contracts B.contracts B.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) B.worker
  have hE := (setupsEnd_run hr hbase B).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)
  have hs : r i1 = ⟨(r i1).data, Host.addrOf (cd + 118)⟩ := by rw [← h118]
  have on : ∀ {i : Nat}, BuildStopOf (OrOff (PoolOwn r b.rt tb tlsOff) r) b.rt cd tb tlsOff (r i1).data (r i) → BuildStopOf (PoolOwn r b.rt tb tlsOff) b.rt cd tb tlsOff (r i1).data (r i) :=
    fun h => h.imp_right fun ⟨h1, h2, Si, h3, σ, T, h⟩ => ⟨h1, h2, Si, h3, σ, T, h.1.on, h.2⟩
  obtain ⟨i2, a2, h⟩ := (packets_retained_all_ends (fun _ => hE) (runCode hl hm hcd) F hB hpow hR hready hsafe).along_trace hr hbase hs
  rcases h with h | ⟨-, _, -, h⟩
  · exact ⟨i2, a2, .inl (on h)⟩
  obtain ⟨i3, a3, h⟩ := h.along_trace hr hbase rfl
  rcases h with h | ⟨-, -, h⟩
  · exact ⟨i3, Nat.le_trans a2 a3, .inl (on h)⟩
  obtain ⟨i4, a4, h⟩ := h.along_trace hr hbase rfl
  rcases h with h | ⟨p4, h⟩
  · exact ⟨i4, Nat.le_trans a2 (Nat.le_trans a3 a4), .inl (on h)⟩
  exact ⟨i4, Nat.le_trans a2 (Nat.le_trans a3 a4), .inr (RetainedCut.atBuildEnd h p4 F hR (Nat.le_add_left _ _) hw hW)⟩

/-- **From the start of the build (118) to its end**, or a stop of the build, in the execution `r`, from `BuildStart`. -/
theorem BuildStart.to_buildEnd {r : Nat → MachineState} {i0 i1 : Nat} {Rp : ReplayFacts x.prog x.input ex} (h : BuildStart b H tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1) σ M hold a) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)) (hW : witness? x.prog x.input ex = some W) :
    ∃ i, i1 ≤ i ∧ (BuildStopOf (PoolOwn r b.rt tb tlsOff) b.rt cd tb tlsOff (r i1).data (r i) ∨
      ∃ σ' T pool wp sc msg p len, AtBuildEnd cd b.rt (execStack b + 8) σ' T pool wp tb tlsOff sc msg x W p len (reg (r i0).data .r8) (r i)) := by
  obtain ⟨-, h118, F, hR, hpow, _, _, _, _, _, _, _, _, _, _, -, -, -, hfrom, -, -⟩ := h
  exact (start_to_end h118 F hR hpow hfrom.ready hfrom.safe hr hbase hl hm hcd B hw hW).imp fun _ h => h.imp_right fun h => h.imp_right fun ⟨σ', T, pool, wp, sc, msg, p, len, h, _⟩ => ⟨σ', T, pool, wp, sc, msg, p, len, h⟩

/-- **The ends of `r` before the end of the build**, as `BuildEach` has them. -/
inductive EarlierEnd (md : SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop
  /-- A stop of the build, from its start at the place `j`. -/
  | build {j i : Nat} (le : j ≤ i) (start : (r j).pc = Host.addrOf (cd + 118)) (stop : BuildStopOf (PoolOwn r b.rt tb tlsOff) b.rt cd tb tlsOff (r j).data (r i))
  /-- Prove returned before it called `cpu::prove`. -/
  | early {i : Nat} (back : EarlyBack C₀ b tb tlsOff M x (r i))
  /-- Prove returned with status 18: the layout is too large. -/
  | late {i : Nat} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (run : SerialRun x program m1 y es) (back : LateBack Block b tb tlsOff M t x program y es (r i))
  /-- A stop of `start`, of `execute_with`, of `layout_of` or of a setup in them. -/
  | listed {i : Nat} (stop : RunStop md (ProverX64V3Clmul.DispKit.TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (ProverX64V3Clmul.DispKit.Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i))
  /-- `start` got no random bytes. -/
  | random {i : Nat} (end_ : ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r i)

/-- **Each execution of Prove comes to the end of the build, or has an end before it**, as `BuildEach` has them. -/
theorem prove_to_buildEnd_each {R : BitVec 64 → Prop} {S Sc k ks ke : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {md : SegRun.Top.SegMode} (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell tlsOff) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input, and the reference witness.
    (I : LegalCall b x R tb cell tlsOff M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) (hW : witness? x.prog x.input ex = some W)
    -- One execution, and the five functions for random bytes in it.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V)
    (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem) :
    (∃ i σ T pool wp sc msg p len w, AtBuildEnd cd b.rt (execStack b + 8) σ T pool wp tb tlsOff sc msg x W p len w (r i)) ∨
      EarlierEnd md C₀ b tb tlsOff cd M t x V e r := by
  rcases ProverAsm.Wave0.Build.buildEach (C₀ := C₀) hmd hl hm hp hcd hpl hks hke L.toBuildRunLink E hlk hxo hT0 B hge h1 h2 h3 ⟨I.hyp.align, I.hyp.df⟩ I hMx hv hρ hex Rp hparts hr hbase h0 hL hmask with
    (⟨i0, i1, σ, M', hold, a, -, h, -⟩ | ⟨-, ⟨i, h⟩ | ⟨i, program, m1, y, es, a1, a2, h⟩ | ⟨i, h, -⟩⟩) | ⟨-, i, h⟩
  · obtain ⟨i, hi, h' | ⟨σ', T, pool, wp, sc, msg, p, len, hb⟩⟩ := BuildStart.to_buildEnd h hr hbase hl hm hcd B L.claim hW
    · exact .inr (.build hi h.2.1 h')
    · exact .inl ⟨i, σ', T, pool, wp, sc, msg, p, len, _, hb⟩
  · exact .inr (.early h)
  · exact .inr (.late a1 a2 h)
  · exact .inr (.listed h)
  · exact .inr (.random h)

end

#guard_axioms mleEnds_of
#guard_axioms prove_to_buildEnd_each
#guard_axioms RetainedCut.atBuildEnd
#guard_axioms AtBuildEnd.run
#guard_axioms BuildStart.to_buildEnd

end Deployment.C5.Target
