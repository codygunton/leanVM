import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.EndNamed
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.EntryEnds
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.EntryNames
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Start
import ProverAsm.Heavy

/-!
# From `prove_execution`'s entry to 3748, in one execution

**`entry_to_packet`**: for the premises of a row (`FromExecution`), the execution comes from the entry of `prove_execution` to 3748 with what the stages say (`PacketReached`), or to one of the row's ends up to there. `PacketReached` speaks of the states at 118, at 2656, at 3267 and at 3748; `CommitReturned` at 3748 is to follow from it.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced MorePlaced)
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Contract.Transcript (sizesOf announced announcedBytes)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Shim.ProveExec (hF headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Trace TopoOwn PoolOwn OrOff setupsEnd_own)
open ProverX64V3Clmul.Mle.EvalPar (evalParCalls)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open Deployment.C5.Target

section
variable [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop}
  {szs secs sp sq sv} {Sw So cd : Nat} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ : RtState} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {mx : MachineData}
  {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **The run from 2656, in the state `m2`, is at 3748 in the state `m'`**, as `run_to_packet` says it, for the runtime at `σ'` at 2656. -/
def PacketEnd (rt : Runtime) (S : Nat) (σ' : RtState) (T' : Nat) (pool' wp' cell : BitVec 64) (sc' : Scratches) (msg : List K) (iv pi : Digest256) (m2 m' : MachineData) : Prop :=
  ∃ σe lines σ3 m3, Carried rt S σ' T' pool' wp' cell sc' (traceBlocks m2.dmem (frameAt m2 536)) m2 σe lines m' ∧
    ProverX64V3Clmul.Shim.ProveJoin.BusInputs.StopAt rt S σ3 T' pool' wp' cell sc' msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m2)) (announcedBytes (sizesOf m2)) m3 σe lines (Given σ' T' sc' (traceBlocks m2.dmem (frameAt m2 536)) m2) m' ∧
    (rspOf m3 = rspOf m2 ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m2 ∧ proveCommitLoc.logN m3 = proveCommitLoc.logN m2 ∧ proveCommitLoc.rate m3 = proveCommitLoc.rate m2) ∧
    KsAt m'.dmem (proveCommitLoc.msg m2) msg ∧ WordsKept m2 m' ∧ (∀ w ∈ inputSlots pi, WordAt m'.dmem (frameAt m2 w.1) 8 w.2.toNat) ∧ reg m' .rbp = BitVec.ofNat 64 (frameWord m3 1696)

/-- **The execution is at 3748**, with what each stage says: the end of the build (`BuiltFrom`), from its start (`WarmStartAt`, for the run of `prog` with the memory `img` and the steps `steps`), the build as a step (`BuildStep`), which frees blocks of the run only, and the run to the packet (`PacketEnd`). -/
def PacketReached (cd : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (e : Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (ks : Blocks)
    (iv pi : Digest256) (prog : LeanVM.Semantics.LeanIsaProgram) {κ : Nat} (img : LeanVM.Semantics.MemoryImage κ) (steps : Array Step) (ebl kbl : List HeapBlock) (mx : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (cd + commitEnd) ∧ ∃ σ1 m1 a σ' T' pool' wp' sc' W Q m2, WarmStartAt cold rt S σ1 tb off prog img steps a T pool wp sc m1 ∧
    BuiltFrom cold rt (warmHold σ tb T pool wp sc mx.dmem) S σ T pool wp cell tb off sc e program ks iv pi mx a σ1 m1 σ' T' pool' wp' sc' W Q m2 ∧
    BuildStep (InRange (frameRegion S m1).1 (frameRegion S m1).2) σ1 (startPool cold T pool wp sc) (sc.blocks T) tb (buildFreed a m1) m1 σ' T' pool' wp' sc' (witnessBlocks m2.dmem (proveBuildLoc.witness m1)) m2 ∧
    (∀ b ∈ buildFreed a m1, b ∈ ebl ++ kbl) ∧ (∃ d, At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx S σ T pool wp cell tb sc mx d σ1 m1 ∧ a.layout = proveLayoutOfLoc.layoutRs d) ∧
    PacketEnd rt S σ' T' pool' wp' cell sc' W.q.toList iv pi m2 st.data

/-- **From the entry of `prove_execution` to 3748**, on each execution. There the executor's run is the one of the specification's executor. -/
theorem entry_to_packet (K : RunCode cd) (hl : ListPlaced) (L : ProveLink) (E : ProverAsm.Contract.Prove.EntryImage.LayoutSecs szs secs sp sq sv) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {Rel : OnceRel RunTrace Block} (X : InputModel C Rel x)
    (A : AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc) {r : Nat → MachineState} {i : Nat} (ht : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hi : r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩) :
    ∃ j, i ≤ j ∧ ((∃ t, x.execution = .ok t ∧ ∃ R : ProverAsm.Model.End.ReplayFacts x.prog x.input t, RunKnownAt x.prog t.memory R.steps e program ks ∧ PacketReached cd b.rt (execStack b + 8) σ cold T pool wp tb cell off sc e program ks (fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList) (publicInputDigest x.input) x.prog t.memory R.steps ebl kbl mx (r j)) ∨
      FrontErr (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx (r j) ∨ ExecRefused execJobAllocs cd execCode.length cold r b.rt tb off (r i) (r j) ∨ ManyThreads r j) := by
  have pick : ∀ {f : String × Program}, f ∈ ProverAsm.Statement.X64.proverFunctions → ∃ k, Placed f.2 k := fun hf ↦ hl _ hf
  obtain ⟨ka, hka⟩ := K.alloc
  obtain ⟨kR, hkR⟩ : ∃ kR, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR := let ⟨_, _, kR, _, _, _, _, _, _, _, _, hcb, _⟩ := K.build; ⟨kR, hcb.run⟩
  have hP := K.commit
  have hC := CommitCode.of_placed hP
  obtain ⟨kc, hkc⟩ := ProverAsm.Commit.X64.Absorb.AbsorbCode.onceClosure (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (ProverAsm.Commit.X64.Absorb.CodePlaced.mono hP (List.subset_append_left _ _)))
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨kS, hkS⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kv, hkv⟩ := hC.sampleVec
  obtain ⟨kh, hkh⟩ := hC.finishGrowBytes
  obtain ⟨km, hkm⟩ := hC.evalPar
  obtain ⟨ke, hke⟩ := hC.eval
  obtain ⟨kp, hkp⟩ := hC.packedEq
  obtain ⟨kq, hkq⟩ := hC.fillEqTable
  have hjobs : execJobAllocs (ProverAsm.Contract.Prove.Cut.regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ++ transformCalls kg kc) := ⟨kR, kg, kc, hkR, hkg, hkc, rfl⟩
  have hj1 : ∀ {st}, ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls kR) st → ClaimNull (ProverAsm.Contract.Prove.Cut.regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ++ transformCalls kg kc) st := fun h ↦ (run_claims h).mono fun _ ↦ List.mem_append_left _
  have hj2 : ∀ y ∈ transformCalls kg kc, y ∈ ProverAsm.Contract.Prove.Cut.regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ++ transformCalls kg kc := fun _ ↦ List.mem_append_right _
  have he0 : Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel = Host.addrOf cd := by
    have h : ProverX64V3Clmul.Prove.CpuProveExecution.code[0]? = some (.label ProverAsm.Contract.Prove.proveExecutionLabel) := by decide +kernel
    exact K.main.label (j := 0) h
  have hs0 : (r i).pc = Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel := by rw [hi]
  have h1 := B.build
  have h2 := B.layout
  have hw := B.worker
  have hP0 : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  obtain ⟨-, e2, -, e4⟩ := stack_eqs b.rt.budget
  obtain ⟨H, he⟩ := A.entry
  have hpre := he.1
  obtain ⟨hL, hM, hCa, hstk⟩ := he.caller A.prove.pre A.call (by omega) (by omega) A.prove.places A.sizes
  have htop := he.topology A.call.known
  have he' := he
  rw [hS] at he' hL hstk
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts B.contracts B.df (by omega) B.worker
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  have W := A.pool
  rw [hS] at W
  obtain ⟨hT, hpre', hpl, hPl⟩ := entry_named he' A.prove.shared.image A.prove.shared.writes A.prove.shared.hole L.path htop W A.given
  obtain ⟨_, hp2⟩ := K.dropTrace
  have hdrop := ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop hp2 hlib.2.2.2.2.2.2.2.2.1 (Nat.le_refl _)
  have hEp := (setupsEnd_own ht hbase B.df).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)
  by_cases hur : e.unconstrainedReads = []
  swap
  · have h := prove_head K.main hp2 (S := execStack b) (Sf := b.rt.budget) (by omega) hlib.2.2.2.2.2.2.2.2.1 C (headRepr_run Block) hpre'.1
    rw [← he0] at h
    obtain ⟨j, l, h | h⟩ := h.along_trace ht hbase hi
    · exact absurd h.1 hur
    · exact ⟨j, l, .inr (.inl (.inl h))⟩
  obtain ⟨tx, hex, Rp, -, hrun, hspan⟩ := X.run program e ks A.prove.made A.ran hur
  have hx := X.valid
  -- the entry to 2656
  have first := (eventually_reaches (front_run_alloc (C := C) W hT hpre'.1.1.1.2.2.1 K.main hp2 (Sf := b.rt.budget) (by omega) hlib.2.2.2.2.2.2.2.2.1 (headRepr_run Block) hlo hpre' hL hM fun _ hA ↦ powLens_of hrun hpre'.1 hL hA))
  rw [← he0] at first
  obtain ⟨j1, l1, h, r1⟩ := first.along_trace ht hbase hi
  rw [← hi] at r1
  rcases h with ⟨hpc, d, σ1, h118⟩ | h | ⟨d, hd, -, h⟩
  rotate_left
  · exact ⟨j1, l1, .inr (.inl h)⟩
  · exact ⟨j1, l1, .inr (.inr (.inl (.inl ⟨_, hjobs, .inl (layout_end exec_calls (by rw [hi]; exact ProverAsm.Runtime.Runs.reaches hd) h)⟩)))⟩
  obtain ⟨_, _, hR, -⟩ := entry_at118 W hPl hpl A.given hT A.tables L.build L.path hpre' hstk hL hM hCa (x := x) hrun hspan h118 (A.prove.made.stacked hx) rfl
    (he'.coldCaller A.prove.shared.image A.prove.shared.writes fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1).late
  obtain ⟨M, t, hMr, -⟩ := he'.table118 A.prove.shared.image A.prove.shared.writes h118 hR.image
  obtain ⟨j2, l2, h, r2⟩ := (eventually_reaches (to_built_named hEp K hka hkR W hPl hpl A.given hT A.tables L.build L.path hB L.claim hpre' hstk hL hM hCa hrun hspan h118 hMr.ready)).along_trace ht hbase (by rw [← hpc])
  rw [← hpc] at h r2
  rcases h with (h | ⟨hc, h⟩) | ⟨hpc2, a, σ', T', pool', wp', sc', W', Q, hst, hF, hsty, hfr⟩
  · exact ⟨j2, l1.trans l2, .inr (.inr (.inl (.inl ⟨_, hjobs, build_end exec_calls hj1 r1 hs0 h⟩)))⟩
  · obtain ⟨_, _, h, -⟩ := h
    exact ⟨j2, l1.trans l2, .inr (.inr (.inl (.inr ⟨hc, .inr h.on⟩)))⟩
  -- 2656 to 3748
  obtain ⟨_, _, hbu⟩ := hF.start
  have htb := hF.tbs
  have hof := hF.offEq
  have hz := hbu.sizes
  have h4 : proveCommitLoc.rate (r j2).data ≤ 4 := by
    obtain ⟨-, -, -, -, -, -, -, -, hρ, -, hr4, -⟩ := hpre'.1.1
    obtain ⟨-, -, -, -, hregs, -⟩ := id h118.layout
    have h13 : reg (r j1).data .r13 = reg mx .r9 := (hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans (h118.head.args .r9 (by simp))
    have h := (hF.atEnd.slots (frameAt (r j1).data 136, 8, (reg (r j1).data .r13).toNat) (by simp [proveBuildLoc])).2
    have e : frameAt (r j1).data 136 = frameAt (r j2).data 136 := by
      unfold frameAt
      rw [hF.atEnd.rsp]
    rw [e, h13, hρ] at h
    exact le_of_eq_of_le h hr4
  have hmle := mleEnds_of (T := T') (len := W'.q.toList.length) (n := proveCommitLoc.logN (r j2).data) K B.contracts (show jobStack b.rt.budget ≤ Sw by omega) ⟨hkm, hke, hkp, hkq⟩ (show ParFits _ _ from by
    have h16 : 16 ≤ proveCommitLoc.logN (r j2).data := hz.logGe
    refine ⟨?_, Nat.le_trans (by decide) h16, ?_⟩
    · rw [hz.words]
      have h6 : 16 ≤ frameWord (r j2).data 1992 := hz.logGe
      refine Nat.le_trans (Nat.mul_le_mul_right _ hz.lanesLe) (Nat.le_of_eq ?_)
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, show 6 + (frameWord (r j2).data 1992 - 6) = frameWord (r j2).data 1992 by omega]
      rfl
    · rw [Nat.min_eq_right (Nat.le_trans (by decide : 10 ≤ 16) h16), hz.words]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by have h16 : 16 ≤ frameWord (r j2).data 1992 := hz.logGe; show 10 ≤ frameWord (r j2).data 1992 - 6; omega)) _))
  have hmany : ∀ {j}, j2 ≤ j → ¬ FewThreads T' → AtStop (r j) → ManyThreads r j := fun hj hn h ↦ ⟨h, j2, hj, T', hF.atEnd.state.ready.1.1, hn⟩
  -- the run with the ends `Eo` after the commitment
  have run : ∀ (M : SubSite) (Eo : MachineState → Prop), (∀ root s, StageStop (oodCallStage kh kv M) root s → Reaches (r i) root → Eo s) → MleEnds M b.rt (transformStack b.rt.budget) (tb + addrOf workerIdDtpoffLabel) tb off T' W'.q.toList.length (proveCommitLoc.logN (r j2).data) →
      ∃ j3, j2 ≤ j3 ∧ ((StageStop (toPacketStage execCode cd (ProverAsm.Contract.Prove.Cut.regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ++ transformCalls kg kc)) (r i) (r j3) ∨ Eo (r j3)) ∨ (r j3).pc = Host.addrOf (cd + 3748) ∧
        PacketEnd b.rt (execStack b + 8) σ' T' pool' wp' (tb + addrOf workerIdDtpoffLabel) sc' W'.q.toList (fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList) (publicInputDigest x.input) (r j2).data (r j3).data) := fun M Eo hEo hmle ↦ by
    have hx := run_to_packet (m := (r j2).data) (Eo := fun root st ↦ Reaches (r i) root → Eo st) hEo hP K.main hkn hkS hkf hkg hkc hkv hkh (sc := sc') (by rw [htb, hof]; exact B.contracts) rfl B.df.bcmp (by omega) (by omega) hdrop (by omega) (by rw [htb, hof]; exact hmle) hbu.at2656 hF.image h4
    rw [← hpc2] at hx
    obtain ⟨j3, l3, h⟩ := hx.along_trace ht hbase rfl
    exact ⟨j3, l3, h.imp_left fun h ↦ run_end exec_calls hj2 hs0 (r1.trans r2) h⟩
  by_cases hfew : FewThreads T'
  · obtain ⟨j3, l3, (h | h) | ⟨hpc3, h⟩⟩ := run _ (fun st ↦ StageStop (toPacketStage execCode cd (ProverAsm.Contract.Prove.Cut.regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR ++ transformCalls kg kc)) (r i) st) (fun _ _ h h0 ↦ ood_end exec_calls h0 h) (hmle.1 hfew)
    · exact ⟨j3, l1.trans (l2.trans l3), .inr (.inr (.inl (.inl ⟨_, hjobs, .inl h⟩)))⟩
    · exact ⟨j3, l1.trans (l2.trans l3), .inr (.inr (.inl (.inl ⟨_, hjobs, .inl h⟩)))⟩
    · exact ⟨j3, l1.trans (l2.trans l3), .inl ⟨tx, hex, Rp, hrun, hpc3, σ1, _, a, σ', T', pool', wp', sc', W', Q, _, hst, hF, hsty, hfr.1, hfr.2, h⟩⟩
  · obtain ⟨j3, l3, (h | h) | ⟨hpc3, h⟩⟩ := run _ AtStop (fun _ _ h _ ↦ ood_atStop h) hmle.2
    · exact ⟨j3, l1.trans (l2.trans l3), .inr (.inr (.inl (.inl ⟨_, hjobs, .inl h⟩)))⟩
    · exact ⟨j3, l1.trans (l2.trans l3), .inr (.inr (.inr (hmany l3 hfew h)))⟩
    · exact ⟨j3, l1.trans (l2.trans l3), .inl ⟨tx, hex, Rp, hrun, hpc3, σ1, _, a, σ', T', pool', wp', sc', W', Q, _, hst, hF, hsty, hfr.1, hfr.2, h⟩⟩

end

#guard_axioms entry_to_packet

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
