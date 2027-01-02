import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.TwoCalls
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverX64V3Clmul.Shim.ProveJoin.EachTarget
import ProverEnd.EndPremises
import ProverEnd.ProveEntry
import ProverAsm.Heavy

/-!
# A legal call of C5.08 and an execution of it, on one host (x86-64)

**`packetCall_runs`**, **`packetCall_runs_warm`**: the premises of `PacketReturn` hold together, with no premise, on `ColdLib.host2`, at the first call of a process and at a later one, which finds a pool of two threads: `PacketCall.Legal` holds of a call, and there is an execution of this call with all that `RunToExit` asks. The input is one on which the executor halts and that has a witness.
The memory of the first call is the one of Execute's example (`written_call`); that of the later call is `LaterCall.dL` with another return address. The return address is at no directive of the program.

**It is a consistency example on a model library**, with the limits of `ProverAsm/Witness/ColdCall.lean`: a program of one instruction, no real process, and the setup of a fresh `TOPOLOGY` stops there. So nothing here says that a call comes to the packet, nor which end the execution has.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (CommitCode)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (trace_exists)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverAsm.Statement.Closed (inv_step inv_start)
open Deployment.C5.Target (PacketCall)
open ProverX64V3Clmul.Runtime.Witness.Joint (later_ret retB retWritten retWritten_get warmB)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **A legal call with its return address at no code has an execution with the premises of `RunToExit`.** `h`: the code, the linked file and the library of the host, as an example of a first call has them. -/
private theorem runs_of {b b0 : ProverX64V3Clmul.Shim.Ctx} {R R0 M M0 : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Sw S Sc ke kp k ks kw : Nat} {T : Nat → MachineState} {eno : BitVec 64} {V : ProverAsm.Runtime.Hrk.Seen}
    (h : EntryPremises b0 wInput R0 M0 tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw S Sc ke kp k ks kw none T eno V) (hrt : b0.rt = b.rt) (hS : b0.S = b.S) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hI : LegalCall b wInput R tbP (tbP + addrOf workerIdDtpoffLabel) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) M t) (hO : ExecOnlyAt b.σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hM : ∀ q, M q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q) (hret : retOf b.m0 = noCode)
    (hbase : b.m0.fsBase = Host.tp)
    (hrandom : ∀ r, ProverX64V3Clmul.DispKit.Trace r → (r 0).data.fsBase = Host.tp → ∃ e, @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [noCode]) b.rt (ProverX64V3Clmul.DispKit.CallOff (· ∈ [noCode]) r) (fun _ _ _ _ ↦ True) b.rt.budget e ProverAsm.Statement.Closed.anyAnswer) :
    ∃ c : PacketCall, c.Legal ∧ c.b = b ∧ ∃ e r, c.Runs e r := by
  obtain ⟨W, ex, he, hW⟩ := witness_w
  obtain ⟨Rp, hRp⟩ := replay_of_execute _ ex he
  have hc := PlacedCode.runCode h.list h.more h.execution
  obtain ⟨ka, hka⟩ := hc.alloc
  obtain ⟨kl, hkl⟩ := hc.layout.code
  obtain ⟨_, _, kR, _, _, _, _, _, _, _, _, hb, -⟩ := hc.build
  have hC := CommitCode.of_placed hc.commit
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨kt, hkt⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kv, hkv⟩ := hC.sampleVec
  obtain ⟨kh, hkh⟩ := hC.finishGrowBytes
  obtain ⟨kc, hkc⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (hc.commit.mono (List.subset_append_left _ _))).onceClosure
  obtain ⟨r, hT, hT0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨b.m0, Host.addrOf b.k⟩
  obtain ⟨e, hrnd⟩ := hrandom r hT (by rw [hT0]; exact hbase)
  refine ⟨{ b, x := wInput, ex, Rp, W, R := _, tb := _, off := _, M, t, Sw, S, Sc, cd := ke, ka, kR, ko := k, kr := ks, ke := kw, kn, ks := kt, kf, kg, kc, kv, kh, kl }, {
    listed := h.list
    more := h.more
    shim := hk
    body := h.execution
    alloc := hka
    blocks := hb.run
    once := h.once
    run := h.segments
    walk := h.walk
    commit := ⟨hkn, hkt, hkf, hkg, hkc, hkv, hkh⟩
    layout := hkl
    link := { h.link with claim := claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2 }
    secs := h.secs
    execLink := h.exec
    execOnly := hO
    tables := h.tables
    library := (hrt ▸ hS ▸ h.library)
    profile := (hrt ▸ h.getenv)
    walkStack := (hrt ▸ h.claimStack)
    workerStack := h.workerStack
    onceStack := h.callerStack
    call := hI
    keptOff := hM
    valid := h.valid
    rate := h.rate
    fits := h.fits
    halts := he
    replay := hRp
    witness := hW
    mask := pathMask_of_legal hI }, rfl, e, r, {
    trace := hT
    base := hbase
    back := fun h ↦ False.elim h
    start := hT0
    outside := fun _ _ _ _ _ _ ↦ hret ▸ noCode_ne _
    library := by
      show @ProveLibraryDf (Frozen.P08.exitHost [retOf b.m0]) _ _ _ _ _ _ _
      rw [hret, exit_same]
      exact (hrt ▸ hS ▸ h.library)
    profile := by
      show @GetenvDbgProfSpec (Frozen.P08.exitHost [retOf b.m0]) _ _
      rw [hret, exit_same]
      exact (hrt ▸ h.getenv)
    random := by
      show @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [retOf b.m0]) _ (ProverX64V3Clmul.DispKit.CallOff (· ∈ [retOf b.m0]) r) _ _ _ _
      rw [hret]
      exact hrnd }⟩

/-- **There is a legal first call of C5.08 with an execution of it**: no pool is there yet. -/
theorem packetCall_runs : ∃ c : PacketCall, c.Legal ∧ PoolUninit c.b.m0.dmem ∧ ∃ e r, c.Runs e r := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, -, k0, rfl⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨⟨_, _, _, _⟩, σ, m0, m, ⟨_, _, _, _, _⟩, -, w2, -, w4, w5, w6, hret, w7, w8, ax, aR, ab, ac, -, e1, e2, e3, e4, e5⟩ := written_call 0 0 0 0 0
  dsimp only at ax aR ab ac e1 e2 e3 e4 e5
  subst ax aR ab ac e1 e2 e3 e4 e5
  obtain ⟨hr, M', t', hk, hK⟩ := inv_step (inv_start w2 w4) w5
  let b' : ProverX64V3Clmul.Shim.Ctx := { bF k0 (400 + 1312) Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with m0 := m }
  have got : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + 130160) 8 argR 0#64 0 m q → GotApart q 1 := fun hq ↦ Classical.not_not.1 fun hn ↦ (w6.own _ hq).2 (.inr hn)
  have C : CallerInput b' wInput argR := {
    input := w6.input
    output := w6.output
    align := w6.align
    df := w6.flag
    stack := w6.stack
    stackOwn := fun q hq ↦ (w6.own q (.inr (.inr (.inr hq)))).1
    stackGot := fun l hl i hi hs ↦ got (.inr (.inr (.inr hs))) l hl i hi (by unfold InRange; simp)
    areas := fun q hq ↦ ⟨(w6.apart.1 q hq).1, (w6.apart.1 q hq).2.1, (w6.apart.1 q hq).2.2, (w6.own q (.inl hq)).1⟩
    out := fun q hq ↦ ⟨(w6.apart.2.1 q hq).1, (w6.apart.2.1 q hq).2, (w6.own q (.inr (.inl hq))).1⟩
    buf := fun q hq ↦ ⟨w6.apart.2.2 q hq, (w6.own q (.inr (.inr (.inl hq)))).1⟩
    outWrap := w6.wrap
    got := fun q hq ↦ got (hq.elim .inl fun hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) fun hq ↦ .inr (.inr (.inl hq)))
    live := fun _ h ↦ nomatch h }
  obtain ⟨t'', hI, hO, hM⟩ := hk.laterCalls h.legal h.objects hr.2.1 hr.2.2 b' wInput argR rfl ⟨⟨⟨rfl, rfl⟩, hr.2.1, fun _ _ ↦ rfl, fun q hq ↦ w5.quiet.own q (hK q (hq.imp_right .inl)), fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, hk.hole, hr⟩ h.prove C
    fun q hq ↦ ⟨fun hx ↦ (w6.own q hq).2 (hK q (.inl hx)), fun hx ↦ (w6.own q hq).2 (hK q (.inr (.inl hx)))⟩
  obtain ⟨c, h1, e, h2⟩ := runs_of h rfl rfl h.prove hI hO hM (b := b') hret w6.thread fun r hr hr0 ↦ (w7 r hr hr0).imp fun _ h ↦ h.2
  exact ⟨c, h1, e ▸ w8, h2⟩

/-- **There is a legal later call of C5.08 with an execution of it**: the process has a pool of two threads. -/
theorem packetCall_runs_warm : ∃ c : PacketCall, c.Legal ∧ ¬ PoolUninit c.b.m0.dmem ∧ TopologyAt 2 c.b.m0.dmem ∧ ∃ e r, c.Runs e r := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨b0, _, _, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, -, k0, rfl⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨⟨_, _, _, _⟩, _, _, _, _, -, -, -, -, -, -, -, w7, -, -, -, -, -, -, e1, e2, e3, -, -⟩ := written_call 0 0 0 0 0
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨K, hTop, hU, -, -, -, hIn, -, hI, hO, -, -⟩ := LaterCall.premisesL hostFacts2 threads2 hX h.prove
  obtain ⟨hret, -, -, t', hI2, hO2, hM2⟩ := later_ret (b := warmB k0) K { hIn with rt := hIn.rt }
    (fun p hp ↦ LaterCall.dL_some (by
      unfold LaterCall.inputR at hp
      omega)) h.prove { hI with hyp := { hI.hyp with rt := hI.hyp.rt } } hO
  have far : ∀ l ∈ LaterCall.windowLabels, ∀ i < 64, (retWritten (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt))).dmem.get? (addrOf l + BitVec.ofNat 64 i) = (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem.get? (addrOf l + BitVec.ofNat 64 i) := fun l hm i hi ↦ (retWritten_get _ _).trans (ite_eq_right fun hw ↦ by
    have e := hX l hm
    have h1 := LaterCall.few_windows
    have h2 := List.idxOf_lt_length_of_mem hm
    have h3 : rspOf (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) = 0x40000008#64 := rfl
    unfold ImageWindows.idxAddr at e
    rw [e, h3] at hw
    bv_omega)
  obtain ⟨c, h1, e, h2⟩ := runs_of (b := retB (warmB k0)) h rfl rfl h.prove hI2 hO2 hM2 hret rfl fun r hr hr0 ↦ (w7 r hr hr0).imp fun _ h ↦ h.2
  refine ⟨c, h1, e ▸ fun hu ↦ hU (hu.of_agree fun i hi ↦ ?_), e ▸ ProverX64V3Clmul.Runtime.TopologyAt.of_agree hTop fun i hi ↦ far topologyLabel (by decide +kernel) i (Nat.lt_of_lt_of_le hi (by decide)), h2⟩
  have hf := far poolLabel (by decide +kernel) (8 + i) (by omega)
  rw [← ProverAsm.Runtime.add_ofNat_add] at hf
  exact hf.symm

/-- **There is a legal call of C5.08.** -/
theorem packetCall_legal : ∃ c : PacketCall, c.Legal := let ⟨c, h, _⟩ := packetCall_runs; ⟨c, h⟩

end ProverEnd

#guard_axioms ProverEnd.packetCall_runs
#guard_axioms ProverEnd.packetCall_runs_warm
#guard_axioms ProverEnd.packetCall_legal
