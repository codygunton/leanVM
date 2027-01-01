import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverX64V3Clmul.Shim.ProveJoin.EachTarget
import ProverEnd.EndPremises
import ProverEnd.ProveEntry
import ProverAsm.Heavy

/-!
# A legal call of C5.08 and an execution of it, on one host (x86-64)

**`packetCall_runs`**: the premises of `PacketReturn` hold together, with no premise, on `ColdLib.host2` at the first call of a process: `PacketCall.Legal` holds of a call, and there is an execution of this call with all that `RunToExit` asks. The input is one on which the executor halts and that has a witness.
The memory is the one of Execute's example (`written_call`): the return address is at no directive of the program.

**It is a consistency example on a model library**, with the limits of `ProverAsm/Witness/ColdCall.lean`: a program of one instruction, no real process, and the setup of a fresh `TOPOLOGY` stops there. So nothing here says that a call comes to the packet, nor which end the execution has.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (CommitCode)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (exists_trace)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverAsm.Statement.Closed (inv_step inv_start)
open Deployment.C5.Target (PacketCall)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **There is a legal first call of C5.08 with an execution of it.** -/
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
    empty := fun _ o _ ↦ .inr (show (0#64).toNat + 0 ≤ o.1.toNat from Nat.zero_le _)
    got := fun q hq ↦ got (hq.elim .inl fun hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) fun hq ↦ .inr (.inr (.inl hq)))
    live := fun _ h ↦ nomatch h }
  obtain ⟨t'', hI, hO, hM⟩ := hk.laterCalls h.legal h.objects hr.2.1 hr.2.2 b' wInput argR rfl ⟨⟨⟨rfl, rfl⟩, hr.2.1, fun _ _ ↦ rfl, fun q hq ↦ w5.quiet.own q (hK q (hq.imp_right .inl)), fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, hk.hole, hr⟩ h.prove C
    fun q hq ↦ ⟨fun hx ↦ (w6.own q hq).2 (hK q (.inl hx)), fun hx ↦ (w6.own q hq).2 (hK q (.inr (.inl hx)))⟩
  obtain ⟨W, ex, he, hW⟩ := witness_w
  obtain ⟨Rp, hRp⟩ := replay_of_execute _ ex he
  have hc := PlacedCode.runCode h.list h.more h.execution
  obtain ⟨ka, hka⟩ := hc.alloc
  obtain ⟨_, _, kR, _, _, _, _, _, _, _, _, hb, -⟩ := hc.build
  have hC := CommitCode.of_placed hc.commit
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨kt, hkt⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kv, hkv⟩ := hC.sampleVec
  obtain ⟨kh, hkh⟩ := hC.finishGrowBytes
  obtain ⟨kc, hkc⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (hc.commit.mono (List.subset_append_left _ _))).onceClosure
  obtain ⟨r, hT, hT0⟩ := exists_trace ⟨m, Host.addrOf k0⟩
  obtain ⟨e, -, hrnd⟩ := w7 r hT
  refine ⟨{ b := b', x := wInput, ex, Rp, W, R := _, tb := _, off := _, M := M', t := t'', Sw, S, Sc, cd := ke, ka, kR, ko := k, kr := ks, ke := kw, kn, ks := kt, kf, kg, kc, kv, kh }, {
    listed := h.list
    more := h.more
    shim := h.prove
    body := h.execution
    alloc := hka
    blocks := hb.run
    once := h.once
    run := h.segments
    walk := h.walk
    commit := ⟨hkn, hkt, hkf, hkg, hkc, hkv, hkh⟩
    link := { h.link with claim := claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2 }
    secs := h.secs
    execLink := h.exec
    execOnly := hO
    tables := h.tables
    library := h.library
    profile := h.getenv
    walkStack := h.claimStack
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
    mask := pathMask_of_legal hI }, w8, e, r, {
    trace := hT
    start := hT0
    outside := w6.outside
    library := by
      show @ProveLibraryDf (Frozen.P08.exitHost [retOf m]) _ _ _ _ _ _ _
      rw [hret, exit_same]
      exact h.library
    profile := by
      show @GetenvDbgProfSpec (Frozen.P08.exitHost [retOf m]) _ _
      rw [hret, exit_same]
      exact h.getenv
    random := by
      show @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [retOf m]) _ (ProverX64V3Clmul.DispKit.CallOff (· ∈ [retOf m]) r) _ _ _ _
      rw [hret]
      exact hrnd }⟩

/-- **There is a legal call of C5.08.** -/
theorem packetCall_legal : ∃ c : PacketCall, c.Legal := let ⟨c, h, _⟩ := packetCall_runs; ⟨c, h⟩

end ProverEnd

#guard_axioms ProverEnd.packetCall_runs
#guard_axioms ProverEnd.packetCall_legal
