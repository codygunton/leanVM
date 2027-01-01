import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Shim.ProveJoin.PiecesTarget
import ProverEnd.EndPremises
import ProverEnd.ProveEntry
import ProverAsm.Heavy

/-!
# A legal call of C5.08 on one host (x86-64)

`packetCall_legal`: the premises of C5.08 on a call (`PacketCall.Legal`) hold together, with no premise, on `ColdLib.host2` at the first call of a process, for an input on which the executor halts and that has a witness.

**It is a consistency example on a model library**, with the limits of `ProverAsm/Witness/ColdCall.lean`: a program of one instruction, no real process, and the setup of a fresh `TOPOLOGY` stops there. So nothing here says that a call comes to the packet.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (CommitCode)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open Deployment.C5.Target (PacketCall)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **There is a legal call of C5.08.** -/
theorem packetCall_legal : ∃ c : PacketCall, c.Legal := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, -⟩ := cold_entry (Sl := 0) (by decide)
  obtain ⟨W, e, he, hW⟩ := witness_w
  obtain ⟨Rp, hRp⟩ := replay_of_execute _ e he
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
  exact ⟨{ b, x := _, ex := e, Rp, W, R, tb := _, off := _, M, t := none, Sw, S, Sc, cd := ke, ka, kR, ko := k, kr := ks, ke := kw, kn, ks := kt, kf, kg, kc, kv, kh }, {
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
    execOnly := h.objects
    tables := h.tables
    library := h.library
    profile := h.getenv
    walkStack := h.claimStack
    workerStack := h.workerStack
    onceStack := h.callerStack
    call := h.legal
    keptOff := h.kept
    valid := h.valid
    rate := h.rate
    fits := h.fits
    halts := he
    replay := hRp
    witness := hW
    mask := h.mask }⟩

end ProverEnd

#guard_axioms ProverEnd.packetCall_legal
