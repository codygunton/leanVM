import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.ExecHeld
import ProverAsm.Heavy

/-!
# `EntryHeld` and `AtPacket` from the premises of a row
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Commit.X64.Ood ProverAsm.Commit.X64.Keep Deployment.C5.Target
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open ProverX64V3Clmul.Shim.ProveExec (hF headRepr_run)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

variable [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop}
  {Sw So cd : Nat} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ : RtState} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {mx : MachineData}
  {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **What a row's premises give at the entry of `prove_execution`.** -/
theorem entry_held (L : ProveLink) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (A : AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc) :
    EntryHeld cold b.rt (execStack b) σ T pool wp cell tb off sc x program bl ebl kbl e ks x.rho mx ∧ LateCaller σ mx ∧ BuildCaller bl (ebl ++ kbl) mx ∧ cell = tb + addrOf workerIdDtpoffLabel ∧ b.S - 1024 = execStack b + hF.P + 8 := by
  have hP0 : hF.P = 2936 := rfl
  have h1 := B.build
  have h2 := B.layout
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  obtain ⟨H, he⟩ := A.entry
  obtain ⟨hL, hM, hCa, hstk⟩ := he.caller A.prove.pre A.call (by omega) (by omega) A.prove.places A.sizes
  have htop := he.topology A.call.known
  rw [hS] at he hL hstk
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  have W := A.pool
  rw [hS] at W
  obtain ⟨hT, hpre', hpl, hPl⟩ := entry_named he A.prove.shared.image A.prove.shared.writes A.prove.shared.hole L.path htop W A.given
  refine ⟨⟨hpre', hstk, W, hPl, hpl, hT, A.tables, hL, ?_⟩, hM, hCa, hcell, hS⟩
  have h := A.prove.pre.1.1.1
  have hf : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
  rw [A.call.rsp]
  show _ ≤ (rspOf m - BitVec.ofNat 64 _).toNat
  rw [Fragment.sub_toNat (by omega)]
  omega

/-- The program's structure is off the live blocks at the entry. -/
theorem struct_live (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (A : AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc) : ∀ c ∈ σ.live, ∀ q, InRange c.1 c.2 q → ¬ InRange (reg mx .rsi) 216 q := by
  have h1 := B.build
  have h2 := B.layout
  obtain ⟨H, he⟩ := A.entry
  have P := he.pair A.prove.pre A.call (by omega) (by omega)
  intro c hc q hx hq
  rw [P.call.prog] at hq
  have hb := P.objByte (o := (reg m .rsi, 216)) (by simp) hq
  exact P.not_live hb.1 hb.2.1 (fun b hb hx ↦ (A.prove.places.live b hb q hx).2.1 hq) c hc hx

/-- **The run at the packet.** -/
theorem atPacket_of {κ : Nat} {prog : LeanVM.Semantics.LeanIsaProgram} {img : LeanVM.Semantics.MemoryImage κ} {steps : Array LeanVM.Prover.Step} {iv pi : Digest256} {st : MachineState} {ρ : Nat}
    (H : EntryHeld cold b.rt (execStack b) σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx) (hc : cell = tb + addrOf workerIdDtpoffLabel)
    (h : PacketReached cd b.rt (execStack b + 8) σ cold T pool wp tb cell off sc e program ks iv pi prog img steps ebl kbl mx st) :
    st.pc = Host.addrOf (cd + commitEnd) ∧ ∃ σ1 d m1 a σ' T' pool' wp' sc' W Q m2 σe lines σ3 m3, AtPacket cold b.rt (execStack b) σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a W Q iv pi m2 σe lines st.data ∧
      WarmStartAt cold b.rt (execStack b + 8) σ1 tb off prog img steps a T pool wp sc m1 ∧ (∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs) ∧
      ImageSource (execStack b + 8) σ' T' cell sc' m2 ∧
      StopAt b.rt (execStack b + 8) σ3 T' pool' wp' cell sc' W.q.toList (ProverAsm.Contract.Transcript.announced (ProverAsm.Statement.Transcript.seeded iv pi) (ProverAsm.Contract.Transcript.sizesOf m2)) (ProverAsm.Contract.Transcript.announcedBytes (ProverAsm.Contract.Transcript.sizesOf m2)) m3 σe lines (Given σ' T' sc' (traceBlocks m2.dmem (frameAt m2 536)) m2) st.data ∧
      (rspOf m3 = rspOf m2 ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m2 ∧ proveCommitLoc.logN m3 = proveCommitLoc.logN m2 ∧ proveCommitLoc.rate m3 = proveCommitLoc.rate m2) ∧
      KsAt st.data.dmem (proveCommitLoc.msg m2) W.q.toList ∧ ProverAsm.Commit.X64.Ood.Entry.WordsKept m2 st.data ∧ (∀ w ∈ inputSlots pi, WordAt st.data.dmem (frameAt m2 w.1) 8 w.2.toNat) ∧ CommitSizes W.q.toList m2 := by
  obtain ⟨hpc, σ1, m1, a, σ', T', pool', wp', sc', W, Q, m2, hst, hF, hsty, hfr, ⟨d, h118, hla⟩, σe, lines, σ3, m3, hca, hstop, h3, hk, hw, hin, -⟩ := h
  obtain ⟨_, _, hbu⟩ := id hF.start
  exact ⟨hpc, σ1, d, m1, a, σ', T', pool', wp', sc', W, Q, m2, σe, lines, σ3, m3,
    ⟨H, h118, hF.atEnd, hF.trace, hsty, hfr, hla, hF.tbs, hF.offEq, hF.samePool, hF.count, hF.hole, hc, hca⟩, hst, hF.args, hF.image, hstop, h3, hk, hw, hin, hbu.sizes⟩

#guard_axioms entry_held
#guard_axioms atPacket_of

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
