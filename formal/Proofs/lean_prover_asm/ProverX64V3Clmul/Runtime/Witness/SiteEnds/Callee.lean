module

public import ProverX64V3Clmul.Ntt.RowsDisp.BrEnds
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Rows
public import ProverAsm.Runtime.LibcWitness.DrainKinds
import ProverAsm.Heavy

/-!
# A claim that takes a callee's contract as a premise, beside an abstract `drain`

`built_rows`' closure calls `run_layers`, and its proof has `run_layers`' contract as a premise (`BrAt.layers`). The claims of a dispatch run on the host whose run ends at the end of the site's wait, so the
contract is needed there. The program's host does not give it: the contract says where the call returns, and not that its run keeps off the end of the site's wait. But the contract is a theorem for
each host with the callee's code (`NumPlaced.live`), and the code is on that host too (`num_halt`). So `br1_done` asks for no contract, only for the places of the code.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.Callee

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.DrainStep ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Ntt.Transform (po_off)
open ProverX64V3Clmul.Ntt.RowsDisp ProverX64V3Clmul.Ntt.BuiltRows ProverX64V3Clmul.Ntt.GatheredRun

public section

theorem checks : ∀ F ∈ [Arm.code .stage, Arm.code .built, Std.AllocGlobal2.code, Std.RawVecInnerFinishGrow.code, Runtime.Register.code, Ntt.StageFill.code, Ntt.AdditiveNttF64RunLayers.code,
    Ntt.RunLayersClosure2.code, Ntt.RunLayersClosure3.code, Ntt.RunLayersClosure4.code, Ntt.AdditiveNttF64Twiddle.code],
    (apart F Ntt.AdditiveNttF64Rows.code && noLabels stopEntries F) = true := by decide +kernel

/-- The end of the site's wait. -/
abbrev outOf [Host] (k : Nat) : Int64 := Host.addrOf (k + (br1Site.ret + 20))

/-- The closure's claims are safe, on each host with the premises of its proof. -/
theorem br_safe [Host] {D : Disp} {x : BrArgs} {kb ka kf kr N0 : Nat} (E : EntryAt D) (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (h : BrAt D x kb ka kf kr N0) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d →
      ∀ σ' d', Late D.rt D.T D.wp D.tbs γ.rt d σ' d' → LocalReal D True x.W x.Q { γ with rt := σ' } d') Inv fp := LocalJob.dispatch E P (ProverX64V3Clmul.Ntt.BuiltRows.localJob h)

section
variable [K : Host] {k : Nat}

/-- **The code of a claim is on the host where the claims run.** -/
theorem placed (hs : LabelsAlone stopEntries) (hp : Placed Ntt.AdditiveNttF64Rows.code k) {F : List Directive} {q : Nat} (hF : Placed F q)
    (h : F ∈ [Arm.code .stage, Arm.code .built, Std.AllocGlobal2.code, Std.RawVecInnerFinishGrow.code, Runtime.Register.code, Ntt.StageFill.code, Ntt.AdditiveNttF64RunLayers.code,
      Ntt.RunLayersClosure2.code, Ntt.RunLayersClosure3.code, Ntt.RunLayersClosure4.code, Ntt.AdditiveNttF64Twiddle.code]) : @Placed (K.haltAt stopEntries (outOf k)) F q :=
  claim_halt hs hF hp (checks F h) Rows.checks

/-- **`run_layers` and its callees are on that host.** -/
theorem num_halt (hs : LabelsAlone stopEntries) (hp : Placed Ntt.AdditiveNttF64Rows.code k) {kf kl k0 k1 k2 kt : Nat} (P : NumPlaced kf kl k0 k1 k2 kt) :
    @NumPlaced (K.haltAt stopEntries (outOf k)) kf kl k0 k1 k2 kt :=
  @NumPlaced.mk (K.haltAt stopEntries (outOf k)) _ _ _ _ _ _ (placed hs hp P.fill (by simp)) (placed hs hp P.layers (by simp)) (placed hs hp P.oct (by simp)) (placed hs hp P.quad (by simp))
    (placed hs hp P.lone (by simp)) (placed hs hp P.twiddle (by simp))

/-- **The premises of the closure's proof on that host**, `run_layers`' contract from its code. -/
theorem brAt_halt (hs : LabelsAlone stopEntries) (hp : Placed Ntt.AdditiveNttF64Rows.code k) {kf' kl k0 k1 k2 kt : Nat} (P : NumPlaced kf' kl k0 k1 k2 kt) {D : Disp} {x : BrArgs} {kb ka kf kr N0 : Nat}
    (hN : 1824 ≤ N0) (h : BrAt D x kb ka kf kr N0) : @BrAt (K.haltAt stopEntries (outOf k)) D x kb ka kf kr N0 := by
  have hl : @instLabelsOfHost (K.haltAt stopEntries (outOf k)) = @instLabelsOfHost K := halt_inst
  have hv : x.v.code ∈ [Arm.code .stage, Arm.code .built] := by cases x.v <;> simp
  refine @BrAt.mk (K.haltAt stopEntries (outOf k)) D x kb ka kf kr N0 ?_ ?_ (placed hs hp h.code (List.mem_append_left _ hv)) (placed hs hp h.reserve (by simp)) (placed hs hp h.grow (by simp))
    (placed hs hp h.register (by simp)) (@NumPlaced.live (K.haltAt stopEntries (outOf k)) _ _ _ _ _ _ (num_halt hs hp P) _ hN) (h.entry.trans (halt_self.addr _).symm) h.data h.tasks h.roomRt h.roomLay h.shape
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try rw [hl])
  · exact h.entryOk
  · exact h.stop
  · exact h.nw
  · exact h.aligned
  · exact h.words
  · exact h.bytes
  · exact h.rsGot
  · exact h.outNw
  · exact h.outOff
  · exact h.outApart
  · exact h.cells
  · exact h.tls
  · exact h.dtp
  · exact h.cxa

variable {S kb ka kf kr N0 : Nat} {c : Call} {x : BrArgs} {σ : RtState} {ls : Nat → BitVec 64 × Nat} {m0 m : MachineData} {o : MachineState} {L : Lib}

/-- **The dispatch of `built_rows` beside an abstract `drain`**, from its opening to the end of its wait. No premise is a contract of a function of the program. -/
theorem br1_done (hs : LabelsAlone stopEntries) (hk : Placed Ntt.AdditiveNttF64Rows.code k) {kf' kl k0 k1 k2 kt : Nat} (P : NumPlaced kf' kl k0 k1 k2 kt) (hN : 1824 ≤ N0)
    {Out : Int64 → Int64} (hd : DrainSpecAt L stopEntries Out c.rt S c.cell c.sc.off) (hout : outOf k = Out (retOf m))
    (E : DrainEntry br1Site c k S ls σ m0 o m) (h : PoolSite br1Site c ls σ m0) (hp : Pre br1Site c) (hS : S + drainFrame + 608 ≤ c.S) (J : BrJob br1Site c x kb ka kf kr N0) (hO : OutOk c x.Out)
    (hr : OutRo c br1Site x.Out) (hb : ∀ q, c.Reads br1Site x.Out q → m0.dmem.get? q = c.m0.dmem.get? q) (hrt : c.rt.budget + 288 ≤ S) (hN0 : c.rt.budget + N0 + 208 ≤ S) :
    Eventually L.step (fun st ↦ AtStop st ∨ st.pc = outOf k ∧ (∃ j, Waited c.pool j st.data.dmem) ∧
      ∃ γ, LocalReal (c.disp br1Site S σ ls m (br1Site.waitCtx c.pool m).Slot (fun _ ↦ 0) m.dmem) True x.W x.Q γ st.data.dmem) o := by
  have A := E.dispatchAt hk br1Site_ok hp hS h
  rw [show Host.addrOf (k + br1Site.ret + br1Site.out) = outOf k from congrArg Host.addrOf (Nat.add_assoc _ _ _)] at A
  have e := there_wp A.there
  have hl : @instLabelsOfHost (K.haltAt stopEntries (outOf k)) = @instLabelsOfHost K := halt_inst
  refine (dispatch_any (Post := fun γ d ↦ LocalReal (c.disp br1Site S σ ls m (br1Site.waitCtx c.pool m).Slot (fun _ ↦ 0) m.dmem) True x.W x.Q γ d) hd (Rows.ends hs hk E.rdi) hout A ?_).monoR
    fun st h ↦ h.imp_right ?_
  · intro stk mem EA B Pl
    rw [hl] at EA B
    have hat := brAt_halt hs hk P hN (E.brAt h br1Site_ok hp hS J hO hr hb hrt hN0 (fun q ⟨y, hy, hq⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have h16 := (br1Site_ok.slots z hz).1
      refine hp.fr_stk ?_
      have hq : InRange (rspOf m + 8#64 + BitVec.ofNat 64 z.1) 8 q := hq
      rw [E.rsp, show c.fbase + 8#64 + BitVec.ofNat 64 z.1 = c.fbase + BitVec.ofNat 64 (8 + z.1) from po_off _ 8 _] at hq
      exact BarFix.sub hq (by omega) (by decide)) rfl EA B Pl)
    rw [← e]
    have h := @br_safe (K.haltAt stopEntries (outOf k)) _ _ _ _ _ _ _ (by rw [hl]; exact EA) Pl hat
    rw [hl] at h ⊢
    exact h
  · rintro ⟨hpc, -, ⟨j, -, hw⟩, hγ⟩
    rw [E.rdi] at hw
    exact ⟨hpc, ⟨j, hw⟩, hγ⟩

end

#guard_axioms brAt_halt
#guard_axioms br1_done

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.Callee
