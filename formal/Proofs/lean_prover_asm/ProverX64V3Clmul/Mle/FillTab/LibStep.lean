module

public import ProverX64V3Clmul.Mle.FillTab.PoolJoin
public import ProverX64V3Clmul.Pool.FillEq.LibStep

/-!
# An experiment: `fill_eq_table`'s dispatch site beside an abstract `drain`

A real site, from `POOL`'s test (directive 159) to the end of its wait (220). `drain` is one abstract step, with the contract `DrainOutAt`. The site keeps its proof on the program (`pool_site`). New are two
facts: the wait is over where the site is at 220 (`Quiet.Inv.waited`, from the site's check), and the claims' code does not meet the site's.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FillEq (fill_dispatchL)

public section

/-- The function and its claims' code do not meet. -/
theorem claim_apart : apart ProverX64V3Clmul.Pool.Closure0Closure02.code ProverX64V3Clmul.Field.MultilinearFillEqTable.code = true := by decide +kernel

/-- The function's first directive is a label. -/
theorem code_label : ∃ l, ProverX64V3Clmul.Field.MultilinearFillEqTable.code[0]? = some (.label l) := ⟨_, rfl⟩

/-- The claims' code begins with a label. -/
theorem claim_label : ∃ l, ProverX64V3Clmul.Pool.Closure0Closure02.code[0]? = some (.label l) := ⟨_, rfl⟩

/-- The end of the wait is a label. -/
theorem out_label : ∃ l, waitCode[18]? = some (.label l) := ⟨_, rfl⟩

variable [Host] {k kt : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {L : Lib}

/-- **The site beside the library.** `hd` is assumed until the thread model's `DrainEnds`; `hw` is the library's contract of the futex wake. -/
theorem pool_siteL (hp : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) {Sd : Nat} {Out : Int64 → Int64}
    {ls : List Label} (hs : LabelsAlone ls) (hno : ∀ l, .label l ∈ ProverX64V3Clmul.Field.MultilinearFillEqTable.code → l ∉ ls) (hnoT : ∀ l, .label l ∈ ProverX64V3Clmul.Pool.Closure0Closure02.code → l ∉ ls)
    (hw : ∀ S', rt.budget ≤ S' → DrainStep.WakeL L S') (hd : DrainStep.DrainOutAt L ls Out rt Sd X.cell X.off)
    (hout : Out (Host.addrOf (k + 202)) = Host.addrOf (k + 220))
    (hSd : Sd + drainFrame ≤ Sc) (h24 : 24 ≤ Sd) (hbud : rt.budget ≤ Sd) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem} {st : MachineState} (hT : 2 ≤ X.T)
    (h : AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st) :
    Eventually L.step (fun st' ↦ st'.pc = Host.addrOf (k + 220) ∧ ∃ m : MachineData, rspOf m = fb m0 ∧
      PubMem S m0 X dz (layout m0 lo hi R r).data (layout m0 lo hi R r).tasks m.dmem ∧ (∃ j, Waited X.p j st'.data.dmem) ∧
      (∃ σ' lines', DrainEnd Sd X.T (fillJob (layout m0 lo hi R r) (addrOf vtLabel)) 0 (fillEff fieldMul (layout m0 lo hi R r)) (LateFree σc X.wp X.T X.tbs) rt σc X.tbs X.off linesc m
        { m with dmem := st'.data.dmem } σ' lines') ∧ Woken X.T X.wp σc.thr m.dmem st'.data.dmem) st := by
  refine (toLib L (pool_lock hp hpre hT h)).bindR fun st0 h0 ↦ ?_
  obtain ⟨m, JO, hrsp, hrdi, -, -, hret, hM, -, hDA, hinv, hcell, happ, hjob⟩ := pool_site hp hSd hbud hpre hT h h0
  obtain ⟨_, hl⟩ := out_label
  obtain ⟨_, h0⟩ := code_label
  obtain ⟨_, h0T⟩ := claim_label
  have hj : ((ProverX64V3Clmul.Field.MultilinearFillEqTable.code.drop 220).any fun d ↦ match d with | .instr _ => true | _ => false) = true := by decide +kernel
  have he : DrainStep.SiteEnds ls (Host.addrOf (k + 220)) (Quiet.Inv (waitCtx X.p m) (k + 202) waitTable) (fun _ ↦ False) m := ⟨fun _ h ↦ h.elim, fun st hI hE ↦ by
    rw [hrdi]
    exact DrainStep.wait_over (C := waitCtx X.p m) hs hp h0 hno hj hl wait_check wait_last hI hE⟩
  refine (fill_dispatchL (DrainStep.drain_of_outAt hw hd) h24 (hpT.halt hp claim_apart hj fun i hi hz ↦ off_labels hs hpT h0T hnoT hi hz) he (by rw [hret]; exact hout.symm) hDA hinv hcell happ hjob).monoR fun st' h' ↦ ?_
  obtain ⟨h1, -, h2, h3, h4⟩ := h'.resolve_left id
  exact ⟨h1, m, hrsp, hM, hrdi ▸ h2, h3, h4⟩

end

#guard_axioms pool_siteL

end ProverX64V3Clmul.Mle.FillTab
