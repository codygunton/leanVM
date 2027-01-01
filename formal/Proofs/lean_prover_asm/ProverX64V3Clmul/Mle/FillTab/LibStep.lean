module

public import ProverX64V3Clmul.Mle.FillTab.PoolJoin
public import ProverX64V3Clmul.Pool.FillEq.LibStep

/-!
# An experiment: `fill_eq_table`'s dispatch site beside an abstract `drain`

A real site, from `POOL`'s test (directive 159) to the end of its wait (220). `drain` is one abstract step, with the contract `DrainOutAt`. The premises of that contract are shown here on the program with data
at the end of the wait, where the site's window and its wait and the claims' code are the program's.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FillEq (fill_dispatchL)
open ProverX64V3Clmul.Field.MultilinearFillEqTable (code)

public section

/-- The function and its claims' code do not meet. -/
theorem claim_apart : apart ProverX64V3Clmul.Pool.Closure0Closure02.code code = true := by decide +kernel

variable [Host] {k kt : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {L : Lib}

/-- The end of the wait (220) is a label, and its instruction (221) is at the same address. -/
theorem out_at (hp : Placed code k) : (∃ i, ProverX64V3Clmul.Field.MultilinearFillEqTable.code[221]? = some (.instr i)) ∧ 0 < Host.layout.size (k + 221) ∧ Host.addrOf (k + 221) = Host.addrOf (k + 220) := by
  have hi := out_instr
  split at hi
  rotate_left
  · cases hi
  rename_i l i hl hi'
  have get : ∀ {j d}, ProverX64V3Clmul.Field.MultilinearFillEqTable.code[j]? = some d → Host.prog[k + j]? = some d := fun h ↦ hp.1.getElem?_of h rfl
  refine ⟨⟨i, hi'⟩, ?_, ?_⟩
  · unfold Kraken.Layout.size
    rw [get hi']
    exact Host.layout.instrSize_pos _
  · have h0 : Host.layout.size (k + 220) = 0 := by
      unfold Kraken.Layout.size
      rw [get hl]
    have := Host.addrOf_succ (get hl)
    rw [h0] at this
    exact this.trans (Int64.add_zero _)

/-- The program with data at the end of the wait has the site's window and its wait. -/
theorem halt_window (hp : Placed code k) : (∃ f, @Quiet.Frag (Host.haltAt ‹Host› (Host.addrOf (k + 220))) f k ∧
      Open.check openCert openFin f openHead 60 189 (Open.openSt .r14 [] openCert) = true) ∧
    @Quiet.Frag (Host.haltAt ‹Host› (Host.addrOf (k + 220))) waitCode (k + 202) := by
  obtain ⟨⟨_, hi⟩, hz, ha⟩ := out_at hp
  obtain ⟨⟨n, h1⟩, h2⟩ := NativeRustcX64.halt_site hp hi hz ha
  exact ⟨⟨_, h1, open_check_halt n⟩, h2 202 19 (Nat.le_refl _)⟩

/-- It has the claims' code. -/
theorem halt_claim (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) :
    @Placed (Host.haltAt ‹Host› (Host.addrOf (k + 220))) ProverX64V3Clmul.Pool.Closure0Closure02.code kt := by
  obtain ⟨⟨_, hi'⟩, hz, ha⟩ := out_at hp
  have hl := (List.getElem?_eq_some_iff.1 hi').1
  exact hpT.mask fun i hi hz' hb ↦ off_of_apart hpT hp claim_apart hl i hi (addr_unique hz' hz (Eq.trans hb ha.symm))

/-- **The site beside the library.** `hd` is assumed until the thread model's `DrainEnds`; `hw` is the library's contract of the futex wake. -/
theorem pool_siteL (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kt) {Sd : Nat} {Out : Int64 → Int64}
    (hw : ∀ S', rt.budget ≤ S' → DrainStep.WakeL L S') (hd : DrainStep.DrainOutAt L (fun out ↦ Host.haltAt ‹Host› out) Out rt Sd X.cell X.off)
    (hout : Out (Host.addrOf (k + 202)) = Host.addrOf (k + 220))
    (hSd : Sd + drainFrame ≤ Sc) (h24 : 24 ≤ Sd) (hbud : rt.budget ≤ Sd) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem} {st : MachineState} (hT : 2 ≤ X.T)
    (h : AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st) :
    Eventually L.step (fun st' ↦ st'.pc = Host.addrOf (k + 220) ∧ ∃ m : MachineData, rspOf m = fb m0 ∧
      PubMem S m0 X dz (layout m0 lo hi R r).data (layout m0 lo hi R r).tasks m.dmem ∧ (∃ j, Waited X.p j st'.data.dmem) ∧
      (∃ σ' lines', DrainEnd Sd X.T (fillJob (layout m0 lo hi R r) (addrOf vtLabel)) 0 (fillEff fieldMul (layout m0 lo hi R r)) (LateFree σc X.wp X.T X.tbs) rt σc X.tbs X.off linesc m
        { m with dmem := st'.data.dmem } σ' lines') ∧ Woken X.T X.wp σc.thr m.dmem st'.data.dmem) st := by
  refine (toLib L (pool_lock hp hpre hT h)).bindR fun st0 h0 ↦ ?_
  have U : ∀ out, Under ‹Host› (Host.haltAt ‹Host› out) := fun _ ↦ mask_under
  obtain ⟨⟨f, hf, hc⟩, hfw⟩ := halt_window hp
  obtain ⟨m, JO, hrsp, hrdi, -, -, hret, hM, -, hDA, hinv, hcell, happ, hjob⟩ := pool_site (U _) hf hc hfw hSd hbud hpre hT h h0
  refine (fill_dispatchL U (DrainStep.drain_of_outAt U hw hd) h24 (halt_claim hp hpT) (fun u hu ↦ halt_dead (hu.resolve_left id)) (by rw [hret]; exact hout.symm) hDA hinv hcell happ hjob).monoR fun st' h' ↦ ?_
  obtain ⟨h1, -, h2, h3, h4⟩ := h'.resolve_left id
  exact ⟨h1, m, hrsp, hM, hrdi ▸ h2, h3, h4⟩

end

#guard_axioms pool_siteL

end ProverX64V3Clmul.Mle.FillTab
