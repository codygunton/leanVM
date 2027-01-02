module

public import ProverAsm.Whir.Rec.Sparse.JobKit
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Heavy

/-!
# The sparse arm's jobs: from the test of `IN_TASK` to the next code (x86-64)

`arm_job`: a job whose claims allocate, at a site of the arm, by the pool's threads or by the closure called for all tasks. It ends where `IN_TASK` is clear again, or at a refused allocation of a claim.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (FrLow itAt Lead Dispatched AllocBody SiteRo alloc_pool alloc_lone)
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The code around a dispatch `C`** of the arm, `t` tasks, `t0` in R14: `IN_TASK` is set from `i` on, the closure is called from `lone` on, `IN_TASK` is cleared from the dispatch's end or from the call's return, then the code is at `done`. -/
structure JobCode [Kraken.Labels] (C : SiteC) (i lone ret done t0 t : Nat) (l : Label) : Prop where
  enter : ∃ jt cuts lv, run recCode jt cuts (atS i).i (atS i).S = some lv ∧ ∀ lf ∈ lv, sOk lf.S = true ∧ ((∃ c S0, lf = ⟨c, S0, .at lone⟩) ∨ ∃ c S0, lf = ⟨c, S0, .at C.start⟩ ∧
    ∀ {env : Env} {T : Nat}, T < 2 ^ 62 → BinOp.apply .add .W64 (env.vars 24) (env.vars 23) = BitVec.ofNat 64 T → (∀ c ∈ lf.conds, c.1.eval env = c.2) → 2 ≤ T)
  go : ∃ jt cuts lv, run recCode jt cuts (atC lone ret).i (atC lone ret).S = some lv ∧ ∀ lf ∈ lv, (∃ j, lf.stop = .at j ∧ ∀ {env : Env}, env.vars 20 = BitVec.ofNat 64 t0 → ¬ ∀ c ∈ lf.conds, c.1.eval env = c.2) ∨
    ∃ c S0 x, lf = ⟨c, S0, .call l ret⟩ ∧ cOk S0 = true ∧ S0.reg .rdx = some x ∧ ∀ {env : Env}, env.vars 20 = BitVec.ofNat 64 t0 → x.eval env = BitVec.ofNat 64 t
  leave : ∀ i0, i0 = C.fin ∨ i0 = ret → ∃ jt cuts S0, run recCode jt cuts (atE i0).i (atE i0).S = some [⟨[], S0, .at done⟩] ∧ eOk S0 = true

end

public section

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W' : Array LeanVM.Parameters.E}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own2 ts : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {C : SiteC} {job : Job} {J Wr : BitVec 64 → Prop}
  {Rd Wt : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Inv : DataMem → Prop} {N : Claim → Nat} {stop : MachineState → Prop} {i lone ret done t0 : Nat} {l : Label}

theorem conds_all {env : Env} {lf : Leaf} {st' : MachineState} (h : lf.Holds env k st') : ∀ c ∈ lf.conds, c.1.eval env = c.2 := fun _ hc ↦ mem_of_allOf h.2.1 hc

/-- **A job of the arm.** `body`: the job is one of the body's in each state that the code reaches from the cut with writes to its stack and `IN_TASK` only. -/
theorem arm_job (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (hp : Placed recCode k) (hcode : C.code = recCode) (K : JobCode C i lone ret done t0 job.tasks l)
    (hC : C.Ok) (hkn : C.kn = []) (htk : ∀ m, reg m .r14 = BitVec.ofNat 64 t0 → C.tkVal m (rspOf m0 - BitVec.ofNat 64 recFrame) = BitVec.ofNat 64 job.tasks) (hN : C.N + 8 ≤ recFrame) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ recFrame) (hfw8 : clear (C.frW.map fun x ↦ (x.1, x.1 + x.2)) 8 = true) (henv : C.env = 3136) (hent : job.entry = Kraken.label! l)
    (Ro : SiteRo S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 ts)
    (hS : Sd + 768 + recFrame ≤ S) (hT0 : 0 < T) (hT : T < 2 ^ 62) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off) (hlib : LoneLib rt (sc.tbs 0)) (hhole : HoleOff rt) (hst : StopsOk stop)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (body : ∀ {m : MachineData} {F' T' : Nat}, F' ≤ S → Lead m0 F' tb st.data m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → AllocBody C rt T' sc.tbs cell m0 recFrame Sd own ts job J Rd Wt eff Inv N Wr stop m)
    (h2 : ∀ b ∈ own2, b ∈ own) (hoff : ∀ b ∈ own2, ∀ q, InRange b.1 b.2 q → ¬ Wr q)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t0) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st) (stopped : ∀ st', stop st' → Reaches s0 st' → R st')
    (cont : ∀ st' σ2 l2 cs d, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own2 recFrame σ2 l2 own (C.frW.map fun x ↦ (x.1, x.1 + x.2)) st'.data → Tiles T 0 job.tasks cs →
      (∀ q, InRegions own q → J q → d.get? q = st.data.dmem.get? q) → (∀ q, InRegions own q → J q → st'.data.dmem.get? q = (runClaims eff cs d).get? q) → ((.r12, .kept) ∈ C.regs → reg st'.data .r12 = reg st.data .r12) → st'.pc = Host.addrOf (k + done) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  have hsm : job.tasks < 2 ^ 62 := (body (F' := recFrame) (T' := 1) (by omega) ⟨rfl, hk.df, fun _ h ↦ h, fun _ _ ↦ rfl⟩ fun _ _ _ ↦ rfl).small
  obtain ⟨jt1, cuts1, lv1, w1, v1⟩ := K.enter
  refine job_enter H hAr hS8 w1 (fun lf hl ↦ ⟨(v1 lf hl).1, (v1 lf hl).2.imp_right fun ⟨c, S0, e, h⟩ ↦ ⟨c, S0, e, fun hT' hh ↦ h hT hT' (conds_all hh)⟩⟩) hto hp hk r14 w8 hpc hr fun s hL hf r14s r12s hpc' hr' ↦ ?_
  have taskMap : ∀ {m : MachineData} {F' : Nat} (e : MachineData), Lead m0 F' tb st.data m → (∀ q, (m.dmem.get? q).isSome → ¬ RtMem σ T sc.lines m0.dmem q → ¬ InRegions (a.owned ++ a.psBufs.blocks) q → (e.dmem.get? q).isSome) →
      (e.dmem.get? (itAt tb)).isSome := fun e hLm hm ↦ hm _ (hLm.kept _ (by have := hk.inTask.1 0 (by decide); rwa [BitVec.add_zero] at this)) H.task_rt fun ⟨b, hb, hx⟩ ↦ H.task_blocks ⟨b, List.mem_cons_of_mem _ hb, hx⟩
  -- From the job's end on.
  have fin : ∀ {e : MachineState} {m : MachineData} {F' i0 : Nat}, F' ≤ S → Lead m0 F' tb st.data m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → (i0 = C.fin ∨ i0 = ret) →
      Dispatched rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 own recFrame 8 C job J eff Wr m e.data → ((.r12, .kept) ∈ C.regs → reg e.data .r12 = reg st.data .r12) → e.pc = Host.addrOf (k + i0) → Reaches s0 e → Eventually (step1 Host.exe) R e := by
    intro e m F' i0 hF hLm hfm hi D h12 hpe hre
    have hfe := hfm.trans D.frame
    rw [List.nil_append] at hfe
    have hmp : Mapped e.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by
      obtain ⟨σ2, l2, hkk⟩ := D.kept
      have hz := hkk (ProverAsm.Whir.Open.Clr tb e.data) rfl D.df (fun q hq ↦ ?_) (fun q hq ↦ ProverAsm.Whir.Open.clr_ne hq) (by rw [ProverAsm.Whir.Open.clr_get, ite_eq_left rfl])
      · intro i hi
        have hr1 := H.rsp
        have h3 := H.sub hS8
        have hin : scratchRet m0 S ((rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 i) := H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3]; omega)
        have := hz.stk_map H hin
        by_cases hq : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 i = itAt tb
        · rw [hq]; exact taskMap e.data hLm D.map
        · rwa [ProverAsm.Whir.Open.clr_ne hq] at this
      · rw [ProverAsm.Whir.Open.clr_get]
        by_cases hx : q = itAt tb
        · rw [ite_eq_left hx]; rfl
        · rwa [ite_eq_right hx]
    obtain ⟨jt3, cuts3, S3, w3, v3⟩ := K.leave i0 hi
    refine job_leave H hAr hS8 w3 v3 hp D.rsp hmp (hfe.frWord w8 hfw8 (by decide)) (taskMap e.data hLm D.map) hpe hre fun e' r1 r2 r3 r4 r5 r6 hpc2 hr2 ↦ ?_
    obtain ⟨⟨σ2, l2, hM⟩, cs, d, t1, t2, t3⟩ := job_end H hAr hS8 hk hF hLm hfm D h2 hoff r1 r2 r3 r4 r5
    exact cont e' σ2 l2 cs d hM t1 t2 t3 (fun h ↦ r6.trans (h12 h)) hpc2 hr2
  rcases hpc' with ⟨hpc', hT2⟩ | hpc'
  · refine (eventually_reaches (alloc_pool H hk hst hAr hC (hcode ▸ hp) Ro hro hL (by decide) (by decide) (by omega) hT2 hN hfw (fun x hx ↦ by rw [hkn] at hx; exact absurd hx List.not_mem_nil) hbud hd hhole (body (by omega) hL hf)
      (by rw [htk _ r14s]; exact (nat64 (by omega)).symm) hpc')).bind fun e ⟨hx, hr2⟩ ↦ ?_
    rcases hx with hx | ⟨e1, e2, D⟩
    · exact .done _ (stopped e hx (hr'.trans hr2))
    · exact fin (by omega) hL hf (.inl rfl) D (fun h ↦ (e2 _ h).trans r12s) e1 (hr'.trans hr2)
  · obtain ⟨jt2, cuts2, lv2, w2, v2⟩ := K.go
    refine job_go H hAr hS8 (t := job.tasks) w2 (fun lf hl ↦ (v2 lf hl).imp_left fun ⟨j, e, h⟩ ↦ ⟨j, e, fun hv hh ↦ h hv (conds_all hh)⟩) hp hk hL (by omega) r14s hpc' hr' fun c l1 l2 l3 l4 l5 l6 l7 l8 l12 l9 l10 hr2 ↦ ?_
    have hfc := hf.trans l2
    rw [List.append_nil] at hfc
    have B := body (T' := 1) hS8 l1 hfc
    refine (eventually_reaches (alloc_lone H hk hAr Ro hro l1 (by decide) (by decide) hS hfw hT0 hlib hhole ⟨B.data, B.vtable, B.pos, B.small, B.bytes, B.reads, B.writes, B.wr, B.run, B.conf, B.apart, B.inv⟩ l5 l4 (l6.trans ?_) l7 l8 (l9.trans hent.symm))).bind fun e ⟨hx, hr3⟩ ↦ ?_
    · rw [B.data, henv]; rfl
    rcases hx with hx | ⟨e1, e2, D⟩
    · exact .done _ (stopped e hx (hr2.trans hr3))
    · exact fin hS8 l1 hfc (.inr rfl) D (fun _ ↦ ((e2 _ rfl).trans l12).trans r12s) (e1.trans l10) (hr2.trans hr3)

end

#guard_axioms arm_job

end

end ProverAsm.Whir.Rec.Sparse
