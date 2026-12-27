module

public import ProverX64V3Clmul.Ntt.GatheredRun.Job
public import ProverAsm.Runtime.LocalPost
import ProverAsm.Heavy

/-!
# What a dispatch of `GatheredPass::run`'s job leaves

`dispatch_of`: from the store that opens the dispatch, under the pool's contract, a stop, or the end of the site's wait,
where memory is as `DrainEnd` says for the pass's effect: the claims of a tiling, one after the other (`GJob.eff`).

The one open input on the closure's code is `LaterSpec`: at each site of the job, its later segments (`Later`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **The closure's code from the borrow on**, at every site whose claims may reach the stop entries. -/
def LaterSpec [Host] (k : Nat) : Prop :=
  ∀ (D : Disp) (y : GJob), Site D y → (∀ st, AtStop st → D.stop st) → ∃ Rest, Later k D y Rest

end

public section

/-- **The pass's claims run locally** where the window is data memory. -/
theorem GJob.runsLocal {y : GJob} (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {d : DataMem} (hm : Mapped d y.w y.winLen)
    (T n : Nat) : RunsLocal y.eff y.W T n d :=
  fun cs _ hp => GJob.runClaims_eff hgp hn cs hp d hm

variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k kr : Nat} {y : GJob}

/-- **A dispatch of the gathered pass's job**, from its opening to the end of the site's wait. -/
theorem dispatch_of (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64)
    (hm : Mapped m.dmem y.w y.winLen) (hstop : ∀ st, AtStop st → stop st) (hL : LaterSpec k)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d => LocalReal
    (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem) True y.W (y.Q m.dmem) γ d) slot out
    priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen
    hA.quiet hA.stops fun stk mem P => ⟨hA.slots stk mem, ?_⟩).mono fun st h => h.imp_right ?_
  · have hs := hS stk mem P
    obtain ⟨Rest, hL'⟩ := hL _ y hs hstop
    exact LocalJob.dispatch (hA.entry stk mem) P (localJob_of hk hkr hs hL')
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_of_runs (m' := { m with dmem := st.data.dmem })
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem)
      (GJob.runsLocal hgp hn hm T job.tasks) hγ (fun _ _ => rfl) hA.pre.2.2.2.2.2.2.2.2⟩, hγ.2⟩

end

#guard_axioms dispatch_of

end ProverX64V3Clmul.Ntt.GatheredRun
