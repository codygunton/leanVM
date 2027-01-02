module

public import ProverX64V3Clmul.Pool.SegRun.Once
public import ProverX64V3Clmul.Pool.SegRun.First
import ProverAsm.Heavy

/-!
# The prover's claims are a job that the pool can run (x86-64)

`JobInstance` is the premise on the job in P.05's clause on the segments' dispatch. Here it is a theorem for the prover's own claims:

- `claimOnce_instance`: claims that allocate and share an `Once` cell are an instance of `drain`'s contract;
- `cell_instance`: so is the segments' job, with `CellOut` as its end;
- so is the job of each launch: `launch_instance_at` (`Execute/SegRun/Top/Prep/LaunchInstance.lean`).
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Pool.FinishCall

public section

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop₀ : MachineState → Prop} {stop : Prop → MachineState → Prop}

/-- **`ClaimRunOnce.dispatch` without the pool's contract**: the instance of `drain`'s contract that it takes, and what the contract's end says there. -/
theorem claimOnce_instance (hA0 : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop₀) (hst : ∀ short, StopsOk (stop short)) {ids : Prop}
    {J : BitVec 64 → Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Prop → Claim → Nat}
    (hrun : ∀ short : Prop, @ClaimRunOnce (Host.because short) O rt S T tbs ids job cell J R W Q (N short) (stop short) m.dmem) (hU : OnceUse T job.tasks J O R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ stk mem) J R W)
    (hfix : ∀ stk mem q, O.A q → ¬ (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ stk mem).Fixed q) (hhu : HoleUnmapped m.dmem)
    (hew : NoWrap (gotAddr "__errno_location") 8) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    ∃ x : DrainInstance, x.o = o ∧ x.J = J₀ ∧ DrainPremises rt S cell off x ∧ ∀ st, DrainEnd x st → DrainStop stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) False O W Q γ st.data.dmem := by
  have e := there_wp hA0.there
  subst e
  obtain ⟨μ, hopen⟩ := hA0.opened
  refine ⟨⟨T, job, 0, σ, tbs, lines, fun γ d ↦ CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop₀ (fun _ ↦ 0) m.dmem) False O W Q γ d, slot, out, priv, J₀, I, stop, μ, _, o, m⟩, rfl, rfl,
    ⟨hA0.pre, hA0.cellEq, hA0.rtAt, hA0.tls, hA0.cells, hA0.loc, hA0.there, hA0.room, hA0.entry0, hA0.exited0, hopen, hA0.quiet, hst, fun short stk mem P ↦ ⟨hA0.slots stk mem, ?_⟩⟩, fun st h ↦ h.imp_right ?_⟩
  · have hA := hA0.restop (hst short)
    exact ClaimRunOnce.safe (H := Host.because short) (hrun short) (hA.entry stk mem) (hA.pool stk mem) P hU ((hJ stk mem).restop (stop short)) (hfix stk mem) hhu hew hnw
  · rintro ⟨⟨hpc, hi, j, -, hw⟩, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

end

section
variable [Host] {F : SiteG} {rt : Runtime} {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop} {O : OnceCell} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {e : DataMem}

/-- **The segments' job is one that the pool can run** (`cell_runs` without the pool's contract): premises on the claims' walks and bytes alone. -/
theorem cell_instance (h : F.PassCtx rt) (hj : F.JobPreWide (cellJob n J Rd Wr W O)) (hn0 : 0 < n) (hT : 2 ≤ F.T)
    (hhu : HoleUnmapped F.d) (hew : NoWrap (gotAddr "__errno_location") 8) {ids : Prop} (hnw : ids → ∀ w < F.T, NoWrap (F.tbs w + addrOf workerIdDtpoffLabel) 8)
    {stop : MachineState → Prop} {own : Prop → MachineState → Prop} (hC : CauseStops own stop) (hrun : ∀ m : MachineData, F.Pub (cellJob n J Rd Wr W O) 16 e m.dmem → rspOf m = F.R - 8#64 → reg m .rdi = F.p →
      (∀ short : Prop, ∃ N, @ClaimRunOnce (Host.because short) O rt F.Sd F.T F.tbs ids (F.jobOf (cellJob n J Rd Wr W O)) F.cell J (fun _ ↦ Rd) W Q N (fun st ↦ own short st ∨ stop st) m.dmem) ∧
        OnceUse F.T n J O (fun _ ↦ Rd) W Q m.dmem) :
    JobInstance F rt (cellJob n J Rd Wr W O) 16 e (CellOut F n O Q) stop := fun {o m slot priv out J₀ I} P hrsp hrdi hA hJ ↦ by
  obtain ⟨hwalk, hU⟩ := hrun m P hrsp hrdi
  have hc0 : ClaimOf F.T n ⟨0, 1, 0⟩ := ⟨Nat.zero_lt_one, hn0, by show 0 < F.T; omega⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := claimOnce_instance hA (hC.ok hA.stops) (fun short ↦ (hwalk short).choose_spec) hU (fun stk mem ↦ ⟨(hJ stk mem).mapped, (hJ stk mem).off, (hJ stk mem).reads, fun c q hc hq ↦
    (hJ stk mem).writes c q hc (.inl hq)⟩) (fun stk mem q hq ↦ ((hJ stk mem).writes _ q hc0 (.inr hq)).2) (near_hole h P.near hhu) hew hnw
  exact ⟨x, h1, h2, h3, fun st h ↦ cell_end hj hC P hrdi hA (h4 st h)⟩

end

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.cell_instance
