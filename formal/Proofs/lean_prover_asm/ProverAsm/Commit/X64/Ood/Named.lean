module

public import ProverAsm.Commit.X64.Ood.Placed
public import ProverAsm.Runtime.X64.CommitStage
public import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Heavy

/-!
# `ood_sample` with the place of its stops

`oodStage G`: the stage of `ood_sample` in `cpu::prove_execution` (3677 to 3748). Its own code makes no allocation. Its callees are `sample_vec`,
`mle_eval_par` with the stage `G` of its own calls that fail, and the transcript's `do_reserve_and_handle`. For `sample_vec` and the reserve
the stage names the callee that the run stops in, at a failed allocation (`AllocStop`), not the call that failed (`SubSite.place`).
`rootStage G` has `add_root` before them: the stage from 3673, of `entry_ood`.

`ood_runNamed`: the run from 3677 to 3748, or a stop of this stage (`StopIf`). `duplex` has no stop.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (duplexStack DuplexSpec reserveSym sampleVecSym addRootSym)
open ProverAsm.Runtime.X64.ReserveFs (ReserveGrowSpec)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget evalParCalls mleEvalPar_named_libc)

/-- **`ood_sample`'s stage**, `G` the stage of `mle_eval_par`. Inside `sample_vec` and the reserve a stop is a failed allocation. -/
@[expose] public def oodStage [Host] (G : Stage) : Stage where
  libs := []
  subs := [SubSite.place sampleVecSym AllocStop, SubSite.stage mleEvalParLabel G, SubSite.place reserveSym AllocStop]

/-- **The stage from the commitment's end (3673) to `ood_sample`'s (3748)**: `add_root`, whose stop is a failed allocation inside it, and then
`ood_sample`'s callees. -/
@[expose] public def rootStage [Host] (G : Stage) : Stage where
  libs := []
  subs := SubSite.place addRootSym AllocStop :: (oodStage G).subs

public section

/-- **A call's stops as those of the caller's stage**: the run from `s0` may reach the call, and then a stop `X` of the callee is an end of the
callee's site, or a stop entry where `c` fails. -/
theorem sub_from [Host] {G : Stage} {c : Prop} {s0 : MachineState} {d : SubSite} {m : MachineData} {P X : MachineState → Prop} (mem : d ∈ G.subs)
    (hE : ∀ st, Reaches ⟨m, Kraken.label! d.entry⟩ st → X st → d.Ends ⟨m, Kraken.label! d.entry⟩ st ∨ (¬ c ∧ AtStop st))
    (h : Eventually (step1 Host.exe) (fun st ↦ P st ∨ X st) ⟨m, Kraken.label! d.entry⟩) :
    Eventually (step1 Host.exe) (fun st ↦ P st ∨ (StopIf G c s0 st ∨ ¬ Reaches s0 st)) ⟨m, Kraken.label! d.entry⟩ := by
  by_cases hr : Reaches s0 ⟨m, Kraken.label! d.entry⟩
  · exact (eventually_reaches h).mono fun st ⟨h, hs⟩ ↦ h.imp_right fun h ↦ .inl ((hE st hs h).imp_left fun h ↦ .sub mem hr rfl h)
  · exact .done _ (.inr (.inr hr))

/-- **`ood_sample`'s run with the place of its stops**: at `prove_execution`'s site (`proveOodLoc`), from directive 3677 to 3748 of the code
placed at `k`, under the contracts of its callees, each called with `Sr + 8 ≤ S` bytes of stack (`duplex` with its own). For a short proof, few
threads and sizes that `mle_eval_par`'s assertions take, a stop is one of `oodStage G`. -/
theorem ood_runNamed [Host] {G : Stage} {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr : Nat} {cell : BitVec 64}
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S) {T : Nat} {sc : Scratches}
    (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr) (hmle : MleEvalParSpecNamed G rt Sr cell (sc.tbs 0) sc.off)
    (hDup : DuplexSpec) (hRS : ReserveGrowSpec rt Sr) {σ : RtState} {pool wp : BitVec 64} {sponge : Sponge} {proof : List UInt8}
    {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m : MachineData}
    (h : OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
      OodEnd rt S σ T pool wp cell sc sponge proof buf cap0 stack m st.data) ∨
      StopIf (oodStage G) (proof.length < 2 ^ 61 ∧ FewThreads T ∧ ParFits stack.length (proveOodLoc.logN m)) ⟨m, Host.addrOf (k + 3677)⟩ st)
      ⟨m, Host.addrOf (k + 3677)⟩ :=
  (eventually_reaches (ood_runIn (Stp := fun st ↦ StopIf (oodStage G) (proof.length < 2 ^ 61 ∧ FewThreads T ∧
      ParFits stack.length (proveOodLoc.logN m)) ⟨m, Host.addrOf (k + 3677)⟩ st ∨ ¬ Reaches ⟨m, Host.addrOf (k + 3677)⟩ st) (B := fun _ ↦ True)
    hp .rfl .rfl .rfl hS8 hSr hDS hDup
    (fun σ sp pf os h' m' _ hm ↦ sub_from (G := oodStage G) (d := SubSite.place sampleVecSym AllocStop) List.mem_cons_self
      (fun _ hr hs ↦ .inl ⟨hr, hs⟩) (hsv σ sp pf os h' m' hm))
    (fun σ pool wp sc' table point h1 h2 h3 h4 m' hm ↦ by
      rw [← h3, ← h4]
      exact sub_from (G := oodStage G) (d := SubSite.stage mleEvalParLabel G) (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ _ hs ↦ hs.imp_right fun h ↦ ⟨fun hc ↦ h.1 ⟨hc.2.1, hc.2.2.takes⟩, h.2⟩) (hmle σ T pool wp sc' table point h1 h2 m' hm))
    (fun σ h' hc hlt m' h1 h2 h3 ↦ sub_from (G := oodStage G) (d := SubSite.place reserveSym AllocStop)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ hr hs ↦ (Classical.em _).imp (fun hq ↦ ⟨hr, hs.2 hq⟩) fun hq ↦ ⟨hq, hs.1⟩)
      (ProverAsm.Runtime.X64.ReserveFs.reserveIn_grow (hRS _) σ h' (fun hq ↦ ⟨by rw [hc]; exact hlt, by have := hq.1; omega⟩) m' h1 h2 h3)) h)).mono
    fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ h.resolve_right fun h ↦ h hr

/-- **`ood_sample` from the placed code, with the place of its stops**: `ood_runNamed` with the callees' contracts proved from their code
(as `ood_run_libc`). `mle_eval_par`'s stops are after a failed allocation of `evalParCalls`. -/
theorem ood_named_libc [Host] {k kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {rt : Runtime} {S0 S Sr : Nat} {tb cell : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) :
    ∀ σ T pool wp (sc : Scratches) sponge proof buf cap0 stack, sc.tbs 0 = tb → sc.off = off →
      ∀ m, OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
          OodPost rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m st.data) ∨
          StopIf (oodStage (failStage (evalParCalls km ke kp kf)))
            (proof.length < 2 ^ 61 ∧ FewThreads T ∧ ParFits stack.length (proveOodLoc.logN m))
            ⟨m, Host.addrOf (k + 3677)⟩ st) ⟨m, Host.addrOf (k + 3677)⟩ := by
  intro σ T pool wp sc sponge proof buf cap0 stack htb hoff m h
  subst htb hoff
  have hb : S0 + frameSize ≤ Sr := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := closed_budget S0
    simp only [frameSize]
    omega
  exact (ood_runNamed hp (by omega) hSr (by omega)
    (ProverAsm.Transcript.X64Tier.SampleVec.sampleVec_spec hpv hmal (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx) hb hSd)
    (mleEvalPar_named_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hpma hfree htls hplt hdr hS0)
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx)
    (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hpg hph hmal hrea (by simp only [frameSize] at hb; omega)) h).mono
    fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.post⟩

end

#guard_axioms ood_runNamed
#guard_axioms ood_named_libc

end ProverAsm.Commit.X64.Ood
