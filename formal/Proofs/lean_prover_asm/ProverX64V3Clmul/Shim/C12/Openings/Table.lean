import ProverAsm.Layout.TableFill.Run
import ProverAsm.Heavy

/-!
# C12.11, clause 11: the openings of the table fills' dispatches are reached

`to_table`: in each of the table fill functions (`FnC`, the sites of `Layout/FnSite`), from the return of `__tls_get_addr`
(`AtHead`, the head of `fn_run`), with a ready pool of two threads or more and more than `runRows` rows, the run is at the store
that opens the dispatch, with all premises of `FnSite.disp_run`. No other end.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.Runtime
open ProverAsm.Layout.FnSite (SiteC FnC Caller Way JobAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Layout.TableFill

/-- **All premises of `FnSite.disp_run` on the states**: the site's start `s`, the opening `o`, the job. -/
def AtFnSite [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S Sd : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (m0 : MachineData) (F : BitVec 64) (o : MachineState) : Prop :=
  ∃ rs entry l σ s job J R W eff Wr stop, Caller C rt S Sd σ0 T pool wp cell sc rs entry m0 F ∧
    Way rt σ0 T pool wp cell (addrOf C.vt) sc rs m0 l σ s.dmem ∧
    ProverAsm.Layout.FnSite.AtOpen C k rt σ0 T pool wp cell sc rs m0 F l σ s o ∧ StopsOk stop ∧ job.entry = entry ∧
    JobAt C rt S Sd σ0 T pool wp cell sc m0 F l σ job J R W eff Wr stop s

/-- **A table fill's opening is reached** from the return of `__tls_get_addr`. -/
theorem to_table [Host] {C : FnC} {c : Call} (he : Entry c) {Sd : Nat} (hN : Fits C c Sd) {k : Nat} (hC : C.Ok)
    (hp : Placed C.code k) {y : FillEnv} {σc : RtState} {Stp : MachineState → Prop}
    (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp) (hD : FillClaimAt c.rt Sd c.kind Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hw : c.cold = none) {st : MachineState}
    (A : AtHead C k c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) y σc st) (hT : 2 ≤ c.T) (hT64 : c.T < 2 ^ 64)
    (hR : runRows < c.a.height) :
    Eventually (step1 Host.exe) (AtFnSite C.toSiteC k c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc c.m0
      (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64)) st := by
  refine (fn_head he hN hC hp rfl A).bind fun s1 ⟨T1, hpc⟩ ↦ ?_
  have ht : threadsOf c.cold c.T = c.T := by rw [hw]; rfl
  rcases hpc with ⟨hpc, -⟩ | ⟨-, hlt⟩
  · obtain ⟨H, W, J⟩ := pool_site he hN rfl hC.size hC.site hw hst (hD.dispatch hdr) T1 hT
    exact (ProverAsm.Layout.FnSite.at_open hC.site hp H hT W hpc T1.rsp T1.df T1.envR).mono fun o O ↦
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, H, W, O, hso,
        by show Kraken.label! (fillTrampoline c.kind) = _; rw [hN.tramp], J⟩
  · rw [ht, Nat.mod_eq_of_lt hT64] at hlt
    omega

#guard_axioms to_table

end Deployment.C12.Openings
