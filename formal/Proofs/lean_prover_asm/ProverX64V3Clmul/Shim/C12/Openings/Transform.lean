import ProverAsm.Witness.CommitRows
import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverAsm.Heavy

/-!
# C12.11, clause 2: the opening of a dispatch of `transform` is reached from its entry

`to_deep`: from the entry of `transform` (`Call.Entry`, `Call.Parts`) with a deep pass to run, two threads or more and two blocks of
its window or more, the run is at the store that opens the deep pass's dispatch with all premises of `Opened.drainEntry`
(`AtOpened`), or at a stop. `deep_premises_two` (`ProverAsm/Witness/CommitRows.lean`) has such an entry with two threads, for a
plan with no deep pass.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64 ProverAsm.Commit.X64.Keep
open ProverX64V3Clmul.Ntt ProverAsm.Contract.Commit

/-- **All premises of `Transform.Opened.drainEntry` on the states**: the site's first directive `m0`, the opening `o`. -/
def AtOpened [Host] (X : PubSite) (c : Call) (it : BitVec 64) (k S : Nat) (o : MachineState) : Prop :=
  ∃ ls σ m0, Opened X c it m0.dmem o.data ∧ X.Ok ∧ Pre c ∧ c.PubShared it ∧ c.VtOff it X.vtl ∧ S + drainFrame + 624 ≤ c.S ∧
    c.rt.budget ≤ S ∧ PoolSite X c it ls σ m0 ∧ o.pc = Host.addrOf (k + X.opens)

/-- **The deep pass's opening is reached** from the entry of `transform`. -/
theorem to_deep [Host] {Stp StpS : MachineState → Prop} {c : Call} {Ss k Sc St Sg Sr : Nat} {it : BitVec 64}
    {Bad : BitVec 64 → Prop} (H : c.Parts Ss k Sc St Sg Sr) (hs : TransformStops Stp StpS) (E : c.Entry it)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hC : c.j.Composes c.J c.H) (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) (hT : 2 ≤ c.T) (hds : c.ds < c.a.N)
    (hN : 2 ≤ c.a.windowRows / 2 ^ c.a.blockLog c.T) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtOpened deepSite c it k S o) ⟨c.m0, Host.addrOf k⟩ := by
  have hk := H.code
  refine ((H.start E he).bind fun _ h ↦ H.mid842 hs E he h).bind fun s h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  refine (Call.s842_1021 E.pre hk E.itOk E.arg E.offShared E.inl E.pub E.caller E.callerPool h).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨_, _, _, hA, -⟩ | ⟨h1, hE⟩
  · exact absurd hA.p.2.full (by omega)
  have hv := E.vt _ deepVt_mem
  refine (h1.deepSet hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.inTaskTls E.sink hC H.tlsStack
    H.tls H.plt he hE).bind fun s2 ⟨σ, ls, hD, h2⟩ ↦ ?_
  rcases h2 with ⟨hpc, -, -⟩ | ⟨-, hn⟩
  · have hQ := (hD.sinkAt E.pre hP E.offShared E.inl E.pub hv hT).site
    exact (hQ.opened hk deepSite_ok E.pre E.pub hpc).mono fun o ⟨hpc', hO⟩ ↦
      .inr ⟨ls, σ, _, hO, deepSite_ok, E.pre, E.pub, hv, hS, hbud, hQ, hpc'⟩
  · omega

#guard_axioms to_deep

end Deployment.C12.Openings
