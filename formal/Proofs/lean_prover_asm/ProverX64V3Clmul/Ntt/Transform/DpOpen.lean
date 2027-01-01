module

public import ProverX64V3Clmul.Ntt.Transform.WholeParts
import ProverX64V3Clmul.Ntt.Transform.DiEnd
import ProverX64V3Clmul.Ntt.Transform.DpPool
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: its task closure on the caller's thread, from the parts of the whole function

`Call.Parts.deepOpen`: the record `Call.DeepOpen`, which the whole function takes, from `Call.DeepSet.inline`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {c : Call} {it : BitVec 64} {Ss k Sc St Sg Sr : Nat} {Bad : BitVec 64 → Prop}

/-- **The deep pass's task closure on the caller's thread.** -/
theorem Call.Parts.deepOpen (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : TransformStops Stp StpS)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) : c.DeepOpen Stp k it := by
  obtain ⟨kc, hkc⟩ := H.deepTask
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf, hnull⟩ := hs.grow
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨N0, hN0, hL⟩ : ∃ N0 ≤ 1824, ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0 := by
    obtain ⟨_, _, _, _, _, _, hnum⟩ := H.numeric
    exact ⟨_, Nat.le_refl _, hnum.wide (Nat.le_refl _)⟩
  have h1 := H.claimStack
  have h2 := H.room
  obtain ⟨ev, tb, hN, -⟩ := E.pre.inputs E.inl
  exact ⟨fun ls σ s h hpc _ => h.inline H.code E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.sink
    E.tls E.winNe hN (fun _ hq => Call.ip_shared E.pre hP E.pub E.inl E.sink E.tls hfr hN hq) hkc hka hkf hkr hL H.lib hs.sink hnull E.lanes
    hsink hst hC H.sinkStack (by omega) (by omega) h1 hpc⟩

end

end

#guard_axioms Call.Parts.deepOpen

end ProverX64V3Clmul.Ntt.Transform
