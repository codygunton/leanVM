module

public import ProverX64V3Clmul.Ntt.Transform.HaOver
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: from directive 1246 to the return

`Call.HandAt.returns`: the run from 1246 to the return address, with `TransformPost`. No pass was deferred.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k kh S Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop}

/-- **`transform` from `hand_over`'s dispatch to the return.** -/
theorem Call.HandAt.returns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hso : c.SinkOff it) (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) (hSs : Ss + 32 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hok : StopsOk Stp) (hstp : ∀ st, StpS st → Stp st)
    (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {s : MachineState}
    (h : c.HandAt Ss it ls σ s.data) (hpc : s.pc = Host.addrOf (k + 1246)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
        ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) s := by
  refine (h.sinkAt.handed hk handSite_ok hp hP hs hv hS hbud hd hok hstp hst hC
    (h.tramp hkh hp hP hBad hs hv hin hso hS hSs hC hfr) hpc).bind fun st h' => ?_
  rcases h' with h' | ⟨m, σ', ls', bs, H⟩
  · exact .done _ (.inl h')
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have hWP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq => hp.job_off hP two (.inl hq)
  have hWS : ∀ q, scratchRet c.m0 c.S q → ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq =>
    hp.job_off hP two (.inr hq)
  -- the registers and the frame at the end of the wait
  obtain ⟨hsp, haft, hdf⟩ := handSite_ok.at_out hk H.regs H.pc
  have haft : ∀ r ∈ [Reg64.rbx, .rbp], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have hbx : reg st.data .rbx = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have hbp : (reg st.data .rbp).toNat % 256 = 0 := by
    rw [haft _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact E.regs
  have fw : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt m.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact H.same.frame E h.site handSite_ok hp hs hS hWS (by omega) (by omega)
  have hpc' : st.pc = Host.addrOf (k + 1306) :=
    H.pc.trans (congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 1287 19))
  refine (hand_join hk (E.env_wf h.site hp hs H.kept) hpc' hsp hbx (fw (by decide) (E.mem.lockw 104 rfl))
    (H.same.waitEnd E h.site handSite_ok hp hs hS hWP)).bind fun s1 ⟨p1, p2, p3, p4, hrel⟩ => ?_
  have hitw : WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat := (fw (by decide) E.mem.itw).of_agree
    fun i hi => hrel.far _ fun hx => (h.site.stack_off hp hs (hp.fr_stk (by
      rw [po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))).1 ⟨two, .inl hx⟩
  have E1 : c.EndAt it false bs ls' σ' s1.data := H.endAt h.sinkAt handSite_ok (by decide) hp hP hs hin hS hfr
    h.endWords hrel p2 (p3.trans hdf) (by rw [p4]; exact hbp)
  exact (E1.returns hk hp hP hit hsh hs hin hc hcp hso hC hitw p1).mono fun _ hx => .inr hx

end

end

#guard_axioms Call.HandAt.returns

end ProverX64V3Clmul.Ntt.Transform
