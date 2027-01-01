module

public import ProverX64V3Clmul.Ntt.Transform.DpSite
public import ProverX64V3Clmul.Ntt.Transform.DpStart
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: from its dispatch or its inline call to the return

- `Call.EndAt.deepReturns`: from the job's end (1156), after the sink's last call, to the return address with
  `TransformPost`. The rows were handed over, so the code does not call `hand_over`. The pool's path and the inline call
  both come here.
- `Call.DeepSet.returns`: from the dispatch (1036), on the pool, to the return, for claims whose code is
  `Call.TrampAt`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k S Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop} {bs : List Nat}

/-- **From the deep pass's end to the return**, `IN_TASK`'s address in RBX. -/
theorem Call.EndAt.deepReturns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H) {s : MachineState}
    (h : c.EndAt it true bs ls σ s.data) (hbx : reg s.data .rbx = it) (hpc : s.pc = Host.addrOf (k + 1156)) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
        ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) s := by
  obtain ⟨-, g5, g4, -⟩ := id h.plan
  have hlt := g5.1 rfl
  have hN64 : c.a.N < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, h63, -⟩ := hp.args
    omega
  have hdx := g4 (64, c.ds) (by simp)
  refine (deep_skip hk (h.clearEnv hp hit hs hin hc) hpc h.rsp hbx (g4 (32, c.a.N) (by simp)) hdx hN64 hp.ds_pos.1 hlt).bind
    fun s1 ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ => ?_
  have h1 := h.clear hp hP hit hs hin hc hcp hso p2 p3 p4 p6 p7
  refine h1.toReturn hk hp hP hit hsh hs hin hc hso hC p8 ?_ p1
  rw [p5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt hN64)]
  refine hdx.of_agree fun i hi => p7 _ fun hx => hc.itStack (hp.fr_stk ?_)
  rw [← eq_one hx, show c.fr 64 = c.fbase + BitVec.ofNat 64 64 from rfl, po_off]
  exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)

/-- **At 1036 with two threads or more** the setup is a site whose job calls the sink. -/
theorem Call.DeepSet.sinkAt {m : MachineData} (h : c.DeepSet it ls σ m) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it) (hv : c.VtOff it deepInPlaceVtableLabel)
    (hT : 2 ≤ c.T) : c.SinkAt deepSite it ls σ m :=
  ⟨h.late.poolSite deepSite_ok hp hsh hin hs hv (fun q hq => hP.2.2.2.2.2.2.1.window _ deepVt_mem q hq) hT h.rsp h.df
    h.tasks h.itr h.flag, h.late, rfl, h.job⟩

/-- **The deep pass on the pool**, from its dispatch to the return of `transform`. -/
theorem Call.DeepSet.returns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.VtOff it deepInPlaceVtableLabel)
    (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hso : c.SinkOff it)
    (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) (hd : DrainSpecMachine c.rt S c.cell c.sc.off)
    (hok : StopsOk Stp) (hstp : ∀ st, StpS st → Stp st)
    (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) (hT : 2 ≤ c.T)
    {s : MachineState} (h : c.DeepSet it ls σ s.data) (ht : c.TrampAt Stp deepSite it k S Ss ls σ s.data.dmem Bad)
    (hpc : s.pc = Host.addrOf (k + 1036)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
        ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) s := by
  have hA := h.sinkAt hp hP hsh hin hs hv hT
  refine (hA.handed hk deepSite_ok hp hP hs hv hS hbud hd hok hstp hst hC ht hpc).bind fun st h' => ?_
  rcases h' with h' | ⟨m, σ', ls', bs, H⟩
  · exact .done _ (.inl h')
  obtain ⟨_, E⟩ := id H.entry
  have hWP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq => hp.job_off hP hT (.inl hq)
  have hWS : ∀ q, scratchRet c.m0 c.S q → ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq =>
    hp.job_off hP hT (.inr hq)
  -- the registers and the frame at the end of the wait
  obtain ⟨hsp, haft, hdf⟩ := deepSite_ok.at_out hk H.regs H.pc
  have haft : ∀ r ∈ [Reg64.rbx, .rbp], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have hbx : reg st.data .rbx = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have hbp : (reg st.data .rbp).toNat % 256 = 1 := by
    rw [haft _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact E.regs
  have fw : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt m.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact H.same.frame E hA.site deepSite_ok hp hs hS hWS (by omega) (by omega)
  have hpc' : st.pc = Host.addrOf (k + 1097) :=
    H.pc.trans (congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 1078 19))
  refine (deep_join hk (E.env_wf hA.site hp hs H.kept) hpc' hsp hbx (fw (by decide) E.mem.itw)
    (fw (by decide) (E.mem.lockw 16 rfl)) (H.same.waitEnd E hA.site deepSite_ok hp hs hS hWP)).bind
    fun s1 ⟨p1, p2, p3, p4, p5, hrel⟩ => ?_
  have E1 : c.EndAt it true bs ls' σ' s1.data := H.endAt hA deepSite_ok (by decide) hp hP hs hin hS hfr h.words hrel p2
    (p3.trans hdf) (by rw [p4]; exact hbp)
  exact (E1.deepReturns hk hp hP hit hsh hs hin hc hcp hso hC p5 p1).mono fun _ hx => .inr hx

end

end

#guard_axioms Call.EndAt.deepReturns
#guard_axioms Call.DeepSet.returns

end ProverX64V3Clmul.Ntt.Transform
