import ProverX64V3Clmul.Pool.FinishCall.FirstPass
import ProverAsm.Heavy

/-!
# C12.11, clause 10: the opening of the fixups' dispatch in `segments::run`

`SiteG.pool_run` takes as premises the state of a pass at the store that opens its dispatch. `to_fixups`: from `.L567`
(directive 3625) with `FinPre` and `FixPre`, two threads and two tasks or more, the run reaches that store with all of them, or
an allocation failed. `FinPre` and `FixPre` hold together at the state of `c603_joint` (`Runtime/Witness/Joint/C6Fixups.lean`); with
its two outputs there is one task, so the run from it goes to the inline path.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 ProverX64V3Clmul ProverX64V3Clmul.Runtime ProverAsm.Runtime
open ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Execute

/-- **The premises of `SiteG.pool_run` on the state** `o` at the fixups' dispatch's opening store. -/
def AtFixups [Host] (F : FinG) (rt : Runtime) (sb : BitVec 64 → Prop) (k : Nat) (o : MachineState) : Prop :=
  ∃ e : DataMem, F.PassCtx rt ∧ F.JobPreWide (F.fixJob sb) ∧ o.pc = Host.addrOf (k + Fix.passCode.win.opn) ∧
    reg o.data .rsp = F.R ∧ o.data.df = false ∧ reg o.data .rbp = F.p ∧ reg o.data .r13 = 0#64 ∧
    F.Pub (F.fixJob sb) Fix.passCode.lock.lo e o.data.dmem ∧
    F.JobRunsIn rt (F.fixJob sb) Fix.passCode.lock.lo e (F.Effect (fixupsTask F.fx (Fix.chunkW F.L F.T) F.L) F.nT) (fun _ ↦ False) ∧
    ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (F.p + BitVec.ofNat 64 poolEntry) 8 v

/-- **The fixups' opening is reached** from `.L567`, with two threads and two tasks or more. -/
theorem to_fixups [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {F : FinG} {rt : Runtime} {k kt : Nat}
    {sb : BitVec 64 → Prop} (hp : NativeRustcX64.Placed SegmentsRun.code k)
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (h : F.FinPre rt) (hx : F.FixPre sb)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false)
    (hmem : st.data.dmem = F.d) (hT2 : 2 ≤ F.T) (hN : 2 ≤ F.nT) :
    Eventually (step1 Host.exe) (fun o ↦ Stp o ∨ AtFixups F rt sb k o) st := by
  have hF := h.stack.frame
  have hhi := hF.hi
  have ht : ∀ i < topoBytes, F.Still (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ h.ctx.stat (.inl (.inl (inRange_add (by decide) hi)))
  refine (Fix.head_spec (Stp := Stp) hp hpc hrsp (hmem ▸ hx.head h)).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, H⟩
  · exact .done _ (.inl h1)
  have hrsp1 : reg st1.data .rsp = F.R := H.rsp
  have hdf1 : st1.data.df = false := H.df.trans hdf
  have hout : ∀ q, ¬ InRange (F.R + BitVec.ofNat 64 448) 600 q → ¬ InRange F.it 1 q → st1.data.dmem.get? q = F.d.get? q := fun q a b ↦
    (H.out q a b).trans (by rw [hmem])
  have N1 : F.Near st1.data.dmem := ⟨hmem ▸ H.kept, fun q hq ↦
    hout q (fun hin ↦ hq (.inl (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin))) fun hin ↦ hq (.inr (.inl hin))⟩
  have hpool1 : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → st1.data.dmem.get? q = F.d.get? q := fun hT q hq ↦ by
    have hc := h.pool_clean hT hq
    exact hout q (fun hin ↦ hc.2.2.1 (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin)) hc.2.2.2
  have hn64 : F.nT < 2 ^ 64 := by have := h.stack.L55; have h1 : F.nT ≤ F.L := Fixups.nTasks_le (F.fixF sb); omega
  refine (Fix.pub_head hp hF hpc1 hrsp1 H.rbx hn64 H.frame (N1.topo h.ctx) h.pool.pub.topoNw (hF.apart (by decide) fun i hi ↦ (ht i hi).stk)
    h.pool.tlt).bind fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hm2, hrsp2, hdf2, hreg2⟩ := h2
  rcases hpc2 with ⟨hpc2, -, hT⟩ | ⟨-, hlt⟩
  swap
  · have h2 : 2 ≤ Fix.nTasksOf F.L F.T := hN
    omega
  have N : F.Near st2.data.dmem := hm2 ▸ N1
  have hpool : ∀ i < poolBytes, st2.data.dmem.get? (F.p + BitVec.ofNat 64 i) = F.d.get? (F.p + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [hm2]; exact hpool1 hT _ ⟨hT, .inl (inRange_ofLt hi)⟩
  have hj := hx.job h
  have hpp : PoolPre F.p F.wp F.T F.it F.cell F.σ st2.data.dmem := by
    refine (h.ctx.poolPre hT).of_agree hT (fun q hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ N.still (h.ctx.stat (.inl hq))) fun q hq ho ↦
      (h.ctx.pool_clean hT hq).1 (.inl ho)
    rw [hm2]
    exact hpool1 hT q hq
  refine (Fix.passCode.lock.run .ev (hp.walkIn _) (h.ctx.sitePlace hT) (n := (F.fixJob sb).n) (by have := hj.tasks; omega) hpp
    (fun i hi ↦ N.kept _ (h.ctx.stk_off (h.ctx.stack.frame.frame_stk hi)).1) hpc2 hrsp2 (hdf2.trans hdf1)
    (.inl ⟨rfl, (hreg2 .rbx (by simp [Fix.pubKeep])).trans H.rbx⟩)).mono fun o ⟨hpc3, L, _⟩ ↦ .inr ?_
  have P : F.Pub (F.fixJob sb) Fix.passCode.lock.lo st2.data.dmem o.data.dmem :=
    .of_lock h.ctx hT Fix.passCode.lock.low N hpool L
  refine ⟨_, h.ctx, hj, by rw [hpc3, Fix.passCode.opn], L.rsp, L.df, L.rbp, L.r13, P,
    hx.runs hpT hd h208 h hT (hm2 ▸ H.env _), ?_⟩
  obtain ⟨v, hv, hw⟩ := hpp.closed
  refine ⟨v, hv, hw.of_agree fun i hi ↦ ?_⟩
  rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
  exact L.pool _ (by unfold poolEntry poolBytes; omega) (.inr (by unfold poolEntry; omega))

#guard_axioms to_fixups

end Deployment.C12.Openings
