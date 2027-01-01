module

public import ProverX64V3Clmul.Shim.CpuProveCalls
public import ProverX64V3Clmul.Shim.CpuProveMid
import ProverAsm.Heavy

/-!
# `cpu::prove` to 23 and to `prove_execution`'s entry, and on from each return of it (x86-64)

**`cpu_prove_mid_back`**: `cpu_prove_mid_in`, where the premise on `prove_execution`'s call also gets that each return of `prove_execution` with its postcondition goes on to `cpu::prove`'s return. So the two returns have an order.
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverX64V3Clmul.Prove.CpuProve (code)

public section

/-- **`cpu::prove` to directive 23, and from there to `Stp'`**, which starts at `prove_execution`'s entry (`hpe`). There it is known that from each return `u` of `prove_execution` the machine comes to `cpu::prove`'s return.
`tr`, `tr'`: the step relations before 23 and after it. -/
theorem cpu_prove_mid_back [Host] {Trace Block ι : Type} {k : Nat} (hp : Placed code k) {tr tr' : MachineState → (MachineState → Prop) → Prop}
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem) (hR' : ∀ {σ d}, rt'.Inv σ d → rt.Inv σ d)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) code k (jumpTable code) cuts entry) (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' code k (jumpTable code) cuts afterExec) (hW2 : Walks tr' code k (jumpTable code) cuts afterCopy) (hW3 : Walks tr' code k (jumpTable code) cuts okRun)
    (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithFromAnd S Ex Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl ρ m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt S σ0 x program ρ m0 st.data) u) →
      Eventually tr' (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt' Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (Stp' i ebl kbl) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have hr9 : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  subst hr9
  have hS' : Sc + frameSize ≤ S := hS
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.monoR (entry_step_in (K := fun _ ↦ True) (Ex := Ex) (XR := XR) hW0 hcall (fun _ _ _ _ _ _ _ ↦ trivial) (hex σ0 program bl) hS' hpre) fun st h ↦ ?_
  rcases h with ⟨h, -⟩ | h | ⟨g, h⟩
  · exact absurd hρ h
  · exact .inl h
  obtain ⟨p1, -, p2, p3, σ1, p4, p5, ebl, kbl, ⟨m, hc, hE⟩, p6, p7⟩ := h.p
  have hro : runOf C x program = (.ok e, ks) := hrun
  obtain ⟨q1, q2, q3, q4, q5⟩ := p7
  rw [hro] at q5
  obtain ⟨t1, t2⟩ := q5
  obtain ⟨i, t3⟩ := hX t2
  -- the state at 23
  have hreg : (afterExec.envAt k g st.data).regions = frameRs m0 := mk_regions h
  have hrsp : rspOf st.data = rspOf m0 - 1016#64 := by
    rw [show rspOf st.data = _ from h.m.regs .rsp (.ptr 0 8) rfl]
    show (afterExec.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [base0 hreg]
    show rspOf m0 - 1024#64 + 8#64 = _
    bv_omega
  have hr12 : reg st.data .r12 = reg m0 .rsi := (h.m.regs .r12 (.var Reg64.rsi.idx) rfl).trans (h.fixed.regs .rsi)
  refine .inr ⟨i, ebl, kbl, ⟨h.pc, hrsp, p1, hr12, m, hc, hE⟩, t3, ?_⟩
  -- the steps after it, for these blocks
  have hB : At2 k m0 frameSize (Out σ0 S m0) NoH afterExec
      (RunP (fun _ ↦ True) (fun a b ↦ a = ebl ∧ b = kbl) (XR' i) C rt' σ0 m0 x program 384) g st (rtRel σ0.own) :=
    ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, p1, fun _ _ ↦ trivial, p2, p3, σ1,
      ⟨hR p4.1 hE, p4.2⟩, p5, ebl, kbl, ⟨rfl, rfl⟩, p6, q1, q2, hL i q3, q4, by rw [hro]; exact ⟨t1, t3⟩⟩
  refine Eventually.bindR (afterExec_step_in hW1 hcall' (fun _ _ _ h ↦ h) hmc hS' hpre hB) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bindR (afterCopy_step_in hW2 h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
  · refine Eventually.bindR (okRunFreed_step_back hW3 (fun _ _ _ h ↦ h) hS' hpre h2) fun q ⟨σ, e', ks', ebl', kbl', m', hq, hr, hb, hm, hback⟩ ↦ ?_
    obtain ⟨rfl, rfl⟩ := hb
    rw [hrun] at hr
    obtain ⟨he, rfl⟩ := Prod.ext_iff.1 hr
    cases he
    subst hq
    refine hpe i σ _ _ m' ⟨hm.1, hm.2.1, hm.2.2.1⟩ fun u u1 u2 u3 ↦ ?_
    obtain ⟨g3, h3⟩ := hback u u1 u2 u3
    obtain ⟨r1, σ2, r2, r3⟩ := h3.p
    have h4 : At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67) (FinP C rt σ0 m0 x program) g3 u (rtRel σ0.own) := { h3 with p := ⟨r1, σ2, ⟨hR' r2.1, r2.2⟩, r3⟩ }
    exact tail_step hp hpre (show frameSize ≤ S by omega) (.inl rfl) h4
  · obtain ⟨-, e', he⟩ := h2.p
    have : (.ok e : Except (EntryTypes Trace Block).ExecError _) = .error e' := (congrArg Prod.fst hrun).symm.trans he
    cases this

end

end ProverX64V3Clmul.Shim.CpuProve

#guard_axioms ProverX64V3Clmul.Shim.CpuProve.cpu_prove_mid_back
