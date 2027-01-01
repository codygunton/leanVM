module

public import ProverX64V3Clmul.Shim.CpuProveFreed

/-!
# `cpu::prove` at the return of `execute_with` (directive 23)

`cpu_prove_mid`: on a rate in `1..=4` and a run that `execute_with` gives, the call of `cpu::prove` reaches directive 23 with what `execute_with`'s contract says of its
return (`Ex`), and from that state it goes on to `Stp'`, where the premise on `prove_execution`'s call ends. The run's blocks and the lanes' are the same at both. The steps
after 23 may use a finer representation of the run, `XR' i`, where `i` is what the contract's `XR` leaves open (`hX`), and a runtime `rt'` with more in its invariant, which
the return gives (`hR`). `cpu_prove_mid_or`: the same where the call of `prove_execution` may return; then `cpu::prove` returns.
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverX64V3Clmul.Prove.CpuProve (code)

@[expose] public section

/-- **The state at directive 23** of the call from `m0`: RSP, R12, DF, the call `m` of `execute_with` and what its contract says of the return and the blocks. -/
structure AtReturn [Host] (k S : Nat) (m0 : MachineData) (Ex : MachineData → MachineData → List HeapBlock → List HeapBlock → Prop) (ebl kbl : List HeapBlock)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  rsp : rspOf st.data = rspOf m0 - 1016#64
  df : st.data.df = false
  r12 : reg st.data .r12 = reg m0 .rsi
  call : ∃ m, ExecuteCall S m0 m ∧ Ex m st.data ebl kbl

end

public section

/-- A postcondition of `cpu::prove` at `rt'` is one at a runtime `rt` whose invariant follows. -/
theorem _root_.ProverX64V3Clmul.Shim.CpuProvePostM.weaken [Kraken.Labels] {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {rt rt' : Runtime} {S ρ : Nat} {σ : RtState} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {m m' : MachineData} (h : CpuProvePostM C rt' S σ x program ρ m m') (hR : ∀ {σ d}, rt'.Inv σ d → rt.Inv σ d) : CpuProvePostM C rt S σ x program ρ m m' := by
  obtain ⟨σ', ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  exact ⟨σ', ⟨⟨h1, hR h2, h3⟩, h4⟩, h5⟩

/-- **`cpu_prove_mid_in` with the return at the runtime `rt'`**, which has what `execute_with` left (`hR`). -/
theorem cpu_prove_mid_at [Host] {Trace Block ι : Type} {k : Nat} (hp : Placed code k) {tc tr tr' : MachineState → (MachineState → Prop) → Prop}
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem) {G : Prop}
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) code k (jumpTable code) cuts entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' code k (jumpTable code) cuts afterExec) (hW2 : Walks tr' code k (jumpTable code) cuts afterCopy) (hW3 : Walks tr' code k (jumpTable code) cuts okRun)
    (hW4 : G → Walks tr' code k (jumpTable code) cuts (tail 67)) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithFromAndBy tc S Ex Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      Eventually tr' (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl ρ m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpyBy rt' tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt' S σ0 x program ρ m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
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
  · refine Eventually.bindR (okRunFreed_step_in (G := G) (Stp := Stp' i ebl kbl) hW3 (fun _ _ _ h ↦ h)
      (fun σ e' ks' ebl' kbl' hr hb m' hm ↦ ?_) hS' hpre h2) fun st3 h3 ↦ ?_
    swap
    · rcases h3 with ⟨g3, h3⟩ | h3
      · obtain ⟨⟨r1, σ2, r2, r3⟩, hG⟩ := h3.p
        have h4 : At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67) (FinP C rt' σ0 m0 x program) g3 st3 (rtRel σ0.own) :=
          ⟨h3.pc, h3.fixed, h3.wf, h3.m, h3.kept, h3.frame, h3.outer, h3.born, r1, σ2, r2, r3⟩
        exact Eventually.monoR (tail_step_in_at (hW4 hG) hpre (show frameSize ≤ S by omega) (.inl rfl) h4) fun _ h ↦ .inl ⟨h.1, h.2.1, h.2.2, hG⟩
      · exact .done _ (.inr h3)
    obtain ⟨rfl, rfl⟩ := hb
    rw [hrun] at hr
    obtain ⟨he, rfl⟩ := Prod.ext_iff.1 hr
    cases he
    exact hpe i σ _ _ m' ⟨hm.1, hm.2.1, hm.2.2.1⟩
  · obtain ⟨-, e', he⟩ := h2.p
    have : (.ok e : Except (EntryTypes Trace Block).ExecError _) = .error e' := (congrArg Prod.fst hrun).symm.trans he
    cases this

/-- **`cpu::prove` to directive 23, and from there to its return, or to `Stp'`.** `hpe`: the call of `prove_execution` may return (`ProveExecutionFreedPost`). `G`: one more fact of that return, with
which the runtime `rt'` of the later steps has the invariant of `rt` (`hR'`).
`tr`, `tr'`: the step relations before 23 and after it. -/
theorem cpu_prove_mid_in [Host] {Trace Block ι : Type} {k : Nat} (hp : Placed code k) {tc tr tr' : MachineState → (MachineState → Prop) → Prop}
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem) {G : Prop} (hR' : G → ∀ {σ d}, rt'.Inv σ d → rt.Inv σ d)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) code k (jumpTable code) cuts entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' code k (jumpTable code) cuts afterExec) (hW2 : Walks tr' code k (jumpTable code) cuts afterCopy) (hW3 : Walks tr' code k (jumpTable code) cuts okRun)
    (hW4 : G → Walks tr' code k (jumpTable code) cuts (tail 67)) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithFromAndBy tc S Ex Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      Eventually tr' (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl ρ m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpyBy rt' tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt S σ0 x program ρ m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  Eventually.monoR (cpu_prove_mid_at hp hρ hpre hrun hX hL hR (G := G) hW0 hcall hW1 hW2 hW3 hW4 hcall' hex hpe hmc hS) fun _ ↦ Or.imp_right fun ⟨i, ebl, kbl, h1, h2, h3⟩ ↦
    ⟨i, ebl, kbl, h1, h2, Eventually.monoR h3 fun _ ↦ Or.imp_left fun ⟨a, b, c, hG⟩ ↦ ⟨a, b, c.weaken (hR' hG), hG⟩⟩

/-- **`cpu_prove_mid_in`** by the machine's steps. -/
theorem cpu_prove_mid_or [Host] {Trace Block ι : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem) {G : Prop} (hR' : G → ∀ {σ d}, rt'.Inv σ d → rt.Inv σ d)
    (hex : ExecuteWithFromAnd S Ex Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ProveExecutionFreedPost C rt' Sc σ x program e ks ebl kbl ρ m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt' Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt S σ0 x program ρ m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_mid_in hp hρ hpre hrun hX hL hR hR' (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) (fun _ ↦ walks_exe hp) callsIn_exe hex hpe hmc hS

/-- **A call of `cpu::prove` whose run fails**, with the return at the runtime `rt'`: `execute_with` gives the error, and what it leaves gives the invariant of `rt'` (`hR`). -/
theorem cpu_prove_err_at [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : (EntryTypes Trace Block).ExecError} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.error e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem)
    (hex : ExecuteWithFromAnd S Ex Stp σ0 m0 PR C XR rt Sc x) (hmc : MemcpySpec rt' Sc) (hfree : FreeSpec rt' Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuProvePostM C rt' S σ0 x program ρ m0 st.data) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have hr9 : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  subst hr9
  have hS' : Sc + frameSize ≤ S := hS
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine (entry_step_and (K := fun _ ↦ True) (Ex := Ex) (XR := XR) hp (fun _ _ _ _ _ _ _ ↦ trivial) (hex σ0 program bl) hS' hpre).bind fun st h ↦ ?_
  rcases h with ⟨h, -⟩ | h | ⟨g, h⟩
  · exact absurd hρ h
  · exact .done _ (.inr h)
  obtain ⟨p1, -, p2, p3, σ1, p4, p5, ebl, kbl, ⟨m, hc, hE⟩, p6, p7⟩ := h.p
  have hro : runOf C x program = (.error e, ks) := hrun
  obtain ⟨q1, q2, q3, q4, q5⟩ := p7
  rw [hro] at q5
  have hB : At2 k m0 frameSize (Out σ0 S m0) NoH afterExec
      (RunP (fun _ ↦ True) (fun _ _ ↦ True) XR C rt' σ0 m0 x program 384) g st (rtRel σ0.own) :=
    ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, p1, fun _ _ ↦ trivial, p2, p3, σ1,
      ⟨hR p4.1 hE, p4.2⟩, p5, ebl, kbl, trivial, p6, q1, q2, q3, q4, by rw [hro]; exact q5⟩
  refine Eventually.bind (afterExec_step hp (fun _ _ _ h ↦ h) hmc hS' hpre hB) fun st1 ⟨g1, h1⟩ ↦ ?_
  refine Eventually.bind (afterCopy_step hp h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
  · obtain ⟨-, e', he⟩ := h2.p
    have : (.error e : Except _ (Execution (EntryTypes Trace Block))) = .ok e' := (congrArg Prod.fst hrun).symm.trans he
    cases this
  · refine Eventually.bind (errRun_step_at hp hfree hS' hpre h2) fun st3 h3 ↦ ?_
    rcases h3 with h3 | ⟨g3, h3⟩
    · exact .done _ (.inl h3)
    · exact (tail_step_in_at (walks_exe hp) hpre (show frameSize ≤ S by omega) (.inr rfl) h3).mono fun _ h ↦ .inl h

/-- **`cpu::prove` to directive 23, and from there to `Stp'`.** -/
theorem cpu_prove_mid [Host] {Trace Block ι : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} {σ0 : RtState} {m0 : MachineData}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) {e : Execution (EntryTypes Trace Block)} {ks : Blocks}
    (hrun : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Ex : List HeapBlock → MachineData → MachineData → List HeapBlock → List HeapBlock → Prop} {Stp : MachineState → Prop}
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hL : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    {rt' : Runtime} (hR : ∀ {σ m d ebl kbl}, rt.Inv σ d.dmem → Ex bl m d ebl kbl → rt'.Inv σ d.dmem) (hex : ExecuteWithFromAnd S Ex Stp σ0 m0 PR C XR rt Sc x)
    (hpe : ∀ i σ ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt' Sc σ x program bl e ks ebl kbl ρ m ∧ FromEntry σ0 m0 σ m ∧ ExecutionCall σ0 S m0 σ (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt' Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ i ebl kbl, AtReturn k S m0 (Ex bl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  (cpu_prove_mid_or hp hρ hpre hrun hX hL hR (G := False) (fun h ↦ h.elim) hex (fun i σ ebl kbl m h ↦ (hpe i σ ebl kbl m h).mono fun _ ↦ .inr) hmc hS).mono fun _ ↦
    Or.imp_right fun ⟨i, ebl, kbl, h1, h2, h3⟩ ↦ ⟨i, ebl, kbl, h1, h2, h3.mono fun _ h ↦ h.elim (fun h ↦ h.2.2.2.elim) id⟩

end

end ProverX64V3Clmul.Shim.CpuProve

#guard_axioms ProverX64V3Clmul.Shim.CpuProve.cpu_prove_mid
