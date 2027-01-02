module

public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.RunPlaced
public import ProverAsm.Contract.Prove.TopoIf
import ProverAsm.Heavy

/-!
# The published run at `prove_execution`'s entry

**`publish_to_execution`**: `cpu::prove`'s call on `start`'s program, where `execute_once`'s contract is for this call and one run `e` (`ExecuteOnceSharedIn`, `oneRun`), reaches
`prove_execution`'s entry (`AtExecution`) for that run in memory with `P` pages, at least the run's, or a stop of that contract. It is `cpu_prove_shared_mid`, whose run does not
return. `publish_run` goes on from the same entry to directive 69; it does not give the state at the entry.
**`publish_to_execution_blocks`** says also which blocks are kept there (`AtExecutionWith`). **`publish_to_execution_pages`** takes the contract with both bounds on the pages (`pagedReprExact`)
and gives both for `P`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverX64V3Clmul.Shim
open ProverAsm.Model.Orch (Execution Blocks Callees)

@[expose] public section

/-- **`AtExecution` with the blocks `Bs`** there as at `cpu::prove`'s entry `m0` (`BlocksAt`). -/
def AtExecutionWith [CallShape] [Host] {Trace Block : Type} (Bs : HeapBlock → Prop) (C : Callees (EntryTypes Trace Block)) (XR : ProverAsm.Contract.Prove.ExecRepr Trace Block) (rt : Runtime)
    (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (H0 : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (S Sc : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (ρ : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! proveExecutionLabel ∧ ∃ σ H e ks ebl kbl, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
    SharedEntry XR rt tb cell off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ H x program bl e ks ebl kbl ρ st.data ∧
    CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) st.data ∧ BlocksAt Bs m0 Sc σ H (ebl ++ kbl) st.data

end

public section

/-- The entry itself. -/
theorem AtExecutionWith.at_ [CallShape] [Host] {Trace Block : Type} {Bs : HeapBlock → Prop} {C : Callees (EntryTypes Trace Block)} {XR : ProverAsm.Contract.Prove.ExecRepr Trace Block} {rt : Runtime} {tb cell : BitVec 64}
    {off : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {S Sc : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {ρ : Nat} {st : MachineState} (h : AtExecutionWith Bs C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st) :
    AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st :=
  let ⟨h0, σ, H, e, ks, ebl, kbl, h1, h2, h3, _⟩ := h
  ⟨h0, σ, H, e, ks, ebl, kbl, h1, h2, h3⟩

/-- An entry says nothing of no block. -/
theorem AtExecution.none [CallShape] [Host] {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ProverAsm.Contract.Prove.ExecRepr Trace Block} {rt : Runtime} {tb cell : BitVec 64}
    {off : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {S Sc : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {ρ : Nat} {st : MachineState} (h : AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st) :
    AtExecutionWith (fun _ ↦ False) C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st :=
  let ⟨h0, σ, H, e, ks, ebl, kbl, h1, h2, h3⟩ := h
  ⟨h0, σ, H, e, ks, ebl, kbl, h1, h2, h3, fun _ h ↦ h.elim⟩

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- A `TABLES` that was built in `w` is built where it is kept. -/
theorem TablesKept.built {w d : DataMem} {σ : RtState} {H : BitVec 64 → Prop} (h : TablesKept w σ d H) (hb : TablesBuilt w) : TablesBuilt d :=
  (Moved.word fun i hi ↦ ((h.1 hb).1 _ (.inl (by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)))).2).trans hb

/-- **`publish_to_execution_of` for an entry that may have `TOPOLOGY` set** (`hT`), from the contract of `execute_once` for such calls. For `tp = true` this is a premise on the state at the entry; no caller is shown to meet it. -/
theorem publish_to_execution_from [CallShape] {tp : Bool} {k k' : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    (hone : ExecuteOnceSharedIn Stp ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : CpuProvePreGot (callRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine Eventually.bind (cpu_prove_shared_mid (Z := callMine S m0) (Stp := Stp) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := (publishVocab tb off σ0 m0 m0.dmem).topoIf tp)
    (Stp' := fun P ebl kbl st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
      AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)
    hp h.rate hpre ⟨ExecVocab.topoIf_entry (tabled_start h.shared.1) hT, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC0 p _ _)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (hrun x) hone hSo)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ .done _ fun hnew ↦ ?_) hmc hS) fun st hst ↦ ?_
  · obtain ⟨C, hC, -⟩ := callees_one (withPages e P) ks
    obtain ⟨⟨f1, f2, f3, ⟨-, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨C, hC, ⟨rfl, σ1, H1, withPages e P, ks, ebl, kbl, hC _ _ _, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since (ExecVocab.topoIf_base g2.1.1).1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7⟩, (ExecVocab.topoIf_base g2.1.1).2.built hb⟩
    · rcases hq with hq | ⟨o, ho, hq⟩
      · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact .inr ⟨(reg m0 .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
        · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
        · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr ⟨(reg m0 .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
      · exact .inr ⟨(reg m0 .r8, 48), by simp, by rwa [g6.r8] at hq⟩
  · rcases hst with hst | ⟨P, ebl, kbl, g1, g2, g3⟩
    · exact .done _ (.inr hst)
    · obtain ⟨-, hP, hnew⟩ := h.published_of hS { g1 with call := g1.call.imp fun _ ⟨h1, σ, H, σ', H', R⟩ ↦ ⟨h1, σ, H, σ', H', R.base⟩ } g2
      exact g3.mono fun _ hx ↦ .inl (let ⟨C, hx⟩ := hx hnew; ⟨C, P, hP, hx⟩)

/-- **`publish_to_execution_blocks`, for the page counts that `N` allows.** -/
theorem publish_to_execution_of [CallShape] {k k' : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  publish_to_execution_from (tp := false) hp hpw h hsh hb nofun hone hmc hSo hS

/-- **`publish_to_execution`, with the blocks that no call shares** kept from `cpu::prove`'s call. -/
theorem publish_to_execution_blocks [CallShape] {k k' : Nat} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  publish_to_execution_of (N := fun e P ↦ e.mem.pages ≤ P) hp hpw h hsh hb hone hmc hSo hS

/-- **`publish_to_execution_blocks`, with both bounds on the pages** `P` of the published run (`PagesOf`), from a contract of `execute_once` that has them (`pagedReprExact`). -/
theorem publish_to_execution_pages [CallShape] {k k' : Nat} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprExact Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), PagesOf e P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  publish_to_execution_of hp hpw h hsh hb hone hmc hSo hS

/-- **From `cpu::prove`'s call to `prove_execution`'s entry for the run `e`.** Else the run ends in `Stp`, where `execute_once`'s contract may end. The call does not return: the rate is in
`1..=4` and `execute_once` gives no error. -/
theorem publish_to_execution [CallShape] {k k' : Nat} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
        AtExecution C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  (publish_to_execution_blocks hp hpw h hsh hb hone hmc hSo hS).mono fun _ h ↦ h.imp_left fun ⟨C, P, h1, h2, h3, h4⟩ ↦ ⟨C, P, h1, h2, h3.at_, h4⟩

end

end

#guard_axioms publish_to_execution_blocks
#guard_axioms publish_to_execution_pages
#guard_axioms publish_to_execution

end ProverAsm.Contract.Prove.EntryImage
