module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
public import ProverAsm.Contract.Prove.Handoff.LateError
public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.PublishEntry
public import ProverAsm.Contract.Prove.PublishToExecution
import ProverAsm.Heavy

/-!
# The published run through directive 23 of `cpu::prove` (x86-64)

**`publish_through_mid`**: `publish_through_second` with directive 23 as one more cut. From each return of the call of `execute_once` that gives the run, the machine comes to 23 with this run in memory
(`AtPublished`), and from 23 to `prove_execution`'s entry with the same run in the same page count (`MidOf`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End.Repr (shimRepr callRepr)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce OnceLeft)

public section

/-- **`prove_execution`'s entry `st`** in the call of `cpu::prove` from `m0`, with the run `e` and the lanes `ks` in their blocks `ebl`, `kbl`: what `AtExecutionWith` has, with these blocks named, the arguments, and, if
the program and the run are within the sizes that `layout_of` takes, `ExecEntry`. All for one state `σ1` of the runtime and one shared memory `H1`. The last clause: from each return of
`prove_execution` there (`ExecutionSharedRet`) the run comes to `cpu::prove`'s return, for the run `e0` with its own page count and the callees that give an input error (`lateCallees`). `TOPOLOGY` is set at this entry, at each return of `prove_execution` that is
meant here, and at `cpu::prove`'s return: the run set it, so nothing is asked of it at the call. A stop says nothing of it.
`tpr`: with `false`, the return is the same with nothing said of `TOPOLOGY`. -/
@[expose] def EntryAt [ProverAsm.Model.End.Repr.CallShape] [Host] {Block : Type} (rt : Runtime) (tb : BitVec 64) (off S Sc : Nat) (σs σ0 : RtState) (ms m0 : MachineData) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (ρ : Nat) (e0 e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (st : MachineState) (tpr : Bool := true) : Prop :=
  st.pc = Kraken.label! proveExecutionLabel ∧ ∃ (σ1 : RtState) (H1 : BitVec 64 → Prop),
    SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl e ks ebl kbl ρ st.data ∧
    CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) st.data ∧ BlocksAt (OwnBlocks σ0 H0) m0 Sc σ1 H1 (ebl ++ kbl) st.data ∧ ExecutionArgs m0 st.data ∧
    (program.decoded.prog.length.log2 ≤ 31 → e.mem.len.log2 ≤ 32 → (∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30) →
      ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl e ks ebl kbl ρ σ1 H1 st.data) ∧
    ∀ u : MachineState, u.pc = retOf st.data → rspOf u.data = rspOf st.data + 8#64 → ExecutionSharedRet (publishVocab tb off σ0 m0 m0.dmem).topoed (Handoff.lateCallees e0 ks) rt Sc x program e0 ks ebl kbl ρ σ1 H1 st.data u.data →
      Eventually (step1 Host.exe) (fun f ↦ f.pc = retOf m0 ∧ rspOf f.data = rspOf m0 + 8#64 ∧
        CpuSharedRet ((publishVocab tb off σ0 m0 m0.dmem).topoIf tpr) (Handoff.lateCallees e0 ks) rt S (callMine S m0) x program ρ σ0 H0 m0 f.data) u

/-- **Directive 23 at `p`, with the run `e` and the lanes `ks`** in a page count `P` that `N` allows, and from there `prove_execution`'s entry with the same run in `P` pages. `tpr`: as in `EntryAt`. -/
@[expose] def MidOfAt [ProverAsm.Model.End.Repr.CallShape] [Host] {Block : Type} (tpr : Bool) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (k : Nat) (rt : Runtime) (tb : BitVec 64) (off S Sc : Nat) (σs σ0 : RtState) (ms m0 : MachineData)
    (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (p : MachineState) : Prop :=
  ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H p ∧
    Eventually (step1 Host.exe) (fun st ↦ EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st tpr ∧ TablesBuilt st.data.dmem) p

/-- **`MidOfAt` with `TOPOLOGY` set at `cpu::prove`'s return.** -/
abbrev MidOf [ProverAsm.Model.End.Repr.CallShape] [Host] {Block : Type} (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) := MidOfAt true N

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e0 e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- The entry with nothing said of `TOPOLOGY` at the return. -/
theorem EntryAt.le [ProverAsm.Model.End.Repr.CallShape] {ebl kbl : List HeapBlock} {st : MachineState} (h : EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e0 e ks ebl kbl st) (tpr : Bool) : EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e0 e ks ebl kbl st tpr :=
  let ⟨h1, σ1, H1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨h1, σ1, H1, h2, h3, h4, h5, h6, fun u a b c ↦ (h7 u a b c).mono fun _ ⟨d1, d2, d3⟩ ↦ ⟨d1, d2, CpuSharedRet.topoed_le (V := publishVocab tb off σ0 m0 m0.dmem) d3 tpr⟩⟩

/-- 23 with nothing said of `TOPOLOGY` at the return. -/
theorem MidOfAt.le [ProverAsm.Model.End.Repr.CallShape] {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {k : Nat} {p : MachineState} (h : MidOf N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks p) (tpr : Bool) : MidOfAt tpr N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks p :=
  let ⟨P, ebl, kbl, σ, H, h1, h2, h3⟩ := h
  ⟨P, ebl, kbl, σ, H, h1, h2, h3.mono fun _ ⟨h4, h5⟩ ↦ ⟨h4.le tpr, h5⟩⟩

/-- `AtExecutionWith` for callees `C` that give this run. -/
theorem EntryAt.execution [ProverAsm.Model.End.Repr.CallShape] {ebl kbl : List HeapBlock} {st : MachineState} (h : EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e0 e ks ebl kbl st) {C : Callees (EntryTypes RunTrace Block)}
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) :
    AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st :=
  let ⟨h1, σ1, H1, h2, h3, h4, _⟩ := h
  ⟨h1, σ1, H1, e, ks, ebl, kbl, hC, h2, h3, h4⟩

/-- **From `cpu::prove`'s call through one or two calls of `execute_once` to 23, and from there to `prove_execution`'s entry.** The premises are those of `publish_through_second`, and that the page counts of `N` are the run's or more. For `tp = true`, where `TOPOLOGY` is set at `cpu::prove`'s call,
the calls of `execute_once` come with it set. -/
theorem publish_through_mid [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {k k' : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    -- A representation of the witness that the calls of `execute_once` get; its program is `shimRepr`'s.
    {PR : ProgramRepr} (hPR : ∀ {d p q bl}, PR.programAt d p q bl → callRepr.programAt d p q bl) (hpre0 : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hin0 : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith k m0 w ∧ AtFirstOnce k' w.data c ∧
      ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ∀ σ1 H1, OnceLeft ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun e ks) (pagedReprOf Block N) rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦
          (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ MidOf N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks c2) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 →
              ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun e ks) (pagedReprOf Block N) rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (MidOf N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : CpuProvePreGot (PR.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := hpre0
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (PR.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := hin0
    exact ⟨g1, wbl, g2, g3⟩
  have fin : ∀ {st : MachineState}, (∃ P ebl kbl, CpuProve.AtReturn k S m0
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (publishVocab tb off σ0 m0 m0.dmem) (pagedReprOf Block N) rt Sc (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
      (pageReprOf Block N P).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (fun st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) →
        EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st ∧ TablesBuilt st.data.dmem) st) →
      MidOf N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks st := fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ by
    obtain ⟨⟨σ1, H1, g4⟩, hP, hnew⟩ := h.published_of (N := N) hS g1 g2
    exact ⟨P, ebl, kbl, σ1, H1, hP, g4, g3.mono fun _ hx ↦ hx hnew⟩
  refine (to_second_once_back (tp := tp) (C := Handoff.lateCallees e ks) (Z := callMine S m0) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st ∧ TablesBuilt st.data.dmem)
    hp hpw h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hT hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) rfl (Handoff.lateCallees_runs e ks x program)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 g8 ↦ .done _ fun hnew ↦ ?_) hmc hSo hS).mono fun c ⟨w, a1, a2, a3, rest⟩ ↦
      ⟨w, a1, a2, a3, fun r1 k1 k2 σ1 H1 k3 ↦ (rest r1 k1 k2 σ1 H1 k3).mono fun st hst ↦ ?_⟩
  · obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    replace f3 := (ProverAsm.Model.End.programAt_only (PR := callRepr) (P := (· = program))).2 ⟨hPR (ProverAsm.Model.End.programAt_only.1 f3).1, rfl⟩
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨⟨rfl, σ1, H1, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7, g6, fun hpl hml hrl ↦ h.entry (P := P) hS ⟨⟨f1, f2, f3, ⟨hN hP, f4⟩, f5⟩, f6⟩ g2 g3 g4 g6 hnew hpl hml hrl, g8⟩, g2.1.1.2.built hb⟩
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
  · exact hst.imp (.imp_right fin) (.imp_right fun ⟨g1, g2, g3⟩ ↦ ⟨g1, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).mono fun _ h ↦ fin h⟩)

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_through_mid
