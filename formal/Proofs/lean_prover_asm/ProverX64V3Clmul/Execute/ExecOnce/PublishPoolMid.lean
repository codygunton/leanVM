module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughMid
public import ProverX64V3Clmul.Execute.ExecOnce.PoolSecond
import ProverAsm.Heavy

/-!
# The pool from the return of `execute_once` to `prove_execution`'s entry (x86-64)

**`publish_through_mid_pool`**: `publish_through_mid` for the shared memory with `PoolOf W`. If the pool at a return of `execute_once`, if there is one, is in `W`, so it is at directive 23, and at `prove_execution`'s entry (`MidPoolOf`), which is main's `EntryAt` with all its clauses.

**Not said**: which pool there is at a return of `prove_execution`. The build can set one up that is not in `W`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce OnceLeft)

@[expose] public section

/-- **`MidOf` with the pool named**, at 23 and at `prove_execution`'s entry. -/
def MidPoolOfAt [Host] {Block : Type} (tpr : Bool) (W : BitVec 64 → Prop) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (k : Nat) (rt : Runtime) (tb : BitVec 64) (off S Sc : Nat) (σs σ0 : RtState) (ms m0 : MachineData)
    (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (p : MachineState) : Prop :=
  PoolOf W p.data.dmem ∧ ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H p ∧
    Eventually (step1 Host.exe) (fun st ↦ EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st tpr ∧ TablesBuilt st.data.dmem ∧ PoolOf W st.data.dmem) p

/-- **`MidPoolOfAt` with `TOPOLOGY` set at `cpu::prove`'s return.** -/
abbrev MidPoolOf [Host] {Block : Type} (W : BitVec 64 → Prop) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) := MidPoolOfAt true W N

end

public section

/-- `cpu::prove`'s shared memory names its pool. -/
theorem publishVocab_pool [Kraken.Labels] {tb : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w : DataMem} : HasPool (publishVocab tb off σs ms w) := HasPool.whole (HasPool.tabled readyVocab_pool)

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e0 e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- 23 with nothing said of `TOPOLOGY` at the return. -/
theorem MidPoolOfAt.le {W : BitVec 64 → Prop} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {k : Nat} {p : MachineState} (h : MidPoolOf W N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks p) (tpr : Bool) :
    MidPoolOfAt tpr W N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks p :=
  let ⟨hp, P, ebl, kbl, σ, H, h1, h2, h3⟩ := h
  ⟨hp, P, ebl, kbl, σ, H, h1, h2, h3.mono fun _ ⟨h4, h5⟩ ↦ ⟨h4.le tpr, h5⟩⟩

/-- **`publish_through_mid` with the pool named** (`MidPoolOf`): from each return of a call of `execute_once` where the pool, if there is one, is in `W`, so it is at 23 and at `prove_execution`'s entry. **From `cpu::prove`'s call through one or two calls of `execute_once` to 23, and from there to `prove_execution`'s entry.** The premises are those of `publish_through_second`, and that the page counts of `N` are the run's or more. For `tp = true`, where `TOPOLOGY` is set at `cpu::prove`'s call,
the calls of `execute_once` come with it set. -/
theorem publish_through_mid_pool {tp : Bool} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {k k' : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    -- A representation of the witness that the calls of `execute_once` get; its program is `shimRepr`'s.
    {PR : ProgramRepr} (hPR : ∀ {d p q bl}, PR.programAt d p q bl → shimRepr.programAt d p q bl) (hpre0 : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hin0 : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) {W : BitVec 64 → Prop} (hW : PoolOf W m0.dmem) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith k m0 w ∧ AtFirstOnce k' w.data c ∧
      ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ0 H0 x program bl true c.data ∧ PoolOf W c.data.dmem ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ∀ σ1 H1, OnceLeft ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun e ks) (pagedReprOf Block N) rt So σ0 H0 program true c.data r.data σ1 H1 → PoolOf W r.data.dmem →
        Eventually (step1 Host.exe) (fun c2 ↦
          (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ MidPoolOf W N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks c2) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ1 H1 x program bl false c2.data ∧ PoolOf W c2.data.dmem ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 →
              ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun e ks) (pagedReprOf Block N) rt So σ1 H1 program false c2.data r2.data → PoolOf W r2.data.dmem →
              Eventually (step1 Host.exe) (MidPoolOf W N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks) r2) r)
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
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn ((publishVocab tb off σ0 m0 m0.dmem).pooled publishVocab_pool W) (pagedReprOf Block N) rt Sc (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
      (pageReprOf Block N P).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (fun st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) →
        EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st ∧ TablesBuilt st.data.dmem ∧ PoolOf W st.data.dmem) st) →
      MidPoolOf W N k rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e ks st := fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ by
    obtain ⟨m, hc, σ, H, σ', H', R⟩ := g1.call
    obtain ⟨R', hp23⟩ := R.unpooled
    obtain ⟨⟨σ1, H1, g4⟩, hP, hnew⟩ := h.published_of (N := N) hS (V := (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0).tabled m0.dmem) { g1 with call := ⟨m, hc, σ, H, σ', H', R'⟩ } g2
    exact ⟨hp23, P, ebl, kbl, σ1, H1, hP, g4, g3.mono fun _ hx ↦ hx hnew⟩
  refine (to_second_once_pool (hV := publishVocab_pool) hW (tp := tp) (C := Handoff.lateCallees e ks) (Z := callMine S m0) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → EntryAt rt tb off S Sc σs σ0 ms m0 H0 x program bl ρ e (withPages e P) ks ebl kbl st ∧ TablesBuilt st.data.dmem ∧ PoolOf W st.data.dmem)
    hp hpw h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hT hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) rfl (Handoff.lateCallees_runs e ks x program)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 hpx g8 ↦ .done _ fun hnew ↦ ?_) hmc hSo hS).mono fun c ⟨w, a1, a2, a3, rest⟩ ↦
      ⟨w, a1, a2, a3.unpooled_topoIf.1, a3.unpooled_topoIf.2, fun r1 k1 k2 σ1 H1 k3 kp ↦ (rest r1 k1 k2 σ1 H1 ⟨by simpa only [ExecVocab.pooled_frees] using k3.1.pooled_topoIf (hV := publishVocab_pool) kp, by simpa only [ExecVocab.pooled_frees] using k3.2⟩).mono fun st hst ↦ ?_⟩
  · obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    replace f3 := (ProverAsm.Model.End.programAt_only (PR := shimRepr) (P := (· = program))).2 ⟨hPR (ProverAsm.Model.End.programAt_only.1 f3).1, rfl⟩
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨⟨rfl, σ1, H1, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7, g6, fun hpl hml hrl ↦ h.entry (P := P) hS ⟨⟨f1, f2, f3, ⟨hN hP, f4⟩, f5⟩, f6⟩ g2 g3 g4 g6 hnew hpl hml hrl, g8⟩, g2.1.1.2.built hb, hpx⟩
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
  · exact hst.imp (.imp_right fin) (.imp_right fun ⟨g1, g2, g3⟩ ↦ ⟨g1, g2.unpooled_topoIf.1, g2.unpooled_topoIf.2, fun r2 a1 a2 ⟨σ2, H2, a3, a4⟩ kp ↦ (g3 r2 a1 a2 ⟨σ2, H2, by simpa only [ExecVocab.pooled_frees] using a3.pooled_topoIf (hV := publishVocab_pool) kp, by simpa only [ExecVocab.pooled_frees] using a4⟩).mono fun _ h ↦ fin h⟩)

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_through_mid_pool
