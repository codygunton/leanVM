module

public import ProverAsm.Contract.Prove.Handoff.LateError
public import ProverAsm.Contract.Prove.TopoIf
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Heavy

/-!
# `cpu::prove`'s return with an input error, in a call of Prove (x86-64)

**`publish_late_error`**: from `cpu::prove`'s entry in a call of Prove, for the run `e` that `execute_once` gives, each run comes to one of these:

- the start of the build of `prove_execution` (118), with the state that the build takes: the model gives no error (`¬ LateResult`);
- `cpu::prove`'s **return**, with the error that the model gives (`CpuSharedRet`, for `lateCallees`): unconstrained reads, or a stack that is too large. The runtime owns only what it owned at the
  call, or what was unmapped or shared there; the shared memory is in its state, and each other live block is live;
- a stop inside `layout_of`, called from a state at directive 69 that a possible run comes to, or a stop of `execute_once`'s contract (`Stp`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Shim.ProveExec (At69)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The start of the build** at `st`: directive 118, with the layout and the pool. A possible run from `s0` comes to `prove_execution`'s entry `mx`, and from `mx` to the state `d` at 69, before its call of `layout_of`. -/
def AtBuildStartFrom [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (cd : Nat) (s0 st : MachineState) : Prop :=
  st.pc = Host.addrOf (cd + 118) ∧ ∃ mx σ1 cold T pool wp sc d σ', Runs Host.exe s0 ⟨mx, Host.addrOf cd⟩ ∧ Runs Host.exe ⟨mx, Host.addrOf cd⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ At69 mx d ∧
    At118At cold b.rt (warmHold σ1 tb T pool wp sc mx.dmem) mx (execStack b + 8) σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc mx d σ' st.data

/-- **The start of the build** at `st`, in the run from `prove_execution`'s entry `mx` in the call of `cpu::prove` from `m`: directive 118, with the layout and the pool. -/
def AtBuildStart [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (cd : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (cd + 118) ∧ ∃ mx σ1 cold T pool wp sc d σ', At69 mx d ∧
    At118At cold b.rt (warmHold σ1 tb T pool wp sc mx.dmem) mx (execStack b + 8) σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc mx d σ' st.data

/-- `AtBuildStartFrom` gives `AtBuildStart`. -/
theorem AtBuildStartFrom.start [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {cd : Nat} {s0 st : MachineState} (h : AtBuildStartFrom b tb cd s0 st) :
    AtBuildStart b tb cd st :=
  let ⟨hpc, mx, σ1, cold, T, pool, wp, sc, d, σ', _, _, h⟩ := h
  ⟨hpc, mx, σ1, cold, T, pool, wp, sc, d, σ', h⟩

/-- **`cpu::prove` returned with an input error** at `st`, from its entry `m` with the runtime at `σ` and the shared memory `H0`, for the run `e` with the lanes `ks`. `V`: the names of the shared memory. -/
def CpuLateReturn [Host] {Block : Type} (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ CpuSharedRet V (lateCallees e ks) rt S (callMine S m) x program x.rho σ H0 m st.data ∧ LateResult (lateCallees e ks) x program e ks

end

public section

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off Sw Sp So cd k k' : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {szs : Sizes}
  {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- The build's start in a run that begins earlier. -/
theorem AtBuildStartFrom.after {s s0 st : MachineState} (h : AtBuildStartFrom b tb cd s0 st) (hr : Runs Host.exe s s0) : AtBuildStartFrom b tb cd s st := by
  obtain ⟨hpc, mx, σ1, cold, T, pool, wp, sc, d, σ', h1, h⟩ := h
  exact ⟨hpc, mx, σ1, cold, T, pool, wp, sc, d, σ', hr.trans h1, h⟩

/-- **`publish_late_error_from` with `TOPOLOGY` detected at the return.** For `tp = false` nothing is asked of it at the entry. -/
theorem publish_late_error_topoed {tp : Bool} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m) (hT : tp = true → ∃ T, TopologyAt T m.dmem)
    (hone : ExecuteOnceSharedIn Stp ((publishVocab tb off σ m m.dmem).topoIf tp) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : ∀ P, e.mem.pages ≤ P → ∀ C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) →
      RunsProgAt C x program img steps) :
    Eventually (step1 Host.exe) (fun st ↦ (AtBuildStartFrom b tb cd ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ st ∧ ¬ LateResult (lateCallees e ks) x program e ks) ∨ CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp).topoed b.rt b.S σ (Hm m.dmem) x program e ks m st ∨
        (∃ d, Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have hsh := A.shared
  have b1 := B.build
  have hS : b.S - 1024 + 1024 ≤ b.S := by omega
  have hthr : ThreadsStep b.σ₀ σ b.m0 m := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (shimRepr.only (· = program)) b.rt b.S σ x program bl x.rho m := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (shimRepr.only (· = program)) (Hm m.dmem) (fun _ ↦ False) b.S σ program bl m := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  have hblive : ∀ c ∈ bl, c ∈ σ.live := hpre.2.2.2.1
  -- in the walk also each state that the run does not come to
  refine (untie (G := fun _ ↦ False) (.refl _) ?_).mono fun _ h ↦ h.1.resolve_left id
  refine Eventually.bind (cpu_prove_shared_mid_at (G := LateResult (lateCallees e ks) x program e ks) (Z := callMine b.S m) (Stp := Stp) (XR := pagedRepr Block) (XR' := pageRepr Block) (V := (publishVocab tb off σ m m.dmem).topoIf tp) (C := lateCallees e ks)
    (Stp' := fun _ _ _ st ↦ ((AtBuildStartFrom b tb cd ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ st ∧ ¬ LateResult (lateCallees e ks) x program e ks) ∨
        ∃ d, Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st) ∨
      ¬ Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ st)
    hp h.rate hpre ⟨ExecVocab.topoIf_entry (tabled_start h.shared.1) hT, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun _ ↦ rfl)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (lateCallees_runs e ks x) hone hSo)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ ?_) hmc hS) fun st hst ↦ ?_
  · obtain ⟨C, hC, -⟩ := callees_one (withPages e P) ks
    obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hnew : ∀ c ∈ bl, c ∉ ebl ++ kbl := fun c hc ↦ (g7 c ⟨hblive c hc, hin.1 c hc⟩).2.2.1
    have hbyte : ∀ {q}, callMine b.S m q → HeapByte (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    have hE : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl
        (withPages e P) ks ebl kbl x.rho mx := by
      refine ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩, ⟨ready_since (ExecVocab.topoIf_base g2.1.1).1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩
      · rcases hq with hq | ⟨o, ho, hq⟩
        · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl
          · exact .inr ⟨(reg m .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
          · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
          · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inr ⟨(reg m .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
        · exact .inr ⟨(reg m .r8, 48), by simp, by rwa [g6.r8] at hq⟩
    obtain ⟨cold, T, pool, wp, sc, hrun⟩ := execution_late_error_causes hLc (Bs := OwnBlocks σ (Hm m.dmem)) K L E B (hX P hP C hC) A (hC _ _ _) hE
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩ g7
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf cd from K.main.label (j := 0) rfl]
    by_cases hr : Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨mx, Host.addrOf cd⟩
    swap
    · exact .done _ (.inr (.inr hr))
    refine hrun.mono fun st hst ↦ ?_
    have hE1 := hE.1
    have e1 : b.S - 1024 = execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8 := by
      have : ProverX64V3Clmul.Shim.ProveExec.hF.P = 2936 := rfl
      show b.S - 1024 = b.S - 3968 + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8
      omega
    rw [e1] at hE1
    have hfit : FitsLayout (lateCallees e ks) program (withPages e P) mx := lateCallees_fits hE1
    rcases hst with ⟨hpc, d, σ', hA, hd, h1⟩ | ⟨k1, k2, err, σ', F, rbl, hL, -⟩ | ⟨d, hA, hd, hs⟩
    · exact .inr (.inl (.inl ⟨⟨hpc, mx, σ1, cold, T, pool, wp, sc, d, σ', hr, hd, hA, h1⟩, no_result_at118 h1 hE1⟩))
    · have hres : LateResult (lateCallees e ks) x program e ks := hL.late.result hfit x ks
      exact .inl ⟨k1, k2, hL.shared g2 (fun c hc ↦ g3 c (by rw [List.append_assoc]; exact List.mem_append_right _ hc)) (fun h ↦ h) (hL.late.model hfit x.prog x.input ks x.rho), hres⟩
    · exact .inr (.inl (.inr ⟨d, hr.trans hd, hs⟩))
  · rcases hst with hst | ⟨_, _, _, -, -, hst⟩
    · exact .done _ (.inr (.inr (.inr (.inr hst))))
    · exact hst.mono fun _ h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inr (h.elim .inl fun h ↦ .inr (.inr (.inl h)))) fun h ↦ .inl (.inr h)

/-- **`publish_late_error_causes` for an entry that may have `TOPOLOGY` set** (`hT`), from the contract of `execute_once` for such calls. For `tp = true` this is a premise on the state at the entry; no caller is shown to meet it. -/
theorem publish_late_error_from {tp : Bool} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m) (hT : tp = true → ∃ T, TopologyAt T m.dmem)
    (hone : ExecuteOnceSharedIn Stp ((publishVocab tb off σ m m.dmem).topoIf tp) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : ∀ P, e.mem.pages ≤ P → ∀ C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) →
      RunsProgAt C x program img steps) :
    Eventually (step1 Host.exe) (fun st ↦ (AtBuildStartFrom b tb cd ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ st ∧ ¬ LateResult (lateCallees e ks) x program e ks) ∨ CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program e ks m st ∨
        (∃ d, Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  (publish_late_error_topoed hLc K L E B hp hpw A h hT hone hmc hSo hX).mono fun _ ↦ Or.imp_right (Or.imp_left fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c.weaken And.left, d⟩)

/-- **`publish_late_error` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem publish_late_error_causes {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : ∀ P, e.mem.pages ≤ P → ∀ C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) →
      RunsProgAt C x program img steps) :
    Eventually (step1 Host.exe) (fun st ↦ (AtBuildStartFrom b tb cd ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ st ∧ ¬ LateResult (lateCallees e ks) x program e ks) ∨ CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e ks m st ∨
        (∃ d, Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  publish_late_error_from (tp := false) hLc K L E B hp hpw A h nofun hone hmc hSo hX

/-- **From `cpu::prove`'s entry `m` to the build's start, or to `cpu::prove`'s return with an input error.** `hX`: the run is that of the program. -/
theorem publish_late_error (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : ∀ P, e.mem.pages ≤ P → ∀ C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) →
      RunsProgAt C x program img steps) :
    Eventually (step1 Host.exe) (fun st ↦ (AtBuildStart b tb cd st ∧ ¬ LateResult (lateCallees e ks) x program e ks) ∨ CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e ks m st ∨
        (∃ d, Runs Host.exe ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopIn b.rt (execStack b) cd d st) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  (publish_late_error_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hp hpw A h hone hmc hSo hX).mono fun _ ↦ (Or.imp_left fun h ↦ ⟨h.1.start, h.2⟩)

end

#guard_axioms publish_late_error
#guard_axioms publish_late_error_causes

end ProverAsm.Contract.Prove.Handoff
