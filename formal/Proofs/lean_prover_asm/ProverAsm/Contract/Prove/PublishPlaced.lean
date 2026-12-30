module

public import ProverAsm.Contract.Prove.PublishBuild
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Contract.Prove.SharedBase
import ProverAsm.Contract.Prove.CallerPlaces
import ProverAsm.Contract.Prove.PublishToExecution
import ProverAsm.Heavy

/-!
# The publication in the call of Prove, with no contract of `layout_of` as a premise (x86-64)

- `publish_to_entry`: from `cpu::prove`'s entry to 23, and from there to `prove_execution`'s entry, with both forms of what holds there (`SharedEntry`, `ExecEntry`);
- `entry_to_build_to`: from 69 of that call to the build's start at 118, the range error at 112, or a failed allocation inside this call of `layout_of`;
- **`publish_placed`**: the two as one run. The contracts of `layout_of` and of its stretch come from the placed code and the linked sections.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open ProverX64V3Clmul.Shim (CpuProvePreGot cpuProveLabel)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

public section

variable [Host] {Block : Type} {tb : BitVec 64} {off Sc So : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **`publish_to_entry` for any step relations**: `tr` before 23 and `tr'` after it, with the function's walks and its calls; `tc` for the callees' contracts. -/
theorem publish_to_entry_by [CallShape] {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {S ρ k : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop}
    (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0)
    (hex : ∀ C : Callees (EntryTypes RunTrace Block), (∀ p, OnceRuns C (oneRun e ks) x p) → ExecuteWithSharedBy tc Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) C (pagedReprOf Block N) rt Sc x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hmc : ProverX64V3Clmul.Shim.CpuProve.MemcpyBy tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
        Eventually tr' (fun st' ↦ ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧
          ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) st)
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
  refine Eventually.monoR (cpu_prove_shared_mid_on (Z := callMine S m0) (Stp := Stp) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st' ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧
          ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx)
    hp h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC0 p _ _)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) hW0 hcall hW1 hW2 hW3 hcall' (hex C0 (hrun x))
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 _ ↦ .done _ fun hnew ↦ ?_) hmc hS) fun st hst ↦ ?_
  · obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨mx, σ1, H1, rfl, g6, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, h.entry (P := P) hS ⟨⟨f1, f2, f3, ⟨hN hP, f4⟩, f5⟩, f6⟩ g2 g3 g4 g6 hnew hpl hml hrl⟩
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
    · exact .inl hst
    · obtain ⟨⟨σ1, H1, g4⟩, hP, hnew⟩ := h.published_of hS g1 g2
      exact .inr ⟨P, ebl, kbl, σ1, H1, hP, g4, Eventually.monoR g3 fun _ hx ↦ hx hnew⟩

/-- **`publish_to_entry` for any step relations**: `tr` before 23 and `tr'` after it, with the function's walks and its calls. -/
theorem publish_to_entry_leg [CallShape] {tr tr' : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {S ρ k kx : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop}
    (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx) (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0)
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry) (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun) (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
        Eventually tr' (fun st' ↦ ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧
          ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  publish_to_entry_by hN hp h hsh (fun _ hr ↦ ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpx hr once hSo) hW0 hcall hW1 hW2 hW3 hcall' hpl hml hrl hmc hS

/-- **From `cpu::prove`'s entry to 23, and from there to `prove_execution`'s entry**, for the page counts that `N` allows, each at least `e`'s (`hN`). `once` is `execute_once`'s contract in this
call. -/
theorem publish_to_entry [CallShape] {rt : Runtime} {S ρ k kx : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop}
    (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx) (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0)
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
        Eventually (step1 Host.exe) (fun st' ↦ ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          SharedEntry (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ1 H1 x program bl (withPages e P) ks ebl kbl ρ mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) mx ∧
          ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  publish_to_entry_leg hN hp hpx h hsh once (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) callsIn_exe hpl hml hrl hmc hSo hS

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {ke Sr : Nat} {Hm : DataMem → BitVec 64 → Prop} {σ σL : RtState} {HL : BitVec 64 → Prop} {m mx d : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`entry_to_build_to` for any step relation** `tr` with the stretch's two walks and its one call. -/
theorem entry_to_build_leg [CallShape] {tc tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} (hW : ProverAsm.Layout.X64.Frag.PowLens d → WalksAt tr (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) Stp)  (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hb : execStack b + hF.P + 8 = b.S - 1024) (h1024 : 1024 ≤ b.S) (hpow : e.mem.len = 2 ^ e.mem.len.log2)
    (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2) (ha : ExecutionArgs m mx)
    (he : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σL HL x program bl e ks ebl kbl
      x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx)
    (E : ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (execStack b + hF.P + 8) x program bl e ks ebl kbl x.rho σL HL mx) (hn : (ebl ++ kbl).Nodup) (hu : e.unconstrainedReads = []) (hA : At69 mx d)
    (hlo : ∀ r, ReturnsBy tc Stp (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually tr (fun next ↦
      (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl e ks ebl kbl x.rho σ m σL d σB HL a next.data) ∨
      (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc d next.data) ∨ Stp next)
      ⟨d, Host.addrOf (ke + 69)⟩ := by
  have hP : hF.P = 2936 := rfl
  have hL := E.layoutPre
  obtain ⟨-, hM, -, -⟩ := he.caller A.pre hc (by omega) (by omega) A.places ⟨hL.progLe, hL.memLe, hL.rowsLe⟩
  have ht := he.topology hc.known
  rw [← hb] at he
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, -⟩ := pool_shared he A.shared.image A.shared.writes A.shared.hole hpath ht
  have L := E.layoutCall ha hA hn
  have hpw : ProverAsm.Layout.X64.Frag.PowLens d := ⟨by rw [L.progLen]; exact hlen, by rw [L.memLen]; exact hpow⟩
  refine Eventually.monoR (front_cut_leg (hW hpw) hW' hcall W hT hpre.1.1.1.2.2.1 hpe (headRepr_run Block) hpre hL hM hu hA hpw hlo) fun next ↦
    Or.imp (fun ⟨hpc, σB, h⟩ ↦ ?_) (Or.imp_left fun ⟨hpc, σ', h, _⟩ ↦ ⟨hpc, σ', h⟩)
  obtain ⟨a, B⟩ := E.buildStart ha hA hn hu h.layout
  exact ⟨hpc, σB, a, B⟩

/-- **From 69 to the build's start** in the call of `prove_execution` from `mx`: 118 with the arguments of the run (`AtBuildStart`), 112 with the range error, or a stop of `layout_of` in `Stp`, for any set `Stp` with its contract at this
call. `hpow`, `hlen`: the memory's and the program's lengths are powers of two. -/
theorem entry_to_build_to [CallShape] {Stp : MachineState → Prop} (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hb : execStack b + hF.P + 8 = b.S - 1024) (h1024 : 1024 ≤ b.S) (hpow : e.mem.len = 2 ^ e.mem.len.log2)
    (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2) (ha : ExecutionArgs m mx)
    (he : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σL HL x program bl e ks ebl kbl
      x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx)
    (E : ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (execStack b + hF.P + 8) x program bl e ks ebl kbl x.rho σL HL mx) (hn : (ebl ++ kbl).Nodup) (hu : e.unconstrainedReads = []) (hA : At69 mx d)
    (hlo : ∀ r, ProverX64V3Clmul.DispKit.CallOrStop Stp (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually (step1 Host.exe) (fun next ↦
      (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl e ks ebl kbl x.rho σ m σL d σB HL a next.data) ∨
      (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc d next.data) ∨ Stp next)
      ⟨d, Host.addrOf (ke + 69)⟩ :=
  entry_to_build_leg (fun _ ↦ walks_exe hpe) (walks_exe hpe) callsIn_exe hpe hpath A hb h1024 hpow hlen ha he hc E hn hu hA hlo

/-- **`publish_placed_to` for any step relations**: `tr` before 23, `tr'` from there to 69, and `tr₃ d` from the state `d` at 69, with the functions' walks and their calls; `tc` and `tc₃` for the callees' contracts. -/
theorem publish_placed_by [CallShape] {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {tc₃ tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop} {Ly : MachineData → MachineState → Prop} {kp : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hex : ∀ C : Callees (EntryTypes RunTrace Block), (∀ p, OnceRuns C (oneRun e ks) x p) → ExecuteWithSharedBy tc Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) C (pagedReprOf Block N) b.rt (b.S - 1024) x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
(hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) fun _ ↦ False)
    (hhead : ∀ {rt S σ a B mx}, ProverX64V3Clmul.Shim.ProveExec.HeadPre rt S σ a B mx → a.urLen = 0 → Eventually tr' (fun st ↦ st.pc = Host.addrOf (ke + 69) ∧ At69 mx st.data) ⟨mx, Host.addrOf ke⟩)
    (hW : ∀ d, ProverAsm.Layout.X64.Frag.PowLens d → WalksAt (tr₃ d) (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : ∀ d, Walks (tr₃ d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall₃ : ∀ d, CallsBy (tc₃ d) (tr₃ d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) (Ly d))
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hpow : e.mem.len = 2 ^ e.mem.len.log2) (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2)
    (hmc : ProverX64V3Clmul.Shim.CpuProve.MemcpyBy tc (b.S - 1024)) (hS : 3968 ≤ b.S)
    (hlo : ∀ d r, ReturnsBy (tc₃ d) (Ly d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P, N e P ∧ ∃ ebl kbl σO HO,
      AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
      (e.unconstrainedReads = [] → Eventually tr' (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
        AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages e P) ks ebl kbl m σL HL st'.data ∧
        Eventually (tr₃ st'.data) (fun next ↦
          (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl (withPages e P) ks ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
          (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ Ly st'.data next) st') st))
      ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have hP : hF.P = 2936 := rfl
  have hb : execStack b + hF.P + 8 = b.S - 1024 := by
    show b.S - 3968 + hF.P + 8 = _
    omega
  refine Eventually.monoR (publish_to_entry_by hN hp hs A.shared hex hW0 hcall hW1 hW2 hW3 hcall' hpl hml hrl hmc (by omega)) fun st ↦ Or.imp_right fun ⟨P, ebl, kbl, σO, HO, hNP, h23, hev⟩ ↦
    ⟨P, hNP, ebl, kbl, σO, HO, h23, fun hu ↦ Eventually.bindR hev fun st' ⟨mx, σL, HL, hst, ha, he, hc, E0⟩ ↦ ?_⟩
  subst hst
  have E := E0.mono (Nat.le_of_eq hb)
  obtain ⟨_, _, hh, hur, -⟩ := headPre_of (headRepr_run Block) E.pre
  rw [show Kraken.label! proveExecutionLabel = Host.addrOf ke from hpe.label (j := 0) rfl]
  refine Eventually.monoR (hhead hh (hur.trans (congrArg List.length hu))) fun st' ⟨hpc, hA⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st'
  obtain rfl : pc = _ := hpc
  exact ⟨rfl, σL, HL, E.layoutCall ha hA h23.nodup, entry_to_build_leg (hW d) (hW' d) (hcall₃ d) hpe hpath A hb (by omega) hpow hlen ha he hc E h23.nodup hu hA (hlo d)⟩

/-- **`publish_placed_to` for any step relations**: `tr` before 23, `tr'` from there to 69, and `tr₃ d` from the state `d` at 69, with the functions' walks and their calls. -/
theorem publish_placed_leg [CallShape] {tr tr' : MachineState → (MachineState → Prop) → Prop} {tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop} {Ly : MachineData → MachineState → Prop} {kp kx : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) b.rt So x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
(hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry) (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun) (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) fun _ ↦ False)
    (hhead : ∀ {rt S σ a B mx}, ProverX64V3Clmul.Shim.ProveExec.HeadPre rt S σ a B mx → a.urLen = 0 → Eventually tr' (fun st ↦ st.pc = Host.addrOf (ke + 69) ∧ At69 mx st.data) ⟨mx, Host.addrOf ke⟩)
    (hW : ∀ d, ProverAsm.Layout.X64.Frag.PowLens d → WalksAt (tr₃ d) (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : ∀ d, Walks (tr₃ d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall₃ : ∀ d, CallsIn (tr₃ d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) (Ly d))
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hpow : e.mem.len = 2 ^ e.mem.len.log2) (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : So + 672 ≤ b.S - 1024) (hS : 3968 ≤ b.S)
    (hlo : ∀ d r, ProverX64V3Clmul.DispKit.CallOrStop (Ly d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P, N e P ∧ ∃ ebl kbl σO HO,
      AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
      (e.unconstrainedReads = [] → Eventually tr' (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
        AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages e P) ks ebl kbl m σL HL st'.data ∧
        Eventually (tr₃ st'.data) (fun next ↦
          (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl (withPages e P) ks ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
          (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ Ly st'.data next) st') st))
      ⟨m, Kraken.label! cpuProveLabel⟩ :=
  publish_placed_by (tc₃ := fun _ ↦ step1 Host.exe) hN hp hpe hpath A hs (fun _ hr ↦ ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpx hr once hSo) hW0 hcall hW1 hW2 hW3 hcall' hhead hW hW' hcall₃ hpl hml hrl hpow hlen hmc hS hlo

/-- **The publication in the call of Prove**, with the stops `Ly d` of `layout_of` at its call from the state `d` at 69: `cpu::prove`'s entry to 23 with the run in `P` pages, for a `P` that `N` allows; from there, if each read of the run was written, to 69; and from
there to the build's start at 118, to the range error at 112, or to such a stop. `once` is `execute_once`'s contract in this call. -/
theorem publish_placed_to [CallShape] {Ly : MachineData → MachineState → Prop} {kp kx : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) b.rt So x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hpow : e.mem.len = 2 ^ e.mem.len.log2) (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2)
    (hdk : NativeRustcX64.DfKept) (hmc : MemcpySpec (b.S - 1024)) (hSo : So + 672 ≤ b.S - 1024) (hS : 3968 ≤ b.S)
    (hlo : ∀ d r, ProverX64V3Clmul.DispKit.CallOrStop (Ly d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P, N e P ∧ ∃ ebl kbl σO HO,
      AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
      (e.unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
        AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages e P) ks ebl kbl m σL HL st'.data ∧
        Eventually (step1 Host.exe) (fun next ↦
          (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl (withPages e P) ks ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
          (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ Ly st'.data next) st') st))
      ⟨m, Kraken.label! cpuProveLabel⟩ :=
  publish_placed_leg (tr₃ := fun _ ↦ step1 Host.exe) hN hp hpx hpe hpath A hs once (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) callsIn_exe (fun h hu ↦ ProverX64V3Clmul.Shim.ProveExec.head_ok hpe hdk h hu)
    (fun _ _ ↦ walks_exe hpe) (fun _ ↦ walks_exe hpe) (fun _ ↦ callsIn_exe) hpl hml hrl hpow hlen hmc hSo hS hlo

/-- **The publication in the call of Prove**: `cpu::prove`'s entry to 23 with the run in `P` pages, for a `P` that `N` allows; from there, if each read of the run was written, to 69; and from there to
the build's start at 118, to the range error at 112, or to a failed allocation inside this call of `layout_of`. `once` is `execute_once`'s contract in this call. -/
theorem publish_placed [CallShape] {kp kx : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0) (D : LayoutCall b.rt (execStack b) Sr szs secs sp sq sv)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (once : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) b.rt So x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hpow : e.mem.len = 2 ^ e.mem.len.log2) (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2)
    (hdk : NativeRustcX64.DfKept) (hmc : MemcpySpec (b.S - 1024)) (hSo : So + 672 ≤ b.S - 1024) (hS : 3968 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P, N e P ∧ ∃ ebl kbl σO HO,
      AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
      (e.unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
        AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages e P) ks ebl kbl m σL HL st'.data ∧
        Eventually (step1 Host.exe) (fun next ↦
          (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart b.rt tb off (execStack b) program bl (withPages e P) ks ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
          (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ LayoutStopAlloc b.rt (execStack b) ke st'.data next) st') st))
      ⟨m, Kraken.label! cpuProveLabel⟩ :=
  (publish_placed_to hN hp hpx hpe hpath A hs once hpl hml hrl hpow hlen hdk hmc hSo hS fun d r ↦ layoutAlloc_ends D d r).mono fun _ ↦ Or.imp_right fun ⟨P, h1, ebl, kbl, σO, HO, h2, h3⟩ ↦
    ⟨P, h1, ebl, kbl, σO, HO, h2, fun hu ↦ (h3 hu).mono fun st' ⟨h4, σL, HL, h5, h6⟩ ↦ ⟨h4, σL, HL, h5, by
      obtain ⟨d, pc⟩ := st'
      obtain rfl : pc = _ := h4
      exact (ProverX64V3Clmul.DispKit.eventually_tied (h6.mono fun _ h ↦ or_assoc.mpr h)).mono fun _ h ↦ or_assoc.mp h⟩⟩

end

end

#guard_axioms publish_to_entry
#guard_axioms entry_to_build_to
#guard_axioms publish_placed_to
#guard_axioms publish_placed

end ProverAsm.Contract.Prove.EntryImage
