module

public import ProverAsm.Contract.Prove.Handoff.LateUnwritten
public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Runtime.X64.Leg
public import ProverAsm.Contract.Prove.PublishBuild
import ProverAsm.Contract.Prove.PublishSharedBack
public import ProverAsm.Contract.Prove.TopoIf
import ProverAsm.Heavy

/-!
# `cpu::prove` to `prove_execution`'s entry, and its return with an input error, by named places (x86-64)

- **`publish_to_entry_back`**: from `cpu::prove`'s entry to 23 with the run (`AtPublished`), or a stop of `execute_once`'s contract; from 23 to `prove_execution`'s entry. There it is known that each return of `prove_execution` with an input error (`LateError`) goes on to `cpu::prove`'s return with it (`CpuLateReturn`);
- **`execution_range_error`**: from `prove_execution`'s error exit at 112 to its return with that error;
- `stack_at69`, `fits_of_start`: at 69 the layout's stack is that of the run's counts; at 118 it is not too large.

With `execution_unwritten` these give the two input errors in the order of their returns.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run headPre_of range_exit ErrPost all_sub)

public section

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off Sw Sp So cd k k' : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}

/-- **`publish_to_entry_back` for an entry that may have `TOPOLOGY` set** (`hT`), from the contract of `execute_once` for such calls. For `tp = true` this is a premise on the state at the entry; no caller is shown to meet it. -/
theorem publish_to_entry_back_from [ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {tp : Bool} {tr tr' : MachineState → (MachineState → Prop) → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (K : RunCode cd)
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} (hN : ∀ {P}, N e P → e.mem.pages ≤ P)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m) (hT : tp = true → ∃ T, TopologyAt T m.dmem)
    (hone : ExecuteOnceSharedIn Stp ((publishVocab tb off σ m m.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry)
    (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec)
    (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun)
    (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hmc : MemcpySpec rt (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P ebl kbl σO HO, N e P ∧ AtPublished k b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
        Eventually tr' (fun q ↦ ∃ mx σ1 H1, q = ⟨mx, Host.addrOf cd⟩ ∧ ExecutionArgs m mx ∧
          SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl (withPages e P) ks ebl kbl x.rho mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx ∧ ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (b.S - 1024) x program bl (withPages e P) ks ebl kbl x.rho σ1 H1 mx ∧
          BlocksAt (OwnBlocks σ (Hm m.dmem)) m (b.S - 1024) σ1 H1 (ebl ++ kbl) mx ∧
          ∀ u, LateError (OwnBlocks σ (Hm m.dmem)) m b.rt (b.S - 1024) σ1 H1 (withPages e P) ebl kbl mx u →
            Eventually (step1 Host.exe) (CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program e ks m) u) st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have hsh := A.shared
  have b1 := B.build
  have hS : b.S - 1024 + 1024 ≤ b.S := by omega
  have hthr : ThreadsStep b.σ₀ σ b.m0 m := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (ProverAsm.Model.End.Repr.callRepr.only (· = program)) b.rt b.S σ x program bl x.rho m := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (Hm m.dmem) (fun _ ↦ False) b.S σ program bl m := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine Eventually.monoR (cpu_prove_shared_mid_back (Z := callMine b.S m) (Stp := Stp) (XR := pagedReprOf Block N) (XR' := pageReprOf Block N) (V := (publishVocab tb off σ m m.dmem).topoIf tp) (C := lateCallees e ks)
    (Stp' := fun P ebl kbl q ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ mx σ1 H1, q = ⟨mx, Host.addrOf cd⟩ ∧ ExecutionArgs m mx ∧
          SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl (withPages e P) ks ebl kbl x.rho mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx ∧ ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (b.S - 1024) x program bl (withPages e P) ks ebl kbl x.rho σ1 H1 mx ∧
          BlocksAt (OwnBlocks σ (Hm m.dmem)) m (b.S - 1024) σ1 H1 (ebl ++ kbl) mx ∧
          ∀ u, LateError (OwnBlocks σ (Hm m.dmem)) m b.rt (b.S - 1024) σ1 H1 (withPages e P) ebl kbl mx u →
            Eventually (step1 Host.exe) (CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program e ks m) u)
    hp h.rate hpre ⟨ExecVocab.topoIf_entry (tabled_start h.shared.1) hT, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun _ ↦ rfl)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) hW0 hcall hW1 hW2 hW3 hcall' (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (lateCallees_runs e ks x) hone hSo)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 g8 ↦ .done _ fun hnew ↦ ?_) hmc hS) fun st hst ↦ hst.imp_right fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ ?_
  swap
  · obtain ⟨⟨σO, HO, g4⟩, hP, hnew⟩ := h.published_of hS { g1 with call := g1.call.imp fun _ ⟨h1, σ, H, σ', H', R⟩ ↦ ⟨h1, σ, H, σ', H', R.base⟩ } g2
    exact ⟨P, ebl, kbl, σO, HO, hP, g4, Eventually.monoR g3 fun _ hx ↦ hx hnew⟩
  · obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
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
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf cd from K.main.label (j := 0) rfl]
    refine ⟨mx, σ1, H1, rfl, g6, hE, ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, h.entry (P := P) hS ⟨⟨f1, f2, f3, ⟨hN hP, f4⟩, f5⟩, f6⟩ ⟨⟨ExecVocab.topoIf_base g2.1.1, g2.1.2⟩, g2.2⟩ g3 g4 g6 hnew hpl hml hrl, g7, fun z hz ↦ ?_⟩
    obtain ⟨k1, k2, err, σ', F, rbl, hL, _⟩ := hz
    have hfit : FitsLayout (lateCallees e ks) program (withPages e P) mx := by
      have hE1 := hE.1
      have e1 : b.S - 1024 = execStack b + hF.P + 8 := by
        have : hF.P = 2936 := rfl
        show b.S - 1024 = b.S - 3968 + hF.P + 8
        omega
      rw [e1] at hE1
      exact lateCallees_fits hE1
    exact (g8 z k1 k2 (hL.shared g2 (fun c hc ↦ g3 c (by rw [List.append_assoc]; exact List.mem_append_right _ hc)) (fun h ↦ h) (hL.late.model hfit x.prog x.input ks x.rho))).mono
      fun _ ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3, hL.late.result hfit x ks⟩

/-- **From `cpu::prove`'s entry `m` to 23, and from there to `prove_execution`'s entry**, for the run `e` that `execute_once` gives (`hone`), with or without an unconstrained read. `N`: the page counts of the contract, each at least `e`'s (`hN`). `tr`, `tr'`: the
step relations before 23 and after it, with the function's walks and its calls. The last clause: from each return of `prove_execution` with an input error the machine comes to `cpu::prove`'s return with it. -/
theorem publish_to_entry_back [ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {tr tr' : MachineState → (MachineState → Prop) → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (K : RunCode cd)
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} (hN : ∀ {P}, N e P → e.mem.pages ≤ P)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun e ks) (pagedReprOf Block N) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry)
    (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec)
    (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun)
    (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hmc : MemcpySpec rt (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P ebl kbl σO HO, N e P ∧ AtPublished k b.rt (publishVocab tb off σ m m.dmem) bl (withPages e P) ks ebl kbl m σO HO st ∧
        Eventually tr' (fun q ↦ ∃ mx σ1 H1, q = ⟨mx, Host.addrOf cd⟩ ∧ ExecutionArgs m mx ∧
          SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl (withPages e P) ks ebl kbl x.rho mx ∧
          ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx ∧ ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (b.S - 1024) x program bl (withPages e P) ks ebl kbl x.rho σ1 H1 mx ∧
          BlocksAt (OwnBlocks σ (Hm m.dmem)) m (b.S - 1024) σ1 H1 (ebl ++ kbl) mx ∧
          ∀ u, LateError (OwnBlocks σ (Hm m.dmem)) m b.rt (b.S - 1024) σ1 H1 (withPages e P) ebl kbl mx u →
            Eventually (step1 Host.exe) (CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e ks m) u) st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  publish_to_entry_back_from (tp := false) K B hp hpw hN A h nofun hone hW0 hcall hW1 hW2 hW3 hcall' hmc hSo hpl hml hrl

/-- **From `prove_execution`'s error exit `s` at 112 to its return with that error.** `d`: the state at 69 in the call from `mx`. `hu`: the run `e` has no unconstrained read. -/
theorem execution_range_error [ProverAsm.Model.End.Repr.CallShape] {Bs : HeapBlock → Prop} {cell : BitVec 64} (K : RunCode cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {m mx d : MachineData} {σ1 : RtState} {H : BitVec 64 → Prop} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ebl kbl : List HeapBlock} {s : MachineState}
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hu : e.unconstrainedReads = []) (hA : At69 mx d) (hL : LayoutOfFragPre b.rt (execStack b + 8) σ1 proveLayoutOfLoc d)
    (hpc : s.pc = Host.addrOf (cd + 112)) (hE : LayoutOfFragErr b.rt (execStack b + 8) σ1 proveLayoutOfLoc d s.data) :
    Eventually (step1 Host.exe) (LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx) s := by
  have h1 := B.build
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  rw [hS] at hpre hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨_, hp2⟩ := K.dropTrace
  obtain ⟨_, hp3⟩ := K.dropLayout
  obtain ⟨_, hp4⟩ := K.dropCoords
  obtain ⟨a, Bf, hH, hlen, hin⟩ := headPre_of (headRepr_run Block) hpre
  have hF : ∀ c ∈ a.all Bf mx.dmem (reg mx .rdx), c ∈ ebl ++ kbl := fun c hc ↦ (hin c).mp ((all_sub a Bf mx.dmem _).subset hc)
  -- what the exit leaves
  have left : ∀ {st' : MachineState} {σ' : RtState} {rbl : List HeapBlock} {err : _}, st'.pc = retOf mx → rspOf st'.data = rspOf mx + 8#64 → IsLateError e mx err →
      ProverAsm.Model.End.ResultAt (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.pc)
        (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.fault) (fieldOf st'.data.dmem (reg mx .rdi)) st'.data.dmem (.error err) rbl →
      rbl.Nodup → (∀ c ∈ rbl, 0 < c.2 ∧ c ∈ σ'.live ∧ c ∈ ebl ++ kbl ∧ c ∉ a.all Bf mx.dmem (reg mx .rdx)) →
      (e.unconstrainedReads ≠ [] → ∀ c ∈ ebl ++ kbl, c ∈ a.all Bf mx.dmem (reg mx .rdx) ∨ c ∈ rbl) →
      ErrPost b.rt (execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ1 σ' (a.all Bf mx.dmem (reg mx .rdx)) mx st'.data →
      LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx st' := fun {st' σ' rbl err} k1 k2 k3 k4 k5 k6 k7 hE ↦ by
    rw [hS]
    refine ⟨k1, k2, err, σ', _, rbl, ⟨k3, k4, hE, hF, k5, k6, k7⟩, fun c hc ↦ ?_⟩
    obtain ⟨j1, j2, j3, j4⟩ := hkb c hc
    have hnF : c ∉ a.all Bf mx.dmem (reg mx .rdx) := fun hx ↦ j3 (hF c hx)
    refine ⟨hE.keeps c j1 hnF, j2, fun q hq hnr ↦ (hE.post.2.2.2.1 q fun hx ↦ ?_).trans (j4 q hq).2⟩
    have hla := hpre.1.1.2.2.1
    rcases hx with hx | hx | (hx | ⟨f, hf, hx⟩) | hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 c j1 i hi hx
    · exact (j4 _ hq).1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hnr hx
    · exact hnF (liveApart_eq hla j1 (hpre.1.2.2.2.2.2.1 f (by
        rw [List.append_assoc]
        exact List.mem_append_right _ (hF f hf))) hq hx ▸ hf)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact isNone_not_some hx ((hla.2.2 c j1).1 i hi)
  have h0 : a.urLen = 0 := hlen.trans (List.length_eq_zero_iff.mpr hu)
  obtain ⟨_, _, -, -, -, -, -, -, -, -, hlt, -⟩ := id hE
  exact (range_exit K.main hp2 hp3 hp4 (by omega) hlib.2.2.2.2.2.2.2.2.1 hH hA hL h0 hE hpc).mono fun u ⟨k1, k2, σ2, k3, k4, _⟩ ↦
    left (rbl := []) k1 k2 (.inr ⟨hu, d, hA, hlt, rfl⟩) ⟨k4, rfl⟩ List.nodup_nil (fun _ hc ↦ absurd hc List.not_mem_nil) (fun hx ↦ absurd hu hx) k3

/-- **At 69 the layout's stack is that of the run's counts**: `layout_of` reads the program's length, the memory's length and the six tables' row counts. -/
theorem stack_at69 [ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {V : ExecVocab} {Sl : Nat} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    {m d : MachineData} {σL : RtState} {HL : BitVec 64 → Prop} (h : AtLayoutCall rt V Sl program bl e ks ebl kbl m σL HL d) :
    proveLayoutOfLoc.layoutRs d = ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2 e.mem.len.log2 (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0) := by
  have hrows : proveLayoutOfLoc.rows d = Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0 :=
    Vector.ext fun i hi ↦ by rw [Vector.getElem_ofFn]; exact h.rows ⟨i, hi⟩
  unfold LayoutOfLoc.layoutRs
  rw [h.progLen, h.memLen, hrows]

/-- **At 118 the stack is not too large**, for the counts at 69. -/
theorem fits_of_start [ProverAsm.Model.End.Repr.CallShape] {rt : Runtime} {S ρ : Nat} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    {m d n : MachineData} {σ σL σB : RtState} {HL : BitVec 64 → Prop} {a : BuildArgs} (h : EntryImage.AtBuildStart rt tb off S program bl e ks ebl kbl ρ σ m σL d σB HL a n) :
    (proveLayoutOfLoc.layoutRs d).shape.mu ≤ LeanVM.Parameters.Whir.maxLogStack := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, hmu⟩ := h.layout
  exact hmu

end

end ProverAsm.Contract.Prove.Handoff

#guard_axioms ProverAsm.Contract.Prove.Handoff.publish_to_entry_back
#guard_axioms ProverAsm.Contract.Prove.Handoff.execution_range_error
