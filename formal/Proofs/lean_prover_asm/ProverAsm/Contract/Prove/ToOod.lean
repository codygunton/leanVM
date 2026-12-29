module

public import ProverAsm.Contract.Prove.BuildEntry
public import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry to the end of `ood_sample` (3748)

The two links of `FrontLinks` are theorems (`hargs_of_run`, `at2656_of_build`), so the run needs only the build's
contract, the runtime's, and facts on the image, the pool and the caller.

- `prove_execution_to_ood_warm`: from a warm state, for a run of the executor.
- `prove_execution_to_ood_shared`: from the entry in `cpu::prove`'s run, whether or not `execute_with` dispatched.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open ProverAsm.Commit.X64.Keep (commitCode jobStack commitStack)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre headRepr_run)
open LeanVM LeanVM.Prover

@[expose] public section

section
variable [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {σ₀ : RtState} {m₀ : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {mx : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` from its entry to the end of `ood_sample` (3748), from a warm state `m₀`.** The pool, `TOPOLOGY`
and `TABLES` are ready at `m₀` (`WarmBase`), and nothing dispatched since (`h`). `prove_execution_to_ood_shared` gives
both at `prove_execution`'s entry. The first call of a process has no theorem.

The premises that no theorem of the package gives: on the warm state, `W`, `hP0`, `hT` and `hb`; on the caller, `hL`,
`hM`, `hC` and `hrun`; `hbuild`, the build's contract with `HoleKept`; on the linked file, `hc`, `hbl` and `hw`; and the
contracts of the runtime. -/
theorem prove_execution_to_ood_warm (hP : CodePlaced commitCode)
    (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hP0 : PoolPlaced σ₀ T pool wp cell sc m₀.dmem)
    (hT : GPowTablesAt σ₀ m₀.dmem) (hb : TablesBuilt m₀.dmem) (hla : LiveApart σ₀ m₀.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl S0 Sw : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (hbuild : BuildStage rt (S + 8) T k pool wp cell tb sc)
    (hc : CommitLink) (hbl : BuildLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) shimRepr (runRepr Block) rt (S + hF.P + 8) σ x
      program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnown e program ks) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ AtOod rt (S + 8) T pool wp cell sc
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨-, -, hprog, -, -, -, -, hpi, hρ, h1, h4, hobj⟩ := h.1.1
  refine prove_execution_to_ood (C := C) hP W hT hla hp hp2 hdk hSf hfree hlo (headRepr_run Block) hbuild
    ⟨hargs_of_run W hP0 hla hT hb hbl h hL hC hrun, fun d σ1 m1 a σ2 lines' m2 h1' hk hB hE hH hh ↦
      at2656_of_build (by omega) W.image W.tbs hc hw h1' hk hB.1 hE hH hh hprog hpi
        (fun r hr ↦ ⟨(hM r hr).1, ?_⟩) (hρ ▸ ⟨h1, h4⟩)⟩ hR hSw hS hbc h hL hM
  simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hn := (hobj (reg mx .rsi, 216) (by simp)).2.1
    unfold NoWrap at hn ⊢
    dsimp only at hn ⊢
    rw [ProverAsm.Statement.Commit.off, num_add (by omega)]
    omega
  · exact (hobj (reg mx .r8, 48) (by simp)).2.1

variable {Z : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData} {H : BitVec 64 → Prop}

/-- **`prove_execution` from its entry in `cpu::prove`'s run to the end of `ood_sample` (3748)**, whether or not
`execute_with` dispatched before. The pool was set up at the start `ms`: an earlier call did it.

The premises that no theorem of the package gives are those of `prove_execution_to_ood_warm`, for each pool's names, and
`warmBase_shared`'s. `h` is what `cpu_prove_shared` gives at the call. -/
theorem prove_execution_to_ood_shared
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (hwarm : ¬ PoolUninit ms.dmem)
    (hP0 : ∀ T pool wp sc, PoolReady σ T pool wp cell sc mx.dmem → PoolPlaced σ T pool wp cell sc mx.dmem)
    (hb : TablesBuilt mx.dmem) (hP : CodePlaced commitCode)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl S0 Sw : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (hbuild : ∀ T pool wp sc, sc.tbs 0 = tb → sc.off = off → BuildStage rt (S + 8) T k pool wp cell tb sc)
    (hc : CommitLink) (hbl : BuildLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0) (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx)
    (hC : BuildCaller bl (ebl ++ kbl) mx) (hrun : RunKnown e program ks) :
    ∃ T pool wp sc, WarmBase σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ AtOod rt (S + 8) T pool wp cell sc
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
        ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨T, pool, wp, sc, hW, hT, hpre⟩ := warmBase_shared h himg hZ hu hwarm
  exact ⟨T, pool, wp, sc, hW, prove_execution_to_ood_warm (C := C) hP hW (hP0 T pool wp sc hW.poolReady) hT hb
    hpre.1.1.1.2.2.1 hp hp2 hdk hSf hfree hlo (hbuild T pool wp sc hW.tbs hW.offEq) hc hbl hw hR hSw hS hbc hpre hL hM
      hC hrun⟩

end

end

#guard_axioms prove_execution_to_ood_warm
#guard_axioms prove_execution_to_ood_shared

end ProverAsm.Contract.Prove.EntryImage
