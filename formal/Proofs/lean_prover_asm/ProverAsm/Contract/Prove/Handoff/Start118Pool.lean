module

public import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
public import ProverAsm.Contract.Prove.Handoff.PoolSame118
import ProverAsm.Contract.Prove.Handoff.RetainedBack
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Contract.Prove.LateBuild
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy

/-!
# The build's start from `prove_execution`'s entry, with the pool named (x86-64)

**`start118_pool`**: from `prove_execution`'s entry in a call of `cpu::prove`, where the pool, if there is one, is in `W`: each run comes to the build's start at 118 with all that the build's walk needs (`StartPoolAt`), and the pool there, if there is one, is in `W`; or it ends before the build (`EndsBefore118`):
`prove_execution`'s return for an unwritten read, its state at 112 for a stack that is too large, or a stop in the call of `layout_of`. The walk is that of `execution_inCuts_causes_in` up to 118.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind LegRead namedLeg firstLeg first_or leg_first)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone)
open ProverX64V3Clmul.Runtime (holeRt)
open scoped List

@[expose] public section

/-- **The build's start at `s`**, with the build's precondition, the ready state of the process with its memory `M`, and the pool, if there is one, in `W`. -/
def StartPoolAt [Host] (W : BitVec 64 → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (σ : RtState) (a : BuildArgs) (M : BitVec 64 → Prop) (s : MachineState) : Prop :=
  s.pc = Host.addrOf (cd + 118) ∧ Entry b.rt (execStack b + 8) σ tb off x pi img steps hold a s.data ∧ BuildRest (execStack b + 8) σ tb off a s.data ∧ ProgramPowersAt σ s.data.dmem ∧
    ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M s.data.dmem ∧ MemSafe proveImageAll σ M ∧ PoolOf W s.data.dmem

/-- **An end of `prove_execution` from its entry `mx` before the build**: an error (`FrontErr`), or a stop in the call of `layout_of`. -/
def EndsBefore118 [Host] {Block : Type} (Lc : LayoutEnds) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (cd : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (mx : MachineData) (s : MachineState) : Prop :=
  (∃ σ e ks ebl kbl T pool wp sc, FrontErr (Block := Block) (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx s) ∨ ∃ d, LayoutStopOf Lc b.rt (execStack b) cd d s

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **From `prove_execution`'s entry to the build's start, with the pool named.** The premises are those of `execution_inCuts_causes_in`, without the setup's, and the pool at the entry (`hW`). -/
theorem start118_pool {Bs : HeapBlock → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) {W : BitVec 64 → Prop} (hW : PoolOf W st.data.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ pi hold σ1 a M, StartPoolAt W b tb off cd x pi img steps hold σ1 a M s ∧ (PoolUninit s.data.dmem → PoolUninit b.m0.dmem)) ∨ EndsBefore118 Lc C b tb cd x program st.data s) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc, hkb⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cold, T, pool, wp, sc, W0, hT, hpre, hpl, hG, hP⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path ht
  have hK := he'.coldCaller A.shared.image A.shared.writes fun r hr q hq ↦ ((image_stack W0 rfl r hr).2 q hq).2.1
  obtain ⟨_, hp2⟩ := K.dropTrace
  refine (prove_head (S := execStack b) K.main hp2 (by omega) hlib.2.2.2.2.2.2.2.2.1 C (headRepr_run Block) hpre.1).bind fun s hs ↦ ?_
  rcases hs with ⟨hu, hpc, hA⟩ | hs
  swap
  · exact .done _ (.inr (.inl ⟨σ1, e, ks, ebl, kbl, T, pool, wp, sc, .inl hs⟩))
  obtain ⟨d, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine (front_cut_alloc W0 hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM hu hA (powLens_of hrun hpre.1 hL hA)).mono fun s' hs' ↦ ?_
  rcases hs' with ⟨hpc, σ', h1'⟩ | ⟨hpc, he2⟩ | hs'
  · obtain ⟨m1, pc⟩ := s'
    obtain rfl : pc = _ := hpc
    obtain ⟨a, hE, hR, hpow, hfr⟩ := entry_at118 W0 hP hpl hG hT hb L.build L.path hpre hstk hL hM hC hrun hspan h1' (A.made.stacked hv) rfl hK.late
    obtain ⟨M, t, hMr, -, -⟩ := he'.build118 A.shared.image A.shared.writes h1' hR.image hfr hkb
    exact .inl ⟨_, _, σ', a, M, ⟨rfl, hE, hR, hpow, hMr.ready, hMr.safe, he'.poolOf118 h1' hW⟩, fun hz ↦ he'.uninit118 h1' hz⟩
  · exact .inr (.inl ⟨σ1, e, ks, ebl, kbl, T, pool, wp, sc, .inr ⟨hpc, d, hA, he2⟩⟩)
  · exact .inr (.inr ⟨d, hs'.to hLc⟩)

end

end ProverAsm.Contract.Prove.Handoff

#guard_axioms ProverAsm.Contract.Prove.Handoff.start118_pool
