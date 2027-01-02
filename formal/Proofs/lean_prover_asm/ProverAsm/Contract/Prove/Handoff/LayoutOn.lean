module

public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# `layout_of`'s failed allocation, with its call in the same execution of `prove_execution`

`LayoutStopAlloc` says that a possible run goes from the state at 69 through the call of `layout_of` to the stop. Here one execution `t` of `prove_execution` is given, and the call and the stop are places of `t`.

- `LayoutOwn`: an end of the call of `layout_of` that `t` makes from its state `d` at 69 (`OwnEnd`);
- **`layout_at_execution`**: an execution at `prove_execution`'s entry comes to 69, and from there to 118, to 112, or to such an end. The walk is the one of `front_cut` (`front_cut_to`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run prove_head)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **An end of the call of `layout_of` that `t` makes from its state `d` at 69.** `own`: `t` is at the callee's entry with its precondition, comes from there to a failed allocation, and never returns from the call. `other`: a failed allocation that a possible run of
the call reaches before it returns, where `t`'s own call returned. -/
def LayoutOwn [Host] (t : Nat → MachineState) (rt : Runtime) (S k : Nat) (d : MachineData) : MachineState → Prop :=
  ProverX64V3Clmul.DispKit.OwnEnd t (Kraken.label! layoutOfLabel) (fun r m ↦ LayoutEntry rt S k d r m) (fun r m m' ↦ LayoutBack rt S d r m m')
    (ProverX64V3Clmul.DispKit.NoReturn t (fun r m m' ↦ LayoutBack rt S d r m m') fun _ ↦ AllocAbort) fun _ ↦ AllocAbort

/-- **From `prove_execution`'s entry `mx` at the place `i`, the execution `t` comes to 69 at `j`** in the state `d`, and from there, at `k`, to 118, to 112 (the stack is too large), or to an end of the call of `layout_of` that `t` makes at or after `j`. -/
def ThroughLayout [Host] (t : Nat → MachineState) (rt : Runtime) (S cd : Nat) (mx : MachineData) (i : Nat) : Prop :=
  ∃ j d, i ≤ j ∧ t j = ⟨d, Host.addrOf (cd + 69)⟩ ∧ At69 mx d ∧
    ∃ k, ((t (j + k)).pc = Host.addrOf (cd + 118) ∨ (t (j + k)).pc = Host.addrOf (cd + 112) ∨ LayoutOwn (fun n ↦ t (j + n)) rt S cd d (t (j + k)))

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **One execution from `prove_execution`'s entry through `layout_of`'s call.** `hu`: the run that the callees return has no read of a cell that was never written. The other premises are those of `packets_at_execution`. -/
theorem layout_at_execution [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {t : Nat → MachineState} {i : Nat}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho (t i))
    (hu : ∀ e ks, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) → e.unconstrainedReads = [])
    (ht : ProverX64V3Clmul.DispKit.Trace t) (hbase : (t 0).data.fsBase = Host.tp) : ThroughLayout t b.rt (execStack b) cd (t i).data i := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc⟩ := h
  generalize hst : t i = st at hpc he hc ⊢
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
  obtain ⟨hrun, -⟩ := hX e ks hran
  obtain ⟨hL, hM, -, -⟩ := he.caller A.pre hc (by omega) (by omega) A.places (runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1)
  have hn := he.topology hc.known
  have he' := he
  rw [hS] at he' hL
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, -, -, -⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path hn
  obtain ⟨_, hp2⟩ := K.dropTrace
  -- to 69
  obtain ⟨j, hj, hs⟩ := (prove_head K.main hp2 (by omega) hlib.2.2.2.2.2.2.2.2.1 C (headRepr_run Block) hpre.1).along_trace ht hbase hst
  rcases hs with ⟨h0, hpc, hA⟩ | hs
  swap
  · exact absurd (hu e ks hran) hs.1
  generalize hd : t j = sd at hpc hA
  obtain ⟨d, pc⟩ := sd
  obtain rfl : pc = _ := hpc
  -- through the call: the ends of `layout_of` are the ones that the execution from 69 has itself
  have ht' : ProverX64V3Clmul.DispKit.Trace (fun n ↦ t (j + n)) := fun n ↦ ht (j + n)
  have hown : ∀ r, ProverX64V3Clmul.DispKit.CallOrEnd (fun _ ↦ AllocAbort) (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) cd d r) (LayoutBack b.rt (execStack b) d r) :=
    fun r m hm ↦ (layoutOf_placed_alloc hlo) r _ _ _ m hm.1
  obtain ⟨k, -, hs⟩ := (front_cut_to W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hpre hL hM h0 hA (powLens_of hrun hpre.1 hL hA)
    (ProverX64V3Clmul.DispKit.callOrStop_own hown fun _ _ h1 h2 ↦ ProverX64V3Clmul.DispKit.noReturn_of ht' ((ht.base j).trans hbase) hown h1 h2)).along_trace ht' ((ht.base j).trans hbase) (i := 0) hd
  exact ⟨j, d, hj, hd, hA, k, hs.imp And.left fun h ↦ h.imp And.left (·.on)⟩

end

end ProverAsm.Contract.Prove.Handoff

#guard_axioms ProverAsm.Contract.Prove.Handoff.layout_at_execution
