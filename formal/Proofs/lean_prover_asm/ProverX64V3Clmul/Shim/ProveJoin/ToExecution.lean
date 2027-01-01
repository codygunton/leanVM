import ProverX64V3Clmul.Shim.ProveJoin.BuildToOod
import ProverAsm.Contract.Prove.SharedBase
import ProverAsm.Contract.Prove.RunSizesOf
import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
import ProverAsm.Heavy

/-!
# The entry of `prove_execution` on the execution that comes to the build (x86-64)

**`to_execution`**: an execution of a legal call of Prove that comes to the build's start (118) passed the entry of `prove_execution` after its call of `cpu::prove`, with all that the contracts of the later stages take there (`ExecutionPlace`): the run that the executor left (`AtProveExecution`), for a model of the executor that the contracts know (`ProveModel`).
No place from that entry on is an error return of `prove_execution` before its build (`clean`), as the run has no unwritten read and its stack fits.

The model gives the run of this execution for the program of this execution, and an error for each other program. So it says nothing of another call.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees Execution Blocks)
open ProverAsm.Runtime.Hrk (Seen)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim.ProveExec (hF)

/-- **The entry of `prove_execution` at the place `i`**, with the data `mx`, on an execution that has called `cpu::prove` with the data `m` and comes to the build: the executor gave the run `e` and the lanes `ks` (`AtProveExecution`), for a model `C` of the executor that the contracts know (`ProveModel`).
`clean`: no place from there on is an error return of `prove_execution` before its build. -/
structure ExecutionPlace [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off ke : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (C : Callees (EntryTypes RunTrace Unit)) (Rel : OnceRel RunTrace Unit) (σ1 : RtState) (e : Execution (EntryTypes RunTrace Unit)) (ks : Blocks) (ebl kbl : List HeapBlock) (mx : MachineData) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches) (i : Nat) : Prop where
  here : r i = ⟨mx, Kraken.label! proveExecutionLabel⟩
  model : ProveModel C Rel x
  entry : AtProveExecution C b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc
  clean : ∀ j, i ≤ j → ¬ FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) ke σ1 x program e ks ebl kbl x.rho mx (r j)

/-- The model's callees for the run `e` of one program; any other program fails. -/
private theorem one_model (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes RunTrace Unit)) (ks : Blocks) :
    ∃ (C : Callees (EntryTypes RunTrace Unit)) (Rel : OnceRel RunTrace Unit), (∀ w i, C.executeWith program w i = (.ok e, ks)) ∧ (∀ p w i e' ks', C.executeWith p w i = (.ok e', ks') → p = program) ∧ ∀ x p, OnceRuns C Rel x p := by
  classical
  let C : Callees (EntryTypes RunTrace Unit) := { lateCallees e ks with executeWith := fun p _ _ ↦ if p = program then (.ok e, ks) else (.error ⟨0, .outOfMemory⟩, ks) }
  have h1 : ∀ w i, C.executeWith program w i = (.ok e, ks) := fun _ _ ↦ ite_eq_left rfl
  refine ⟨C, fun p seg o ks' ↦ p = program ∧ oneRun e ks p seg o ks', h1, fun p w i e' ks' h ↦ ?_, fun x p ↦ ?_⟩
  · by_contra hp
    have h2 : C.executeWith p w i = (.error ⟨0, .outOfMemory⟩, ks) := ite_eq_right hp
    exact nomatch (Prod.mk.inj (h.symm.trans h2)).1
  · have R := lateCallees_runs e ks x program
    exact {
      ok := by
        rintro e' ks' ⟨rfl, h⟩
        exact (h1 _ _).trans (R.ok e' ks' h)
      err := by
        rintro e' ks' ⟨rfl, h⟩
        exact (h1 _ _).trans (R.err e' ks' h)
      rerunOk := by
        rintro e' ks' ks0 ⟨rfl, h0⟩ ⟨-, h⟩
        exact (h1 _ _).trans (R.rerunOk e' ks' ks0 h0 h)
      rerunErr := by
        rintro e' ks' ks0 ⟨rfl, h0⟩ ⟨-, h⟩
        exact (h1 _ _).trans (R.rerunErr e' ks' ks0 h0 h)
      serial := by
        rintro ks' ⟨rfl, h⟩
        exact R.serial ks' h }

variable [Host] {r : Nat → MachineState} {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke i c : Nat} {V : Seen} {eno : BitVec 64} {σ : RtState}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {z : Nat}

/-- **The entry of `prove_execution`, between the call of `cpu::prove` and the build's start.** -/
theorem to_execution (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (B : BuildPlace r b x R M t tb off kp ke i c σ program bl m z) :
    ∃ C Rel σ1 e ks ebl kbl mx cold T pool wp sc q, c ≤ q ∧ q ≤ z ∧ ExecutionPlace r b x M t tb off ke σ program bl m C Rel σ1 e ks ebl kbl mx cold T pool wp sc q := by
  have b1 := P.library.build
  have b2 := P.library.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have K := runCode P.listed P.more P.execution
  have A := B.call.known.1
  obtain ⟨_, _, _, _, _, ex, Rp, _, hx, Q, -⟩ := B.start
  have F := Q.build.start.entry
  obtain ⟨W, hW⟩ := witness_of_entry F
  cases B.reached with
  | fault _ fails => exact nomatch hx.symm.trans fails
  | unwritten _ _ fails =>
    obtain ⟨_, _, h⟩ := fails
    exact nomatch hx.symm.trans h
  | large at23 _ large =>
    obtain ⟨_, hser⟩ := at23.serial
    obtain ⟨Rp', hparts⟩ := P.replay ex hx
    exact nomatch hW.symm.trans (large.no_witness P.valid A.made hser hx Rp' hparts)
  | @built p d z Pg y es ebl kbl σL σB HL _ _ _ _ at23 at69 fits order _ _ _ _ _ entry =>
    obtain ⟨q, mx, hpq, hqd, hq, E⟩ := entry
    obtain ⟨_, hser⟩ := at23.serial
    obtain ⟨Rp', hparts⟩ := P.replay ex hx
    obtain ⟨C, Rel, hC, hOnly, hR⟩ := one_model program (withPages (serialExec (Block := Unit) program y es) Pg) ⟨y.2.2.toList⟩
    have hrun := runsProg_of_serial P.valid A.made hser hx Rp' hparts at23.pages.1 (hC _ _)
    have X : ProveModel C Rel x := {
      once := hR x
      known := fun p e ks _ h ↦ by
        obtain rfl := hOnly _ _ _ _ _ h
        exact ⟨_, _, _, _, (hrun e ks h).1⟩
      span := fun p e ks _ h ↦ by
        obtain rfl := hOnly _ _ _ _ _ h
        exact (hrun e ks h).2 }
    have he := E.shared
    have hpre := he.1
    have hz : RunSizes mx := runSizes_of (hrun _ _ (hC _ _)).1 hpre.1.2.2.1 (fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1) hpre.1.2.2.2.1
    have he' := he
    rw [hS] at he'
    obtain ⟨cold, T, pool, wp, sc, Wb, -⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole P.link.path (he.topology E.call.known)
    rw [← hS] at Wb
    refine ⟨C, Rel, σL, _, _, ebl, kbl, mx, cold, T, pool, wp, sc, q, at23.order.trans hpq, hqd.trans order, by rw [hq, show Kraken.label! proveExecutionLabel = Host.addrOf ke from K.main.label (j := 0) rfl], X,
      ⟨A, hC _ _, ⟨HL, he⟩, E.call, E.tables, hz, Wb⟩, fun j _ h ↦ ?_⟩
    have hu : (serialExec (Block := Unit) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 at69.read
    exact fits ((lateResult_iff (ks := ⟨y.2.2.toList⟩) (x := x) hu).1 (frontErr_result h he'.1))

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.to_execution
