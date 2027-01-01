module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishLegs
public import ProverX64V3Clmul.Shim.P08.PublicationWords
public import ProverX64V3Clmul.Shim.OwnLegs
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Model.Bus.Leaves.Arith
import ProverAsm.Heavy

/-!
# P.08 in the nested form, with its words (x86-64)

- `legSteps_of`: the three stretches of `cpu::prove` under any step relations that have the functions' own steps and the callees' steps;
- **`publication_nested`**: from the call of `cpu::prove` to 23 with the words; from that state, with the run's blocks and page count fixed, to 69 with the words, where each read was written; and from that state, with the runtime state `σL` fixed, to 118 with the words, to 112 with the range error, or to a stop of `layout_of`.

The values are named at the first state of each stretch, before the runs from it. So this is the order of `P08ExecutionPublication`, by one theorem on states and not for each execution apart.

**The step relations are the reader's.** With `tr s P := s.pc ∉ exits ∧ ¬ AtStop s ∧ ¬ AtAllocFailure s ∧ step1 Host.exe s P` a stretch has the form of the text's `Before`. Then `tc` must have the same limits: the callees come to no exit and no stop before their ends (`LegCallees`), which is a premise here.
The page count is the serial run's, or one more (`PagesOf`); `nested_pages` has each choice that the executor's contract has.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Shim
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)
open ProverX64V3Clmul.DispKit (stepOn OnTo23 OnTo69 OnTo118 entry_body afterExec_body afterCopy_body okRun_body head_body c0_body cL_body)
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off kp ke : Nat} {tc tr tr' tr₃ : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {Ly : MachineData → MachineState → Prop} {m : MachineData}

/-- **The three stretches under `tr`, `tr'`, `tr₃`**, if each of them has the functions' own steps there and the steps of `tc`, by which the callees have their contracts. -/
theorem legSteps_of (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hρ : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4)
    (own : ∀ s P, stepOn (OnTo23 kp) s P → tr s P) (own' : ∀ s P, stepOn (OnTo69 kp ke) s P → tr' s P) (own₃ : ∀ s P, stepOn (OnTo118 ke) s P → tr₃ s P)
    (call : ∀ s P, tc s P → tr s P) (call' : ∀ s P, tc s P → tr' s P) (call₃ : ∀ s P, tc s P → tr₃ s P) :
    LegStepsBy tc (fun _ ↦ tc) kp ke m tr tr' (fun _ ↦ tr₃) Stp Ly where
  entry := (entry_body hkp hρ).imp own
  executor := fun _ _ _ _ _ _ h ↦ h.of_imp call
  afterExec := (afterExec_body hkp).imp own'
  afterCopy := (afterCopy_body hkp).imp own'
  okRun := (okRun_body hkp).imp own'
  copy := fun _ _ _ _ _ _ h ↦ h.of_imp call'
  head := fun h hu ↦ (head_body hke h hu).of_imp own'
  layoutStart := fun _ h ↦ (c0_body hke h).imp own₃
  layoutEnd := fun _ ↦ (cL_body hke).imp own₃
  layout := fun _ _ _ _ _ _ _ h ↦ h.of_imp call₃

/-- **`publication_nested` for each choice `N` of the page counts** that the executor's contract has (`executor`). The callees' contracts are three premises: `executor`, `copy`, `layout`. -/
theorem nested_pages {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit) → Nat → Prop} (hNp : ∀ {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)} {P : Nat}, N e P → e.mem.pages ≤ P) {tc₃ tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop} (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (hS0 : 3968 ≤ b.S)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) {y : WalkState GPow} {es : List Emit}
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m) (hcomp : Completed x program y es)
    -- The callees' contracts, and the step relations of the stretches.
    (executor : ∀ C : Callees (EntryTypes RunTrace Unit), (∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) →
      ExecuteWithSharedBy tc Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) C (pagedReprOf Unit N) b.rt (b.S - 1024) x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    (copy : ProverX64V3Clmul.Shim.CpuProve.MemcpyBy b.rt tc (b.S - 1024)) (layout : ∀ d r, ReturnsBy (tc₃ d) (Ly d) (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r))
    (K : LegStepsBy tc tc₃ kp ke m tr tr' tr₃ Stp Ly) :
    Eventually tr (fun out ↦ Stp out ∨ ∃ P ebl kbl, N (publishedRun program y es) P ∧ PublishedWords kp b.rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl out ∧
        ((publishedRun program y es).unconstrainedReads = [] → Eventually tr' (fun layout ↦ ∃ σL,
          LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout ∧
          Eventually (tr₃ layout.data) (fun next ↦ BuildWords ke (execStack b) b.rt σ tb off x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout next ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc layout.data next.data) ∨ Ly layout.data next) layout) out))
      ⟨m, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  -- the sizes of the run and of the program
  obtain ⟨hml, hrl⟩ := run_sizes hv A.made hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  obtain ⟨p1, p2, p3⟩ := prog_size hv A.made
  have hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2 := by rw [p2, Nat.log2_two_pow]
  have hlog : program.decoded.prog.length.log2 ≤ 31 := by
    have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  have hpow : (serialExec (Block := Unit) program y es).mem.len = 2 ^ (serialExec (Block := Unit) program y es).mem.len.log2 := by
    show y.1.used.nextPowerOfTwo = 2 ^ y.1.used.nextPowerOfTwo.log2
    obtain ⟨k, hk⟩ := ProverAsm.Model.Bus.Leaves.nextPowerOfTwo_pow y.1.used
    rw [hk, Nat.log2_two_pow]
  refine Eventually.monoR (publish_placed_by (N := N) (Ly := Ly) hNp hkp hke L.path A (publish_start A.pre A.shared hap hρ L.path) executor
    K.entry K.executor K.afterExec K.afterCopy K.okRun K.copy K.head K.layoutStart K.layoutEnd K.layout hlog hml (hrl _ rfl) hpow hlen copy hS0 layout)
    fun _ ↦ Or.imp_right fun ⟨P, hP, ebl, kbl, _, _, h23, h⟩ ↦ ⟨P, ebl, kbl, hP, Wave0.publishedWords_of hv A.made A.pre h23, fun hu ↦ ?_⟩
  refine Eventually.monoR (h hu) fun _ ⟨hpc, σL, _, h69, h⟩ ↦ ⟨σL, Wave0.layoutWords_of hv A.made A.pre hpc h69, Eventually.monoR h fun _ ↦ Or.imp_left ?_⟩
  exact fun ⟨hpc, _, _, h118⟩ ↦ Wave0.buildWords_of hv A.made A.pre hcomp (hNp hP) hu hpc h69 h118

/-- **P.08's three stretches, nested, with their words**, for the serial run `y`, `es` that is given (see the module's docstring). -/
theorem publication_nested {tc₃ tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop} (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (hS0 : 3968 ≤ b.S)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) {y : WalkState GPow} {es : List Emit}
    -- The call of `cpu::prove`, and the program's serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProgramApart bl m) (hcomp : Completed x program y es)
    -- The callees' contracts, and the step relations of the stretches.
    (hcal : LegCallees tc tc₃ Unit Stp Ly ke b x tb off Hm σ program m y es) (K : LegStepsBy tc tc₃ kp ke m tr tr' tr₃ Stp Ly) :
    Eventually tr (fun out ↦ Stp out ∨ ∃ P ebl kbl, PagesOf (publishedRun program y es) P ∧ PublishedWords kp b.rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl out ∧
        ((publishedRun program y es).unconstrainedReads = [] → Eventually tr' (fun layout ↦ ∃ σL,
          LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout ∧
          Eventually (tr₃ layout.data) (fun next ↦ BuildWords ke (execStack b) b.rt σ tb off x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout next ∨
            (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc layout.data next.data) ∨ Ly layout.data next) layout) out))
      ⟨m, Kraken.label! cpuProveLabel⟩ :=
  nested_pages (N := PagesOf) (fun h ↦ h.1) hke hkp L hS0 hv hρ A hap hcomp hcal.executor hcal.copy hcal.layout K

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.legSteps_of
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.nested_pages
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_nested
