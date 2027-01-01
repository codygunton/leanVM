module

public import ProverAsm.Contract.Prove.PublishPlaced
public import ProverAsm.Contract.Prove.Handoff.LayoutOn
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePages
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Model.Bus.Leaves.Arith
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Heavy

/-!
# From a call of `cpu::prove` to the published run and the build's start, for any step relations (x86-64)

**`publish_legs_by`**: a state at `cpu::prove`'s entry with what a caller owes there. For a valid input on which the statement's executor halts, the run comes to 23 with the published run, to 69 of `prove_execution` with it, and to 118 with the build's arguments, or to 112 with the range error; or it stops, where a callee does. The step relations are the
reader's (`LegStepsBy`), and so are the steps by which the callees have their contracts (`LegCallees`).

The caller is not fixed: Prove, or a Rust caller with the program in memory (`ProgramCall`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt LayoutOwn)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CallOrStop OrOff Runs SetupStopOf SetupsEnd Trace callOrStop_own noReturn_of)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)

@[expose] public section

/-- **The three stretches to 23, 69 and 118 under any step relations**: `tr` from `cpu::prove`'s entry to 23, `tr'` from 23 to 69 of `prove_execution`, `tr₃ d` from the state `d` at 69. Each has the walks of the function's own directives and its one call. `m`: the state at `cpu::prove`'s entry. `Stp`: where the call of
`execute_with` may stop; `Ly d`: where that of `layout_of` may stop. `tc`, `tc₃ d`: the steps of the callees' contracts. -/
structure LegStepsBy [Host] (tc : MachineState → (MachineState → Prop) → Prop) (tc₃ : MachineData → MachineState → (MachineState → Prop) → Prop) (kp ke : Nat) (m : MachineData) (tr tr' : MachineState → (MachineState → Prop) → Prop) (tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop) (Stp : MachineState → Prop) (Ly : MachineData → MachineState → Prop) : Prop where
  entry : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry
  executor : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Stp
  afterExec : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec
  afterCopy : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy
  okRun : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun
  copy : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) fun _ ↦ False
  head : ∀ {rt : Runtime} {S : Nat} {σ : RtState} {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat} {mx : MachineData}, ProverX64V3Clmul.Shim.ProveExec.HeadPre rt S σ a B mx → a.urLen = 0 →
    Eventually tr' (fun st ↦ st.pc = Host.addrOf (ke + 69) ∧ ProverX64V3Clmul.Shim.ProveExec.At69 mx st.data) ⟨mx, Host.addrOf ke⟩
  layoutStart : ∀ d, ProverAsm.Layout.X64.Frag.PowLens d → WalksAt (tr₃ d) (ProverAsm.Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.c0
  layoutEnd : ∀ d, Walks (tr₃ d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.cL
  layout : ∀ d, CallsBy (tc₃ d) (tr₃ d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) (Ly d)

/-- **What the callees of the three stretches give**, by steps of `tc` and `tc₃`: the contracts of `execute_with` with the run of `y` and `es` and the stops `Stp`, of `memcpy`, and of `layout_of` with the stops `Ly d` at its call from the state `d` at 69. -/
structure LegCallees [CallShape] [Host] (tc : MachineState → (MachineState → Prop) → Prop) (tc₃ : MachineData → MachineState → (MachineState → Prop) → Prop) (Block : Type) (Stp : MachineState → Prop) (Ly : MachineData → MachineState → Prop) (ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (tb : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (y : WalkState GPow) (es : List Emit) : Prop where
  executor : ∀ C : Callees (EntryTypes RunTrace Block), (∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) →
    ExecuteWithSharedBy tc Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) C (pagedReprOf Block PagesOf) b.rt (b.S - 1024) x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m
  copy : ProverX64V3Clmul.Shim.CpuProve.MemcpyBy b.rt tc (b.S - 1024)
  layout : ∀ d r, ReturnsBy (tc₃ d) (Ly d) (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- **From `cpu::prove`'s call at `m` to 23, 69 and 118**, for any step relations of the stretches and any of the callees' contracts (`LegCallees`), which are taken for the serial run. -/
theorem publish_legs_by [CallShape] (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (hS0 : 3968 ≤ b.S) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove`.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem)
    {tc : MachineState → (MachineState → Prop) → Prop} {tc₃ : MachineData → MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {Ly : MachineData → MachineState → Prop}
    (hc : ∀ y es m1, SerialRun x program m1 y es → LegCallees tc tc₃ Block Stp Ly ke b x tb off Hm σ program m y es) :
    ∃ (y : WalkState GPow) (es : List Emit), (reg m .r9).toNat = x.rho ∧ ProgramPowersAt σ m.dmem ∧ (∃ m1, SerialRun x program m1 y es) ∧
      ∀ {tr tr' : MachineState → (MachineState → Prop) → Prop} {tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop},
        LegStepsBy tc tc₃ kp ke m tr tr' tr₃ Stp Ly →
        Eventually tr (fun st ↦ Stp st ∨ ∃ P, PagesOf (serialExec (Block := Block) program y es) P ∧ ∃ ebl kbl σO HO,
          AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO st ∧
          Eventually tr' (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
            AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL st'.data ∧
            Eventually (tr₃ st'.data) (fun next ↦
              (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
              (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ Ly st'.data next) st') st)
          ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have hs1 := publish_start A.pre A.shared hap hρ L.path
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv A.made hex)
  have hpow0 : ProgramPowersAt σ m.dmem := by
    obtain ⟨h4, h5⟩ := (ready_facts hs1.shared.1).1
    refine ⟨⟨h4, h5⟩, h5.2.2.2.elim (fun h ↦ ?_) (·.1)⟩
    have hb : wordOf m.dmem (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel + 48#64) 4 = 0 := htab
    exact absurd (hb.symm.trans h.2) (by decide)
  obtain ⟨hml, hrl⟩ := run_sizes hv A.made hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  obtain ⟨p1, p2, p3⟩ := prog_size hv A.made
  have hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2 := by rw [p2, Nat.log2_two_pow]
  have hlog : program.decoded.prog.length.log2 ≤ 31 := by
    have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  have hpow : (serialExec (Block := Block) program y es).mem.len = 2 ^ (serialExec (Block := Block) program y es).mem.len.log2 := by
    show y.1.used.nextPowerOfTwo = 2 ^ y.1.used.nextPowerOfTwo.log2
    obtain ⟨k, hk⟩ := ProverAsm.Model.Bus.Leaves.nextPowerOfTwo_pow y.1.used
    rw [hk, Nat.log2_two_pow]
  obtain ⟨c1, c2, c3⟩ := hc y es m1 hser
  refine ⟨y, es, A.pre.2.2.2.2.2.2.2.2.2.1, hpow0, ⟨m1, hser⟩, fun K ↦ Eventually.monoR (publish_placed_by (N := PagesOf) (Ly := Ly) (fun h ↦ h.1) hkp hke L.path A hs1 c1
    K.entry K.executor K.afterExec K.afterCopy K.okRun K.copy K.head K.layoutStart K.layoutEnd K.layout hlog hml (hrl _ rfl) hpow hlen c2 hS0 c3)
    fun _ ↦ Or.imp_right fun ⟨P, hP, ebl, kbl, σO, HO, h23, h⟩ ↦ ⟨P, hP, ebl, kbl, σO, HO, h23, h hu⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publish_legs_by
