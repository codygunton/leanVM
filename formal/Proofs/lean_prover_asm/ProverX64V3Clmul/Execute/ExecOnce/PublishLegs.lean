module

public import ProverAsm.Contract.Prove.PublishPlaced
public import ProverAsm.Contract.Prove.Handoff.LayoutOn
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePages
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Model.Bus.Leaves.Arith
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Heavy

/-!
# From a call of `cpu::prove` to the published run and the build's start, for any step relations (x86-64)

**`publish_legs`**: a state at `cpu::prove`'s entry with what a caller owes there, on a given execution `r`. For a valid input with fitting hints on which the statement's executor halts, the run comes to 23 with the published run, to 69 of `prove_execution` with it, and to 118 with the build's arguments, or to 112 with the
range error; or it stops: a failed allocation, a stop in the sets `Et`, `Ep` inside a setup, or a stop of `layout_of`. The step relations are the reader's (`LegSteps`): the machine's (`legSteps_exe`), or a function's own steps.

The caller is not fixed: Prove, or a Rust caller with the program in memory (`ProgramCall`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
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
`execute_with` may stop; `Ly d`: where that of `layout_of` may stop. -/
structure LegSteps [Host] (kp ke : Nat) (m : MachineData) (tr tr' : MachineState → (MachineState → Prop) → Prop) (tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop) (Stp : MachineState → Prop) (Ly : MachineData → MachineState → Prop) : Prop where
  entry : WalksAt tr (fun env ↦ env.vars 9 = reg m .r9) ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.entry
  executor : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Stp
  afterExec : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterExec
  afterCopy : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.afterCopy
  okRun : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code kp (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) ProverX64V3Clmul.Shim.CpuProve.cuts ProverX64V3Clmul.Shim.CpuProve.okRun
  copy : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) fun _ ↦ False
  head : ∀ {rt : Runtime} {S : Nat} {σ : RtState} {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat} {mx : MachineData}, ProverX64V3Clmul.Shim.ProveExec.HeadPre rt S σ a B mx → a.urLen = 0 →
    Eventually tr' (fun st ↦ st.pc = Host.addrOf (ke + 69) ∧ ProverX64V3Clmul.Shim.ProveExec.At69 mx st.data) ⟨mx, Host.addrOf ke⟩
  layoutStart : ∀ d, ProverAsm.Layout.X64.Frag.PowLens d → WalksAt (tr₃ d) (ProverAsm.Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.c0
  layoutEnd : ∀ d, Walks (tr₃ d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke ProverAsm.Layout.X64.Frag.jt ProverAsm.Layout.X64.Frag.cuts ProverAsm.Layout.X64.Frag.cL
  layout : ∀ d, CallsIn (tr₃ d) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) (Ly d)

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- **From `cpu::prove`'s call at `m` in the execution `r` to 23, 69 and 118**, for any step relations with the walks and calls of the three stretches (`LegSteps`). The caller is any: what is asked of the state at the call are `AtProve`, `ProgramApart`, `ExecLoaded` and `TablesBuilt`. `s0`: a state from which the run came. -/
theorem publish_legs
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution.
    {r : Nat → MachineState} (hr : Trace r) (s0 : MachineState)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_run` gives them with no premise, `setupsEnd_known` with named ends for `POOL`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove`.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (htab : TablesBuilt m.dmem) :
    ∃ (y : WalkState GPow) (es : List Emit), (reg m .r9).toNat = x.rho ∧ ProgramPowersAt σ m.dmem ∧ (∃ m1, SerialRun x program m1 y es) ∧
      ∀ {tr tr' : MachineState → (MachineState → Prop) → Prop} {tr₃ : MachineData → MachineState → (MachineState → Prop) → Prop},
        LegSteps kp ke m tr tr' tr₃ (fun st ↦ (AllocAbort st ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (fun d ↦ OrOff (LayoutOwn r b.rt (execStack b) ke d) r) →
        Eventually tr (fun st ↦ (fun st ↦ (AllocAbort st ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) st ∨ ∃ P, PagesOf (serialExec (Block := Block) program y es) P ∧ ∃ ebl kbl σO HO,
          AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO st ∧
          Eventually tr' (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ σL HL,
            AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL st'.data ∧
            Eventually (tr₃ st'.data) (fun next ↦
              (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL st'.data σB HL a next.data) ∨
              (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc st'.data next.data) ∨ OrOff (LayoutOwn r b.rt (execStack b) ke st'.data) r next) st') st)
          ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hS : execStack b = b.S - 3968 := rfl
  have K := runCode hl hm hke
  have D := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  have hown : ∀ d r, CallOrStop AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r) := fun _ r m hm ↦ (layoutOf_placed_alloc D) r _ _ _ m hm.1
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hs1 := publish_start A.pre A.shared hap hρ L.path
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv A.made hex)
  have hpow0 : ProgramPowersAt σ m.dmem := by
    obtain ⟨h4, h5⟩ := (ready_facts hs1.shared.1).1
    refine ⟨⟨h4, h5⟩, h5.2.2.2.elim (fun h ↦ ?_) (·.1)⟩
    have hb : wordOf m.dmem (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel + 48#64) 4 = 0 := htab
    exact absurd (hb.symm.trans h.2) (by decide)
  have once : ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (publishVocab tb off σ m m.dmem)
      (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m :=
    fun σ' H program' bl' seg m' hm' ↦ (once_limit_exact (Block := Block) (W := fun st ↦ AtStop st ∨ OrOff Et r st ∨ OrOff Ep r st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hpl hps hkm c1 c2 c3 hs1 hld A.made hv hser B.contracts B.df
      (envLookup_once hvar hget hge hs1 B.contracts h1 h3) h1 h2 h3 s0 (fun _ ↦ hN) σ' H program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr h
        · exact Bool.noConfusion (h.1.symm.trans hf))
  obtain ⟨_, hkx⟩ := K.executeWith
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
  refine ⟨y, es, A.pre.2.2.2.2.2.2.2.2.2.1, hpow0, ⟨m1, hser⟩, fun K ↦ Eventually.monoR (publish_placed_leg (N := PagesOf) (Ly := (fun d ↦ OrOff (LayoutOwn r b.rt (execStack b) ke d) r)) (fun h ↦ h.1) hkp hkx hke L.path A hs1 once
    K.entry K.executor K.afterExec K.afterCopy K.okRun K.copy K.head K.layoutStart K.layoutEnd K.layout hlog hml (hrl _ rfl) hpow hlen hlib.1 (by omega) (by omega)
    fun d ↦ callOrStop_own (t := r) (hown d) fun _ _ h1 h2 ↦ noReturn_of hr (hown d) h1 h2) fun _ ↦ Or.imp_right fun ⟨P, hP, ebl, kbl, σO, HO, h23, h⟩ ↦ ⟨P, hP, ebl, kbl, σO, HO, h23, h hu⟩⟩

/-- The three stretches by the machine's steps. -/
theorem legSteps_exe {m : MachineData} {Stp : MachineState → Prop} {Ly : MachineData → MachineState → Prop} (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hdk : NativeRustcX64.DfKept) :
    LegSteps kp ke m (step1 Host.exe) (step1 Host.exe) (fun _ ↦ step1 Host.exe) Stp Ly :=
  { entry := walks_exe hkp, executor := callsIn_exe, afterExec := walks_exe hkp, afterCopy := walks_exe hkp, okRun := walks_exe hkp, copy := callsIn_exe,
    head := fun h hu ↦ ProverX64V3Clmul.Shim.ProveExec.head_ok hke hdk h hu, layoutStart := fun _ _ ↦ walks_exe hke, layoutEnd := fun _ ↦ walks_exe hke, layout := fun _ ↦ callsIn_exe }

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publish_legs
