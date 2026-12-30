module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` on a program in memory, on one path (x86-64)

**`prove_from_program_allocOnly`** is `prove_run_allocOnly` for a Rust caller that calls `cpu::prove` with a `Program` that it has in memory (`ProgramCall`): the run starts at `cpu::prove`'s entry, and `start` does not run. On an input for
which the statement's executor halts, and with `eventsFit x.adv = true`, each possible run comes to a state with a listed path of steps to it, and `ProgramOut` says of this path one of these:

- `large`: a state at the error exit 112 of `prove_execution`. The stack of the run's layout is too large;
- `built`: a state at the end of the trace's drop (2658), with all that the next stage gets (`CommitReady`);
- `stopped`: a state that `RunStop` lists, the first one of the path.

Each state that `RunStop` lists here is at the entry of a failed allocation (`AllocAbort`), or it is inside a call of the setup of `TOPOLOGY` or `POOL`, at a stop entry. `prove_from_program_run` takes named ends of the setups.

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

**Not said**: what the run does in `execute_once` step by step (`prove_run` has it, from the C entry); what `cpu::prove` returns after the error exit; anything after 2658; that the path has no state at another stop entry before its first listed stop.
The premises are those of `prove_from_program`. No contract of `start` or of the random keys is among them. The setup of `TOPOLOGY` can ask for random bytes too (`hashmap_random_keys`, by reading); its contract allows a return or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps Can namedLeg leg_first SetupStopOf SetupsEnd)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel StartProgram)
open scoped List

@[expose] public section

/-- **What a call of `cpu::prove` from the context `b` came to**, on the path `L` from its entry, for the serial run `y`, `es` of the program that the caller has in memory. The setups of `TOPOLOGY` and `POOL` end in `Et` and `Ep`. -/
inductive ProgramOut [CallShape] [Host] (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (L : List MachineState) : Prop
  /-- The error exit of `prove_execution` (112): the stack of the run's layout is too large. -/
  | large {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (serial : SerialRun x program m1 y es) (large : StackTooLarge Block program y es) {st : MachineState} (mem : st ∈ L) (pc : st.pc = Host.addrOf (cd + 112))
  /-- The end of the trace's drop (2658), with all that the next stage gets. -/
  | built {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (serial : SerialRun x program m1 y es) (ready : ∃ f ∈ L, CommitReady Block b H tb off cd (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 f)
  /-- The first state of the path that `RunStop` lists. -/
  | stopped {st : MachineState} {D L' : List MachineState} (stop : RunStop .alloc Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st) (path : L = D ++ st :: L')
      (first : ∀ q ∈ D, ¬ RunStop .alloc Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)

end

public section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`cpu::prove` from its entry on one path**, for any causes `Lc` of a stop in `layout_of` that have the entries of a failed allocation, and for named ends `Et`, `Ep` of the two setups. -/
theorem prove_from_program_run [CallShape] {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The ends of the two setups, if the pool is not set up at the call.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit m.dmem → SetupsEnd Et Ep rt tb off)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨m, Host.addrOf k⟩ l st ∧ ProgramOut Et Ep Lc Block (progCtx k rt T σ m) tb off cd H x Rp program bl (⟨m, Host.addrOf k⟩ :: l)) ⟨m, Host.addrOf k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf k := hk.label (j := 0) rfl
  have A := I.atProve hM k
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv hM hex
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv hM hex)
  have once := once_limit_exact hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m, Host.addrOf k⟩ hN
  have go := publish_to_execution_pages hk hcw hs A.shared I.tables once hlib.1 (by omega) (by omega)
  rw [hpc] at go
  -- the entry of `prove_execution` on the path, and the steps from it; or a stop before it
  refine (Can.next (b := ⟨m, Host.addrOf k⟩) (C := []) (P := fun L ↦ (∃ q ∈ L, RunStop .alloc Et Ep Lc (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd q) ∨
    EntryOnOf namedLeg Ep Lc Block PagesOf (progCtx k rt T σ m) tb off cd (fun _ ↦ H) x Rp program y es bl σ m L [⟨m, Host.addrOf k⟩]) go fun q hq _ hr ↦ ?_).steps.mono ?_
  · rcases hq with ⟨C, P, hP, hC, e1, e2⟩ | hq
    · obtain ⟨mx, pc⟩ := q
      obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
      obtain ⟨σ1, _, _, ebl, kbl, cold, Th, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes hLc (fun hu ↦ (hN hu).hole B.df (Nat.le_add_right _ 8) (pool_at_build (b := progCtx k rt T σ m) B)) (b0 := ⟨m, Host.addrOf k⟩)
        K L E B hv (runsProg_of_serial hv hM hser hex Rp hparts hP.1 (hC _ _ _)) A e1 e2
      obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
      obtain rfl := Except.ok.inj he
      exact hrun.mono fun _ hL h ↦ .inr ⟨_, hL, mx, P, C, rfl, hP, hC, e1, e2, σ1, ebl, kbl, cold, Th, pool, wp, sc, h⟩
    · refine .pure fun _ hL ↦ .inl ⟨q, hL.subset (List.mem_append_right _ (List.mem_singleton_self q)), ?_⟩
      rcases hq.resolve_right fun hn ↦ hn hr with h | h | h
      · exact .alloc (.inl h)
      · exact .setup h
      · exact absurd (h.1.symm.trans hfit) (by decide)
  rintro st ⟨l, hsteps, h⟩
  refine ⟨l, hsteps, ?_⟩
  by_cases hn : ∃ q ∈ (⟨m, Host.addrOf k⟩ :: l : List MachineState), RunStop .alloc Et Ep Lc (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd q
  · obtain ⟨q, hq, hx⟩ := hn
    obtain ⟨q', ⟨u, w, e, -, hf⟩, h⟩ := leg_first (D := []) (X := fun _ ↦ False) (Y := fun _ ↦ False) ⟨q, List.singleton_sublist.2 hq, .inl hx⟩ fun _ h ↦ h
    exact .stopped (h.resolve_right id) e fun s hs ↦ hf s (List.singleton_sublist.2 hs)
  replace hn : ∀ q ∈ (⟨m, Host.addrOf k⟩ :: l : List MachineState), ¬ RunStop .alloc Et Ep Lc (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd q := fun q hq h ↦ hn ⟨q, hq, h⟩
  have h := EntryOnOf.whole_on (H := H) (h.resolve_left fun ⟨q, hq, h⟩ ↦ hn q hq h) (fun _ hq ↦ (hsteps.onPath.mem hq).1) hn A I.loaded (fun _ hc ↦ ⟨hc, id, fun _ _ _ _ ↦ rfl⟩)
    (Er := StackTooLarge Block program y es) fun h ↦ (lateResult_iff hu).1 (h (by show 3968 ≤ T; omega))
  obtain ⟨q, hq, hqc, C, P, hP, hC, e1, σ1, ebl, kbl, Th, pool, wp, sc, h⟩ := h
  rcases h with ⟨s, hs, h⟩ | h
  · have out : ∀ {D : List MachineState} {s : MachineState}, D ++ [s] <+ ⟨m, Host.addrOf k⟩ :: l → StackTooLarge Block program y es ∧ FrontErr (warmHold σ1 tb Th pool wp sc q.data.dmem) C rt
        (execStack (progCtx k rt T σ m)) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho q.data s →
        ProgramOut Et Ep Lc Block (progCtx k rt T σ m) tb off cd H x Rp program bl (⟨m, Host.addrOf k⟩ :: l) := fun hs ⟨hb, h⟩ ↦ by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd hu h
      · exact .large hser hb (hs.subset (List.mem_append_right _ (List.mem_singleton_self _))) h
    rcases h with h | ⟨-, s', hs', h⟩
    · exact out hs h
    · exact out hs' h
  · have h : EntryWhole Ep False H Block PagesOf (progCtx k rt T σ m) tb off cd (fun _ ↦ H) x Rp program y es bl σ m (⟨m, Host.addrOf k⟩ :: l) [⟨m, Host.addrOf k⟩] :=
      ⟨q, hq, hqc, C, P, hP, hC, e1, σ1, ebl, kbl, Th, pool, wp, sc, .inr h⟩
    exact .built hser (h.ready hv hM hser)

/-- **`cpu::prove` from its entry, with the entries of a failed allocation as the only stops outside the two setups** (`hfit`), for a caller that has the program in memory. `T`: the stack below the call.
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. -/
theorem prove_from_program_allocOnly [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨m, Host.addrOf k⟩ l st ∧ ProgramOut AtStop AtStop AllocCause Block (progCtx k rt T σ m) tb off cd H x Rp program bl (⟨m, Host.addrOf k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop AllocCause (Runs Host.exe ⟨m, Host.addrOf k⟩) (progCtx k rt T σ m) tb off cd q → AllocAbort q ∨ SetupStopOf AtStop AtStop rt tb off ⟨m, Host.addrOf k⟩ q ∨
        ∃ (m' : MachineData) (Si : Nat), Runs Host.exe ⟨m, Host.addrOf k⟩ ⟨m', Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf AtStop (holeRt rt m'.dmem) Si tb off ⟨m', Host.addrOf (cd + 118)⟩ q) ⟨m, Host.addrOf k⟩ :=
  (prove_from_program_run (W := AtStop) hasAlloc_alloc hfit (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ hex Rp hparts).mono
    fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h, fun _ ↦ RunStop.allocOnly⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_from_program_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_from_program_allocOnly
