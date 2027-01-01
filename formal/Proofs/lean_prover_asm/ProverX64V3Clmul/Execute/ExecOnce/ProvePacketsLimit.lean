module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The published run, where an internal stop of the segments has a cause in the input (x86-64)

`PublishedEndOf` lets the run end at any stop of a dispatch inside `segments::run`: also at a capacity overflow, or at `resume_unwind`. `PublishedEndLimit` is the same but for that clause: such an end
needs `eventsFit x.adv = false`, so some instruction's hints look at more than `2 ^ 30 - 8` cells.

- `PublishedEndLimit.wide`: each such end is one of `PublishedEndOf`. Nothing is lost;
- **`prove_published_limit_ends`**, `prove_published_limit`: `prove_published_ends`, `prove_published` with these ends. The premises are the same; none on the input is added.

**Not said**: that an input past the limit leads to such a stop. The stops inside the setups are as before.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The ends of the run**, as `PublishedEndOf`, but for a stop inside `segments::run` in `claim`: it needs that `eventsFit x.adv` is false. -/
inductive PublishedEndLimit [Host] (W Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
      (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | final (end_ : ReturnK C₀ b tb x st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | claim {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : AllocAbort st ∨ eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | setup {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **They are ends of `PublishedEndOf`.** -/
theorem PublishedEndLimit.wide {W Et Ep : MachineState → Prop} {S : Nat} {Hm : DataMem → BitVec 64 → Prop} {Rp : ReplayFacts x.prog x.input ex} {st : MachineState}
    (h : PublishedEndLimit W Et Ep C₀ b tb cell off cd S Hm x Rp st) : PublishedEndOf W Et Ep C₀ b tb cell off cd S Hm x Rp st := by
  cases h with
  | build at_ loaded serial pages gives runs entry tables run => exact .build at_ loaded serial pages gives runs entry tables run
  | final end_ early before => exact .final end_ early before
  | startup stop early before => exact .startup stop early before
  | claim in_ stop => exact .claim in_ (stop.imp_right And.right)
  | setup in_ stop => exact .setup in_ stop

/-- **`prove_published_ends` with the cause of the segments' internal stops.** -/
theorem prove_published_limit_ends {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that this run makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEndLimit W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry, which the run meets at its end only
  have start : Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x st ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E st) ∧
      RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
    eventually_runsBy (fun _ ↦ .inl) ((prove_to_cpu_prove_kept (C := C₀) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp hstart L.path
      I.keys I.inputMapped I.live hlib'.2.2.2.2.2.2.2.2.1 hdrop).mono fun _ h ↦ h.imp_left fun ⟨hpc, σ, program, bl, a1, a2, a3, a4, a5, a6, a7, a8⟩ ↦
        ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2⟩)
  -- to `prove_execution`'s
  have front : Eventually (step1 Host.exe) (fun st ↦ AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x st ∨
      ((ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E st) ∧ RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
      ∃ σ program bl m y es, AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m ∧ (∃ m1, SerialRun x program m1 y es) ∧
        Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
        (AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnceOf W (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
    refine start.bind fun st ⟨h, hr⟩ ↦ ?_
    rcases h with ⟨hpc, σ, program, bl, A, hs, hld, hb⟩ | h
    swap
    · exact .done _ (.inr (.inl ⟨h, hr⟩))
    obtain ⟨m, pc⟩ := st
    obtain rfl : pc = _ := hpc
    have hr := hr.mono (R' := fun _ ↦ False) fun _ h ↦ h.elim
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
    have once := once_inside_of (G := fun st ↦ AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ eventsFit x.adv = false ∧ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
      (fun st h ↦ h.elim (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.2.1))
      (once_limit hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN))
    exact (untie hr ((publish_to_execution hcp hcw hs A.shared hb once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).mono fun _ ⟨h, _⟩ ↦ h.symm.imp
      (fun ⟨C, P, hP, hC, e1, e2⟩ ↦ ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩)
      fun ⟨h, hi⟩ ↦ .inr ⟨σ, program, bl, m, y, es, A, ⟨m1, hser⟩, hr, h, hi⟩
  -- the run meets that entry at its end only
  refine (eventually_runsBy (R := AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) (fun _ ↦ .inl) front).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩ | h | ⟨σ, program, bl, m, y, es, A, hser, hc, h, hi⟩
  · obtain ⟨mx, pc⟩ := st
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_retained_ends (hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) K L Es B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hx ↦ .inl <| .build A hld hser hP hC (hr.mono fun _ h ↦ h.elim) e1 e2 hx
  · obtain ⟨h | h | h, early⟩ := h
    · exact .done _ (.inl (.final h early hr))
    · exact .done _ (.inl (.startup h early hr))
    · exact .done _ (.inr ⟨h, early⟩)
  · have hin : InExecuteOf W Block b tb (tb + addrOf workerIdDtpoffLabel) off S (callMem tb M t) x σ program bl m y es st := ⟨A, hser, hc, hi, hr⟩
    exact .done _ (.inl <| h.elim (.claim hin <| .inl ·) (Or.elim · (.setup hin) (.claim hin <| .inr ·)))

/-- **`prove_published` with the cause of the segments' internal stops.**
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes. It is asked at the one call that Prove makes (`StartEnds`). -/
theorem prove_published_limit
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEndLimit (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_published_limit_ends (E := fun _ ↦ False) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool .wide hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right And.left

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_limit_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_limit
