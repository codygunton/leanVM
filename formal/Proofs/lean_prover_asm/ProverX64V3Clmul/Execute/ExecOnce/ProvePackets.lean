module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverX64V3Clmul.Execute.ExecOnce.OnceOfExecution
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
public import ProverAsm.Contract.Prove.Handoff.FromProve
public import ProverAsm.Contract.Prove.PublishToExecution
public import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# From `leanvm_prover_prove`'s entry to `prove_execution`'s entry and the cuts of its build, for the published run (x86-64)

**`prove_published`**: a legal call of Prove, on an input for which the statement's executor halts, runs from its entry to `prove_execution`'s entry for the run that
`execute_once` publishes: the serial run, in memory with at least its pages. From there it runs to a cut of the build, to an error before the build (`FrontErr`), or to a stop. Or the call
ends before `prove_execution`'s entry, in one of the other ends of `PublishedEnd`. The theorem does not say that the build finishes. `prove_to_packets` takes `execute_once`'s contract at each call, and that `execute_with` returns a run of
the input's program (`RunsProg`). Here the contract is proved at the one call that the run reaches (`once_closed_in`), and `runsProg_of_serial` gives `RunsProg`.

**Open**: at Prove's entry, the linked and loaded program (`LegalCall.image`, `ExecOnlyAt`, `ExecLink`, `ProveLink`, `LayoutSecs`, the placed code) and, for a later call, that the
memory `M` of the call before has no byte of `execOnly` (`hMx`); the library's contracts and the stacks; the contract of `start`; that `DBG_PROF` is not set; on the statement alone,
that its executor halts (`hex`) and the facts on the replay (`ReplayFacts`, `ReplayParts`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs ColdStopIn)
open ProverX64V3Clmul.Execute.SegRun.Top (SegRunPlaced)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Shim (StartProgram)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

public section

/-- **The ends of the run** from Prove's entry `b`:

- `build`: this call reached `prove_execution`'s entry `mx` (`runs`) with the published run. One `program` is in all clauses: `start` made it (`at_`), its serial run is `y`, `es`, the
  callees `C` return that run with `P` pages (`gives`), and `AtExecution` is for `C` and it. From `mx`, for the same run (`run`): a cut of the build, `FrontErr`, or a stop. It is the
  arrival at `mx` that the clause gives, not the end of the build;
- `returned`: `cpu::prove` returned to Prove. The clause gives the state there. It does not say why the call returned, nor that a run was published;
- `final`: Prove's return with an error of the input before `cpu::prove`'s call, or a failed allocation;
- `claim`: a state where an allocation failed or at `resume_unwind`. The clause does not say which call reached it;
- `setup`: a stop of the pool's setup, in this run. -/
inductive PublishedEnd [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho img steps mx
        (fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1) st)
  | returned {σ program bl m} (at_ : AtProve b tb cell off Hm x σ program bl m) (pc : st.pc = retOf m) (rsp : rspOf st.data = rspOf m + 8#64)
      (post : ∃ σ' H', CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨ HeldMem σ (Hm m.dmem) p) (fun p ↦ False ∨ HeldMem σ (Hm m.dmem) p) m st.data ∧
        st.data.df = false ∧ (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')
  | final (end_ : FinalK C₀ b tb x st)
  | claim (stop : JoinStop st)
  | setup (stop : ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **The run before the build**: `prove_execution`'s entry for the published run with `P` pages, `cpu::prove`'s return, or an end before. -/
inductive Reached [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | entry {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (exec : AtExecution C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
      (tables : TablesBuilt st.data.dmem)
  | returned {σ program bl m} (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (pc : st.pc = retOf m)
      (rsp : rspOf st.data = rspOf m + 8#64)
      (post : ∃ σ' H', CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨ HeldMem σ (Hm m.dmem) p) (fun p ↦ False ∨ HeldMem σ (Hm m.dmem) p) m st.data ∧
        st.data.df = false ∧ (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')
  | final (end_ : FinalK C₀ b tb x st)
  | stopped (stop : JoinStop st ∨ ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | unreached (h : ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` from its entry to `prove_execution`'s entry and the cuts of its build**, for the published run, or to one of the other ends of `PublishedEnd`. -/
theorem prove_published
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (c1 : OnceCode) (c2 : SegRunPlaced) (c3 : ExtraPlaced) (hpl : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k)
    (hps : ∃ k, Placed SegmentsRun.code k) (hkm : ∃ k, Placed ExecuteMemMem.code k)
    (hvar : ∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) (hget : ∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨_, hpl⟩ := hpl
  obtain ⟨_, hps⟩ := hps
  obtain ⟨_, hkm⟩ := hkm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  have run : Eventually (step1 Host.exe) (Reached C₀ b tb off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
    refine (prove_to_cpu_prove_kept (C := C₀) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp hstart L.path I.keys I.inputMapped I.live
      hlib'.2.2.2.2.2.2.2.2.1 hdrop).bind fun st h ↦ ?_
    rcases h with ⟨hpc, σ, program, bl, a1, a2, a3, a4, a5, a6, a7, a8⟩ | h
    swap
    · exact .done _ (.final h)
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
    have A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl st.data := ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩
    have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl x.rho σ (callMem tb M t st.data.dmem) st.data := publish_start a2 a3 a7 hρ L.path
    have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
    have once := (once_closed_in (Block := Block) hpl hps hkm c1 c2 c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3).tied
      ⟨b.m0, Host.addrOf b.k⟩ (G := fun st ↦ JoinStop st ∨ ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr h
    rw [show st = ⟨st.data, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ from by rw [← hpc]]
    refine (publish_to_execution hcp hcw a2 a3 a4.2 once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)).mono fun st' h ↦ ?_
    rcases h with ⟨C, P, hP, hC, e1, e2⟩ | ⟨r1, r2, r3⟩ | h | h
    · exact .entry A hser hP hC e1 e2
    · exact .returned A r1 r2 r3
    · exact .stopped h
    · exact .unreached h
  refine (untie (G := fun _ ↦ False) (.refl _) (run.mono fun _ h ↦ .inr h)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h.resolve_left id with ⟨A, hser, hP, hC, a1, a2⟩ | ⟨A, r1, r2, r3⟩ | h | h | h
  · obtain ⟨mx, pc⟩ := st
    obtain rfl : pc = Host.addrOf cd := a1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_packets K L E B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A a1 a2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hx ↦ .build A hser hP hC hr a1 a2 hx
  · exact .done _ (.returned A r1 r2 r3)
  · exact .done _ (.final h)
  · exact .done _ (h.elim .claim .setup)
  · exact absurd hr h

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published
