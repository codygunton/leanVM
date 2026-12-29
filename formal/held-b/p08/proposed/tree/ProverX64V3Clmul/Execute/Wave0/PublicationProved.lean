import ProverX64V3Clmul.Execute.Wave0.ReturnProposed
import ProverX64V3Clmul.Execute.Wave0.PublicationSteps
import ProverX64V3Clmul.Execute.Wave0.SegRunFrozen
import ProverAsm.Heavy

/-!
# What is proved of P.08 (x86-64)

`PublicationRun run stop` is the proposed P.08 with two things left open: `run`, how the run goes to its end, and `stop`, its stops.

- `run_guarded`: with `Guarded`, the frozen guard at each step, and `mayStop` it is the proposed target. **Not proved (E58).**
- `publication_tied`: PROVED with `reaches`: the run ends as the target says, with no word of the exits that it passes; its stops are of this run (`tiedStop`).
- `publication_eventually`: the same with the target's own stops.
- `eventually_of_guarded`: the proposed target gives `publication_eventually`. The other way does not hold in general (`BeforeGap`).
- `guarded_of_frozen`: the frozen target gives the proposed one.
-/

namespace ProverX64V3Clmul.Wave0.Proposed

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)

private abbrev Program := ProverAsm.Model.Shim.Program

open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Contract.Prove.EntryImage (PublishStart)

/-- The frozen `Before`, by a public name. -/
def Guarded [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧ ¬ AtAllocFailure st ∧ step1 Host.exe st next) post src

/-- The end of the run alone. -/
def reaches [Host] (_ : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop := Eventually (step1 Host.exe) post src

/-- The stops of the proposed target. -/
def mayStop [Host] (_ : Runtime) (_ : Nat) (_ : BitVec 64) (_ : Nat) (_ out : MachineState) : Prop :=
  DispKit.ColdStop out ∨ out.pc = Kraken.label! resumeUnwindLabel

/-- **The stops of the run from `s0`**: a claim's stop that this run reaches, or a stop inside a setup that it calls. -/
def tiedStop [Host] (rt : Runtime) (Sr : Nat) (tb : BitVec 64) (tlsOff : Nat) (s0 out : MachineState) : Prop :=
  (Prep.JoinStop out ∧ DispKit.Runs Host.exe s0 out) ∨ DispKit.ColdStopIn (rt.withBudget Sr) tb tlsOff s0 out

/-- **The proposed P.08 for a relation `run` and stops `stop`.** -/
def PublicationRun [Host] (run : List Int64 → (MachineState → Prop) → MachineState → Prop)
    (stop : Runtime → Nat → BitVec 64 → Nat → MachineState → MachineState → Prop) : Prop :=
  ∀ (kp kx ko ke S Sr Sd Si Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (x : Input) (program : Program)
    (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData),
    Placed Prove.CpuProve.code kp → Placed Execute.ExecuteExecuteWith.code kx →
    Placed Execute.ExecuteExecuteOnce.code ko → Placed Prove.CpuProveExecution.code ke →
    PublicationCalleesPlaced → Execute.ExtraPlaced → PublicationEntry S σ tb tlsOff program bl m →
    PublicationCalls rt Sr Sd Si tb tlsOff → PublicationStack rt S Sr Sd Si Sl →
    x.RateOk → ValidInput x → Shim.StartProgram x program →
    Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m → Completed x program y es →
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    let exits := [retOf m, Host.addrOf (kp + 67)]
    run [retOf m, Host.addrOf (kp + 23)] (fun out ↦
      stop rt Sr tb tlsOff ⟨m, Host.addrOf kp⟩ out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ P ≥ y.1.pages, let e := publishedPages program y es P
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        run (Host.addrOf (ke + 69) :: exits) (fun layout ↦
          layout.pc = Host.addrOf (ke + 69) ∧ reg layout.data .rsi = reg m .rsi ∧
          reg layout.data .r8 = reg m .r8 ∧
          TranscriptSeedBytesAt x (reg layout.data .rsi) (reg layout.data .r8) layout.data.dmem ∧
          loc.progLen layout.data = prog.size ∧ loc.memLen layout.data = e.mem.len ∧
          (∀ i : Fin 6, (loc.rows layout.data)[i] = (Shim.ProveExec.rowCounts e.trace).getD i.val 0) ∧
          ∃ σL,
            ExecutionPacket rt σL (ProverAsm.Contract.Layout.execAt layout.data) (reg layout.data .rcx)
              e ks ebl kbl layout.data.dmem ∧
            ProgramPowersPreserved σ σL m.dmem layout.data.dmem ∧
            ProverAsm.Contract.Layout.LayoutOfFragPre rt (Sl + 8) σL loc layout.data ∧
            (ProverAsm.Contract.Bus.Callees.LayoutOfSpec rt Sl →
              ProverAsm.Contract.Layout.LayoutOfFragSpec rt (Sl + 8) Sl
                (Host.addrOf (ke + 69)) (Host.addrOf (ke + 118)) (Host.addrOf (ke + 112)) loc →
              run (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
                (next.pc = Host.addrOf (ke + 118) ∧ rspOf next.data = rspOf layout.data ∧
                  ProverAsm.Contract.Layout.LayoutOfFragOk rt (Sl + 8) σL loc layout.data next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.liveIn next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.program next.data = reg m .rsi ∧
                  BuildTranscriptSeedAt x (reg m .r8) next.data ∧
                  (reg next.data .r13).toNat = x.rho ∧ next.data.df = false ∧
                  (rspOf next.data).toNat % 16 = 0 ∧
                  ∃ σB, ProverAsm.Contract.Layout.FragRt rt (Sl + 8) σL σB (InRegions (loc.frame layout.data))
                      layout.data next.data ∧
                    ProverAsm.Contract.Layout.OwnFrame σB 2888 next.data ∧
                    RtPre rt (Sl + 8) σB next.data ∧
                    ProgramPowersPreserved σ σB m.dmem next.data.dmem ∧
                    BuildExecutionInputs rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl
                      prog e ks ebl kbl (loc.layoutRs layout.data)
                      layout.data next.data) ∨
                (next.pc = Host.addrOf (ke + 112) ∧
                  ProverAsm.Contract.Layout.LayoutOfFragErr rt (Sl + 8) σL loc layout.data next.data) ∨
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩

/-- With the frozen guard and stops it is the proposed target. -/
theorem run_guarded [Host] : PublicationRun Guarded mayStop ↔ P08ExecutionPublication := by
  unfold PublicationRun P08ExecutionPublication mayStop
  simp only [or_assoc]
  exact Iff.rfl

theorem Guarded.reaches [Host] {exits : List Int64} {post : MachineState → Prop} {src : MachineState} (h : Guarded exits post src) : reaches exits post src := by
  unfold Guarded at h
  unfold Proposed.reaches
  induction h with
  | done _ hp => exact .done _ hp
  | step s mid hs _ ih => exact .step _ mid hs.2.2.2 ih

theorem Guarded.mono [Host] {exits : List Int64} {p q : MachineState → Prop} {src : MachineState} (h : Guarded exits p src) (hpq : ∀ st, p st → q st) : Guarded exits q src := by
  unfold Guarded at h ⊢
  induction h with
  | done _ hp => exact .done _ (hpq _ hp)
  | step s mid hs _ ih => exact .step _ mid hs ih

/-- **The proposed P.08, for the end of the run, with the stops of this run.** No premise beside the target's. -/
theorem publication_tied [Host] : PublicationRun reaches tiedStop := by
  intro kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK hX hE hC hSt hrate hv hsp hpre hcomp
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, h1, h2, h3, H, hsh, hin, hfix, loaded⟩ := hE
  have hs : PublishStart rt tb tlsOff S x program bl x.rho σ H m :=
    publishStart_of_entry ⟨e1, e2, e3, e4, e5, e6, e7, H, hsh, hin⟩ hrate hpre hsh hin hfix (fun q hq ↦ (h1 q hq).1) (fun q hq ↦ (h1 q hq).2) h2 h3
  have f1 : Execute.ExecOnce.segRunFrame = 5136 := rfl
  have f2 : Execute.ExecOnce.frameSize = 2896 := rfl
  have f3 : drainFrame = 128 := rfl
  have f4 : Execute.SegRun.workerFrame = 2096 := rfl
  have f5 : Execute.WalkMem.walkFrame = 2688 := rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hSt
  have hRC := segRunCalls_of_publication hC (S := S) (Sl := Sl) ⟨b1, b2, b3, b4, by omega, b7⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' + Execute.ExecOnce.segRunFrame + Execute.ExecOnce.frameSize + 1024 + 672 = S := ⟨S - 9728, by omega⟩
  obtain ⟨Sc, rfl⟩ : ∃ Sc, Sd = Sc + Execute.SegRun.workerFrame := ⟨Sd - 2096, by omega⟩
  obtain ⟨km, hkm⟩ : ∃ k, Placed Execute.ExecuteMemMem.code k := hK _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨ks, hks⟩ : ∃ k, Placed Execute.SegmentsRun.code k := hK _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨m1, hser⟩ := hcomp.serial
  have henv : Execute.ExecOnce.EnvLookupSite rt (S' + Execute.ExecOnce.segRunFrame) tlsOff := envSite_of_frozen hC.env (by omega)
  have hs' : PublishStart (rt.withBudget Sr) tb tlsOff S x program bl x.rho σ H m := { hs with }
  have once := (Execute.ExecOnce.once_closed_in (S := S') (Block := Unit) hko hks hkm (onceCode_of_frozen hK hX) (segPlaced_of_frozen hK hX) hX hs' loaded hsp hv hser
    hRC hC.topo (envSite_budget henv) (by omega) b6 (by omega) (by omega)).tied ⟨m, Host.addrOf kp⟩ (G := tiedStop rt Sr tb tlsOff ⟨m, Host.addrOf kp⟩)
    (fun _ a b ↦ .inl ⟨a, b⟩) (fun _ a ↦ .inr a)
  have h := publication_of_once hkp hkx hke hs hC.df hC.memcpy (by omega) (by omega) b7 hv hsp hcomp (once_budget once)
  exact (DispKit.eventually_tied (h.mono fun _ ↦ Or.symm)).mono fun _ ↦ Or.symm

/-- **The proposed P.08, for the end of the run.** -/
theorem publication_eventually [Host] : PublicationRun reaches mayStop := by
  intro kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK hX hE hC hSt hrate hv hsp hpre hcomp
  refine Eventually.mono (publication_tied kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK hX hE hC hSt hrate hv hsp hpre hcomp) fun _ ↦ Or.imp_left ?_
  rintro (⟨h | h, -⟩ | h)
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl h.coldStop

/-- **The guard is more**: the proposed target gives the theorem that is proved. -/
theorem eventually_of_guarded [Host] (h : P08ExecutionPublication) : PublicationRun reaches mayStop := by
  intro kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK hX hE hC hSt hrate hv hsp hpre hcomp
  refine Eventually.mono (Guarded.reaches (run_guarded.2 h kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK hX hE hC hSt hrate hv hsp hpre hcomp))
    fun _ ↦ Or.imp_right ?_
  rintro ⟨a1, a2, a3, a4, P, hP, σO, ebl, kbl, b1, b2, b3, b4, b5, b6, hlay⟩
  refine ⟨a1, a2, a3, a4, P, hP, σO, ebl, kbl, b1, b2, b3, b4, b5, b6, fun hr ↦ Eventually.mono (Guarded.reaches (hlay hr)) ?_⟩
  rintro _ ⟨c1, c2, c3, c4, c5, c6, c7, σL, d1, d2, d3, hnext⟩
  exact ⟨c1, c2, c3, c4, c5, c6, c7, σL, d1, d2, d3, fun s1 s2 ↦ Guarded.reaches (hnext s1 s2)⟩

/-- **The frozen P.08 gives the proposed one**: the proposal asks no new fact of the code. It has more premises, one more stop, and leaves the number of pages open. -/
theorem guarded_of_frozen [Host] (h : Wave0.P08ExecutionPublication) : P08ExecutionPublication := by
  refine run_guarded.1 ?_
  intro kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK _ hE hC hSt hrate hv hsp hpre hcomp
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, -, -, H, hsh, hin, -, -⟩ := hE
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hSt
  refine Guarded.mono (h kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m hkp hkx hko hke hK ⟨e1, e2, e3, e4, e5, e6, e7, H, hsh, hin⟩ hC
    ⟨b1, b2, b3, b4, by omega, b7⟩ hrate hv hsp hpre hcomp) fun _ ↦ Or.imp .inl ?_
  rintro ⟨a1, a2, a3, a4, hrest⟩
  exact ⟨a1, a2, a3, a4, y.1.pages, Nat.le_refl _, hrest⟩

end ProverX64V3Clmul.Wave0.Proposed

#guard_axioms ProverX64V3Clmul.Wave0.Proposed.run_guarded
#guard_axioms ProverX64V3Clmul.Wave0.Proposed.publication_tied
#guard_axioms ProverX64V3Clmul.Wave0.Proposed.publication_eventually
#guard_axioms ProverX64V3Clmul.Wave0.Proposed.eventually_of_guarded
#guard_axioms ProverX64V3Clmul.Wave0.Proposed.guarded_of_frozen
