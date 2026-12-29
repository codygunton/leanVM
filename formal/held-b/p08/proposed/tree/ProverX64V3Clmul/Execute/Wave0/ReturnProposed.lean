import ProverX64V3Clmul.Execute.Wave0.Return
import ProverX64V3Clmul.Execute.ExtraPlaced
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Contract.Prove.PublishFacts

/-!
# The PROPOSED P.08 (x86-64)

The four definitions that the proposed `Return.lean` changes, word for word, in their own namespace beside the frozen file. All other names are the frozen ones.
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
private abbrev PublishedRun := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

private def Before [Host] (exits : List Int64) (post : MachineState → Prop) (src : MachineState) : Prop :=
  Eventually (fun st next ↦ st.pc ∉ exits ∧ ¬ AtStop st ∧
    ¬ ProverAsm.Statement.AtAllocFailure st ∧ step1 Host.exe st next) post src

/-- The published run with `P` pages of memory: the code reserves the page of each cell that a dispatch reaches. -/
abbrev publishedPages (program : Program) (y : WalkState GPow) (es : List Emit) (P : Nat) : PublishedRun := withPages (publishedRun program y es) P

structure PublicationStack (rt : Runtime) (S Sr Sd Si Sl : Nat) : Prop where
  runtimeBudget : rt.budget ≤ Sr
  serial : Sr + 1024 + 672 + 13176 ≤ S
  setup : Si + 1024 + 672 + 13176 ≤ S
  drain : Sd + drainFrame + 1024 + 672 + 13176 ≤ S
  worker : Sr + 2096 + 2800 + 3168 + 160 ≤ Sd
  once : Sr + 2960 ≤ Si
  layout : Sl + 3968 ≤ S

def PublicationEntry [Host] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (program : Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let V := ProverAsm.Contract.Prove.EntryImage.readyVocab tb (tb + addrOf workerIdDtpoffLabel) tlsOff σ m
  let objs := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]
  ProverAsm.Contract.Prove.EntryImage.ImageHere proveImage S σ tb tlsOff m ∧ σ.tls 0 = tb ∧
  (∀ r ∈ objs, ∀ q, InRange r.1 r.2 q →
    ¬ InRegions (ProverAsm.Contract.Prove.EntryImage.imageRegions proveImage tb) q) ∧
  GotApart (reg m .rsi) 216 ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
  (∀ r ∈ [(off (reg m .rsi) 184, 32), (reg m .r8, 48)], NoWrap r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧
  Shim.ProgramNew.TablesOk σ m S objs ∧
  (∀ q, InRange (reg m .rsi) 216 q → (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ InRange (reg m .rdi) 296 q) ∧
  GotApart (reg m .r8) 48 ∧
  (∀ q, InRange (reg m .r8) 48 q → ¬ InRange (reg m .rsi) 216 q ∧ ¬ InRange (reg m .rdi) 296 q) ∧
  ∃ H, ProverAsm.Contract.Prove.EntryImage.SharedAt V S σ H objs m ∧
    ProverAsm.Contract.Prove.EntryImage.InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m ∧
    (∀ q, HeldMem σ H q → ¬ InRegions proveImage.fixed q) ∧
    Execute.ExecOnce.ExecLoaded (fun q ↦ ProverAsm.Contract.Prove.EntryImage.callMine S m q ∨ HeldMem σ H q) σ m tb tlsOff

def P08ExecutionPublication [Host] : Prop :=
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
    Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦
      ProverX64V3Clmul.DispKit.ColdStop out ∨ out.pc = Kraken.label! resumeUnwindLabel ∨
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
        Before (Host.addrOf (ke + 69) :: exits) (fun layout ↦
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
              Before (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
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

end ProverX64V3Clmul.Wave0.Proposed
