module

public import ProverAsm.Contract.Prove.BuildCallsAt118
public import ProverAsm.Contract.Prove.Handoff.FromEntry
public import ProverAsm.Contract.Prove.Handoff.FromProve
public import ProverAsm.Contract.Prove.Handoff.PacketRun
public import ProverAsm.Contract.Prove.Handoff.PublishedArgs
public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.Handoff.RetainedAll
public import ProverAsm.Contract.Prove.Handoff.RetainedLate
public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.Handoff.WindowRun
public import ProverAsm.Contract.Prove.PacketsAt118
public import ProverAsm.Contract.Prove.ProgressAt118
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.ToOod
public import ProverAsm.Contract.Prove.WindowAt118
public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
public import ProverX64V3Clmul.Execute.ExecOnce.AllocOnlyOr
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.CallAllocOnly
public import ProverX64V3Clmul.Execute.ExecOnce.CallOr
public import ProverX64V3Clmul.Execute.ExecOnce.CallerAt
public import ProverX64V3Clmul.Execute.ExecOnce.ExecutionPath
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverX64V3Clmul.Execute.ExecOnce.FromCaller
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.LateProve
public import ProverX64V3Clmul.Execute.ExecOnce.LayoutOnRun
public import ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
public import ProverX64V3Clmul.Execute.ExecOnce.OnceNarrow
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.PoolItemAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach
public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
public import ProverX64V3Clmul.Execute.ExecOnce.ProveInOrder
public import ProverX64V3Clmul.Execute.ExecOnce.ProveOnPath
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsEach
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsLimit
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePages
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePublication
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRow
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunAlong
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunEach
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunExact
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunKnown
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOr
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunRoom
public import ProverX64V3Clmul.Execute.ExecOnce.ProveSteps
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWarm
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWitness
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
public import ProverX64V3Clmul.Execute.ExecOnce.RowsMasked
public import ProverX64V3Clmul.Execute.ExecOnce.RowsOr
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
public import ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinIn
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinLimit
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinNarrow
public import ProverX64V3Clmul.Execute.ExecOnce.SegLanes
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.ExecOnce.UnwrittenProve
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
public import ProverX64V3Clmul.Shim.StartK.OfLibrary
public import ProverX64V3Clmul.Shim.StartK.StartEndsOf

/-!
# Main's ends from the ends with `LibDf`

`LibDf rt S tb off`: `bcmp` and the two setups, called with the direction flag clear, return with it clear. Main's ends take
`DfKept` instead, that every step of the machine keeps the flag, or a library that has it (`ProveLibrary`, `ColdLibs`). Here
each end whose statement this change rewrites is stated again in main's words, `NAME_old`, and follows from the new `NAME` by
`from_libDf`: the new premises from main's (`ProveLibrary.toDf`, `ColdLibs.toDf`, `LibDf.of_contracts`, `BcmpSpecDf.of_kept`,
`PoolInitIn.of_spec`, `TopologyInitDfIn.of_kept`, `TopologyInitDfIn.of_in`), the others as they are.

**Where not.** The ends are those of nothinglost2's `RULES.txt` whose statement text this change rewrites, against fork main
`0c7e2cc0710d`: all but one are here. `progress_warm` is private on main and cannot be named from here. Ends whose text is
unchanged but that name one of the six structures whose fields this change rewrites (`MergeLib`, `FinishCalls`, `LaunchLib`,
`OnceLib`, `PlanSite`, `Merge.Callees`: their `DfKept` field is now a field with the flag) are not here: main's statement
names main's structure, which no longer exists, so it cannot be written in this tree. Under `DfKept` the old and the new
structure give each other, but that is not shown here.
-/

set_option linter.unusedVariables false
set_option linter.concreteInstances false

/-- Main's statement from the new theorem `n`: each premise of `n` is one of main's or comes from them with the flag. -/
macro "from_libDf " n:ident : tactic => `(tactic| (
  intros
  apply $n <;> first
    | assumption
    | exact ProverAsm.Contract.Prove.EntryImage.ProveLibrary.toDf ‹_›
    | exact ProverAsm.Contract.Prove.EntryImage.ColdLibs.toDf ‹_›
    | exact ProverX64V3Clmul.DispKit.LibDf.of_contracts ‹_› ‹_›
    | exact (ProverX64V3Clmul.DispKit.LibDf.of_contracts ‹_› ‹_›).withBudget
    | exact ⟨ProverAsm.Runtime.Topo.TopologyInitDfIn.of_kept ‹_› ‹_›, ProverX64V3Clmul.DispKit.PoolInitIn.of_spec ‹_› ‹_›⟩
    | exact ProverAsm.Runtime.BcmpSpecDf.of_kept ‹_› ‹_›
    | exact ProverX64V3Clmul.DispKit.PoolInitIn.of_spec ‹_› ‹_›
    | exact ProverAsm.Runtime.Topo.TopologyInitDfIn.of_kept ‹_› ‹_›
    | exact ProverAsm.Runtime.Topo.TopologyInitDfIn.of_in ‹_› ‹_›
    | exact ProverAsm.Runtime.Topo.TopologyInitDfIn.of_in (‹ProverAsm.Contract.Prove.EntryImage.ProveLibrary _ _ _ _ _ _ _›).df ‹_›))

-- ProverAsm.Contract.Prove.BuildCallsAt118

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall)

open ProverAsm.Model.End (HeapBlock)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


variable [Host]



section

variable {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {tb : BitVec 64} {tlsOff : Nat}



end


variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem fills_at_execution_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ FillStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf fills_at_execution

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.FromEntry

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Statement.Commit (off)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)

open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

open NativeRustc.ElfWitness (Sizes FlatSec)


public section



section

variable [Host] {cold : Option Nat} {rt : Runtime} {S T k unit cap tlsOff : Nat} {σ σ1 : RtState}
  {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches} {mx d m1 : MachineData}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {Block : Type}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}


local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem



variable {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)}
  {sp sq sv : FlatSec Instr ConstExpr} {Q : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop}



end




section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_packets_on_old [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (hX : RunsProg C x program) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (κ : Nat) (img : MemoryImage κ) (steps : Array Step),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) hold a m1) st := by
  from_libDf prove_execution_packets_on

theorem prove_execution_packets_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (hX : RunsProg C x program) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (κ : Nat) (img : MemoryImage κ) (steps : Array Step),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) hold a m1) st := by
  from_libDf prove_execution_packets

end


end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.FromProve

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Execution Blocks Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs)

open ProverX64V3Clmul.Shim (StartProgram)

open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_to_packets_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (honce : ∀ program, OnceRuns C Rel x program) (hX : ∀ program, StartProgram x program → RunsProg C x program) :
    Eventually (step1 Host.exe) (PacketsEnd C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_packets

end


end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.PacketRun

namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)

open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)

open ProverAsm.Statement.Commit (off)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverX64V3Clmul

open ProverAsm.Layout.X64.Build (BuildCode Callees1856)


public section


theorem packets_run_ends_old [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf packets_run_ends

theorem packets_run_old [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (PacketCuts rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf packets_run

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.PublishedArgs

namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel GPowTablesAt)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees Execution Blocks)

open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run frame_in scratch_ret)

open ProverX64V3Clmul.DispKit (Runs)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


section

variable [Kraken.Labels] {σ : RtState} {w d d' : DataMem} {H : BitVec 64 → Prop}



end


variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 σs σ σ1 : RtState} {m0 ms mx me d m1 : MachineData} {H : BitVec 64 → Prop}
  {HS : HoldSet} {S T off : Nat} {tb cell pool wp : BitVec 64} {sc : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat}



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_published_causes_old {Bs : HeapBlock → Prop} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ := by
  from_libDf prove_execution_published_causes

theorem prove_execution_published_old {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ := by
  from_libDf prove_execution_published

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.Retained

namespace ProverAsm.Contract.Prove.EntryImage


open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64

open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop

open ProverAsm.Commit.X64.Ood.Entry

open ProverAsm.Layout.X64.Build.Back

open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM


@[expose] public section



end


public section



section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}



end


namespace WarmStartAt

variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m m' : MachineData} {q : BitVec 64} {lines : Nat → BitVec 64 × Nat} {M : BitVec 64 → Prop}


local notation "cell" => tb + addrOf workerIdDtpoffLabel


section

variable (F : WarmStart rt₀ S σ tb tlsOff prog img steps a T pool wp sc m)

include F



end

end WarmStartAt




section

variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ σ' σd : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {a : BuildArgs} {T T₀ : Nat} {pool wp pool₀ wp₀ : BitVec 64} {sc sc0 : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness}
  {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64} {hold bs : List (BitVec 64 × Nat)}
  {m m1 m2 : MachineData} {q : BitVec 64} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {cold : Option Nat}


section

variable (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q iv pi p hold bs m m1) (t : TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList bs m m1)
  (F : WarmStartAt cold rt₀ S σ tb tlsOff prog img steps a T₀ pool₀ wp₀ sc0 m) (htb : sc.tbs 0 = tb)

include E t F htb



end



end


end


end ProverAsm.Contract.Prove.EntryImage


namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Commit.X64.Ood.Entry (LendOff)

open ProverAsm.Statement.Commit (off)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverX64V3Clmul


@[expose] public section



end


public section


variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop}



theorem packets_retained_old {Ep : MachineState → Prop} (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) (hu : ¬ (PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem)) :
    Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf packets_retained

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.RetainedAll

namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Statement.Commit (off)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverX64V3Clmul


public section



theorem packets_retained_all_ends_old [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf packets_retained_all_ends

theorem packets_retained_all_old [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Eventually (step1 Host.exe) (RetainedCuts rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf packets_retained_all

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.RetainedLate

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Commit.X64.Ood.Entry (OodStart)

open ProverAsm.Commit.X64.Keep (ImageSource)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


section

variable [Host] {rt : Runtime} {S k : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {M : BitVec 64 → Prop}



end


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_late_on_old [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (LateFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_late_on

theorem prove_execution_late_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (LateFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_late

end


end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.Window118

namespace ProverAsm.Contract.Prove.EntryImage


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF headPre_of headRepr_run scratch_ret frame_in)

open ProverX64V3Clmul.DispKit (Runs)

open LeanVM LeanVM.Prover


@[expose] public section



end


public section


section

variable [Kraken.Labels] {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {M : BitVec 64 → Prop} {d : DataMem}



end


variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 σs σ σ1 : RtState} {m0 ms mx me d m1 : MachineData} {H : BitVec 64 → Prop}
  {HS : HoldSet} {S S' T : Nat} {tb cell pool wp : BitVec 64} {off n unit : Nat} {sc : Scratches} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat}



end


end ProverAsm.Contract.Prove.EntryImage


namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF)

open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_retained_blocks_ends_on_old [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWithOf Ep Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_blocks_ends_on

theorem prove_execution_retained_blocks_ends_old {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWithOf Ep Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_blocks_ends

theorem prove_execution_retained_blocks_on_old [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_blocks_on

theorem prove_execution_retained_blocks_old {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_blocks

theorem prove_execution_retained_ends_on_old [CallShape] {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_ends_on

theorem prove_execution_retained_ends_old {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_ends

theorem prove_execution_retained_on_old [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained_on

theorem prove_execution_retained_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  from_libDf prove_execution_retained

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.Handoff.WindowRun

namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)

open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)

open ProverAsm.Statement.Commit (off)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverX64V3Clmul

open ProverAsm.Layout.X64.Build (Callees1856)

open ProverAsm.Layout.X64.Build.Back (StateWindow WindowCore windowRegions windowBase stackBuf)


public section



theorem window_run_old [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : WindowRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (WindowCut rt S k σ tb tlsOff a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  from_libDf window_run

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.PacketsAt118

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem packets_at_execution_causes_on_old [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st := by
  from_libDf packets_at_execution_causes_on

theorem packets_at_execution_causes_old {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st := by
  from_libDf packets_at_execution_causes

theorem packets_at_execution_on_old [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st := by
  from_libDf packets_at_execution_on

theorem packets_at_execution_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st := by
  from_libDf packets_at_execution

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.ProgressAt118

namespace ProverAsm.Contract.Prove.Handoff


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


variable [Host]



theorem progress_run_ends_old {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) : ProgressRunOf Ep rt S k σ tb tlsOff a m := by
  from_libDf progress_run_ends

theorem progress_run_old {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) : ProgressRun rt S k σ tb tlsOff a m := by
  from_libDf progress_run

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem progress_at_execution_causes_on_old [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf progress_at_execution_causes_on

theorem progress_at_execution_causes_old {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf progress_at_execution_causes

theorem progress_at_execution_on_old [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf progress_at_execution_on

theorem progress_at_execution_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf progress_at_execution

end


end ProverAsm.Contract.Prove.Handoff


-- ProverAsm.Contract.Prove.ProveToOod

namespace ProverAsm.Contract.Prove.EntryImage


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowInitVtableLabel)

open ProverAsm.Commit.X64.Keep (jobStack commitStack stack_eqs)

open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Execution Blocks Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.Shim (StartProgram CpuProvePreGot frameSize)

open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

open ProverX64V3Clmul.Shim.ProveExec (hF)

open ProverX64V3Clmul.Shim.CpuProve (AtCall)

open LeanVM LeanVM.Prover LeanVM.Parameters


@[expose] public section





section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}
    {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
  {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_ends_causes_on_old [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd Hm x) st := by
  from_libDf prove_execution_ends_causes_on

theorem prove_execution_ends_causes_old {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd Hm x) st := by
  from_libDf prove_execution_ends_causes

theorem prove_execution_ends_on_old [CallShape] (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd Hm x) st := by
  from_libDf prove_execution_ends_on

theorem prove_execution_ends_old (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd Hm x) st := by
  from_libDf prove_execution_ends

theorem prove_to_ood_causes_old
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_ood_causes

theorem prove_to_ood_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_ood

theorem prove_to_ood_first_causes_old
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    -- The first state of the process.
    (hI : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    -- The input.
    (I : ProveInput b x R)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0
    (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0) shimRepr Rel (runRepr Block)
          b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none
            m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb (tb + addrOf workerIdDtpoffLabel) off cd
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_ood_first_causes

theorem prove_to_ood_first_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    -- The first state of the process.
    (hI : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    -- The input.
    (I : ProveInput b x R)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0
    (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0) shimRepr Rel (runRepr Block)
          b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none
            m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb (tb + addrOf workerIdDtpoffLabel) off cd
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_ood_first

end


end


end ProverAsm.Contract.Prove.EntryImage


-- ProverAsm.Contract.Prove.ToOod

namespace ProverAsm.Contract.Prove.EntryImage


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (GPowTablesAt)

open ProverAsm.Commit.X64.Keep (ImageSource jobStack commitStack)

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Execution Blocks Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs)

open ProverX64V3Clmul.Runtime (holeRt)

open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run)

open LeanVM LeanVM.Prover LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction


@[expose] public section



end


public section


variable {cold : Option Nat} [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {Block : Type}
  {C : Callees (EntryTypes RunTrace Block)} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {mx : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}


local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem



theorem prove_execution_to_build_causes_on_old [CallShape] {Sf Sl Sr Sd S2 Sm Si : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_build_causes_on

theorem prove_execution_to_build_causes_old {Sf Sl Sr Sd S2 Sm Si : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_build_causes

theorem prove_execution_to_build_on_old [CallShape] {Sf Sl Sr Sd S2 Sm Si : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_build_on

theorem prove_execution_to_build_old {Sf Sl Sr Sd S2 Sm Si : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_build

theorem prove_execution_to_ood_causes_on_old [CallShape] {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_causes_on

theorem prove_execution_to_ood_causes_old {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_causes

theorem prove_execution_to_ood_on_old [CallShape] {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_on

theorem prove_execution_to_ood_old {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood

theorem prove_execution_to_ood_shared_causes_on_old [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_shared_causes_on

theorem prove_execution_to_ood_shared_causes_old {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_shared_causes

theorem prove_execution_to_ood_shared_on_old [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_shared_on

theorem prove_execution_to_ood_shared_old {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  from_libDf prove_execution_to_ood_shared

end


end ProverAsm.Contract.Prove.EntryImage


-- ProverAsm.Contract.Prove.WindowAt118

namespace ProverAsm.Contract.Prove.Handoff


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (RunCode)

open ProverAsm.Model.End (HeapBlock)

open ProverX64V3Clmul.Shim.ProveExec (hF)

open NativeRustc.ElfWitness (Sizes FlatSec)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem window_at_execution_old (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ WindowStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  from_libDf window_at_execution

end


end ProverAsm.Contract.Prove.Handoff


-- ProverX64V3Clmul.Execute.ExecOnce.AfterError

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Contract.Layout (TablesBuilt)

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverAsm.Model.End (EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)

open ProverX64V3Clmul.DispKit (Runs RunsBy eventually_runsBy)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc keysCell startWrites)


@[expose] public section



end


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M X : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr} {σ σ' : RtState}
  {m m' : MachineData}



section

variable {rt : Runtime} {σ1 σ2 : RtState} {m1 m2 : MachineData} {S n : Nat}



end



end



theorem prove_after_error_old [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So : Nat} {t : Option GPowHdr} {Block : Type}
    {C₀ : Callees (EntryTypes RunTrace Block)} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (I : LegalCall b x R tb cell off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hlk : ExecLink) (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ RunsBy Host.exe (CallsCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st ∧
      (CallsCpuProve b tb cell off (callMem tb M t) x st ∨ AllocAbort st ∨ (ReturnK C₀ b tb x st ∧
      ∃ σ t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧ KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧
        (∀ c ∈ b.σ₀.live, c ∈ σ.live ∧ ((∃ q, InRange c.1 c.2 q ∧ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) →
          ∀ q, InRange c.1 c.2 q → ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q)) ∧
        (∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧
        ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt →
        CallerKeeps b.rt σ tb (withTables M st.data.dmem) t' st.data b'.σ₀ b'.m0 → Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q →
          ¬ KeptByte σ tb (withTables M st.data.dmem) t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb cell off (withTables M st.data.dmem) t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧
          ∀ q, withTables M st.data.dmem q → ¬ InRegions execOnly.readOnly q))) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_after_error

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.AllocOnlyOr

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf SetupStopIn runs_steps eventually_runsBy)

open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverAsm.Runtime.X64 (AllocExact StopsInj)

open scoped List


public section


variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {ex : Execution x.prog}



theorem prove_run_allocOnly_or_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ ((RunOut .alloc AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ∨
      ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_allocOnly_or

theorem prove_run_allocOnly_exact_or_old
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ ((RunOut .alloc AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q)) ∨
      ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_allocOnly_exact_or

theorem prove_warm_or_old
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (WarmEnd C₀ b tb off cd M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_warm_or

theorem prove_fault_allocOnly_or_old {pc : Nat} {f : Exec.Fault}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx' : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ E' st)
      ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_allocOnly_or

theorem prove_call_allocOnly_or_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q))
      ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_allocOnly_or

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.AnyCall

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)

open ProverAsm.Statement (OutRegion)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr TableMem)


open ProverAsm.Model.Execute (ExecError)

open ProverAsm.Statement (faultStatus)


open ProverAsm.Model.Trace (RowSet record)

open ProverX64V3Clmul.DispKit (Steps runs_steps namedLeg)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open scoped List


@[expose] public section



end


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_rate_old {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) (hρ : ¬ x.RateOk) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_rate

theorem prove_call_if_old {Ln : Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_if

theorem prove_call_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call

theorem prove_call_closed_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_closed

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.CallAllocOnly

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)

open ProverAsm.Statement (OutRegion)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr TableMem)


open ProverAsm.Model.Execute (ExecError)

open ProverAsm.Statement (faultStatus)


open ProverAsm.Model.Trace (RowSet record)

open ProverX64V3Clmul.DispKit (Steps runs_steps namedLeg)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open scoped List

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64

open ProverAsm.Statement (faultStatus)

open ProverX64V3Clmul.DispKit (Runs RunsBy Steps eventually_runsBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Runtime (holeRt)


@[expose] public section



end


public section


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {pc : Nat} {f : Exec.Fault} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_fault_allocOnly_old {pc : Nat} {f : Exec.Fault}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx' : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_allocOnly

theorem prove_call_allocOnly_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEndAlloc Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_allocOnly

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.CallOr

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy Steps runs_steps eventually_runsBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr)

open scoped List


public section


variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_to_call_or_old {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) :
    Eventually (step1 Host.exe) (fun st ↦ ((((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st)) ∨ E' st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_call_or

theorem prove_fault_if_or_old {Ln : Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ ((Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_if_or

theorem prove_fault_or_old {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEnd C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_or

theorem prove_fault_closed_or_old {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEndClosed C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_closed_or

theorem prove_rate_or_old {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) (hρ : ¬ x.RateOk) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_rate_or

theorem prove_call_if_or_old {Ln : Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧
      (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_if_or

theorem prove_call_or_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_or

theorem prove_call_closed_or_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_call_closed_or

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.CallerAt

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {M : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb cell pool wp : BitVec 64} {off S T : Nat} {sc : Scratches}
  {t : Option GPowHdr} {a : BuildArgs} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}



end


public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_caller_kept_ends_old {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (KeptEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_caller_kept_ends

theorem prove_caller_kept_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (KeptEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_caller_kept

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ExecutionPath

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Runtime ProverX64V3Clmul.Runtime

open ProverAsm.Statement (ValidInput)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)

open ProverAsm.Model.End (HeapBlock ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.DispKit (NoneYet OrOff SetupsEnd Trace TopoOwn PoolOwn)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open scoped List


@[expose] public section



end


public section


variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ef Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_execution_path_ends_old {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    ProvePath r Block Et Ep kp ke k ks kw b tb off S R M t (PoolSetupStartAt Ep r b ke tb off x) x ∨
      (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) ∧ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k := by
  from_libDf prove_execution_path_ends

theorem prove_execution_path_old {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ProvePath r Block (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) kp ke k ks kw b tb off S R M t (PoolSetupStartAt (PoolOwn r b.rt tb off) r b ke tb off x) x ∨
      (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) ∧ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k := by
  from_libDf prove_execution_path

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.FaultProve

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)

open ProverAsm.Statement (OutRegion)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr TableMem)


open ProverAsm.Model.Execute (ExecError)

open ProverAsm.Statement (faultStatus)


@[expose] public section



end


public section


section

variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}



end



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}



theorem prove_to_call_of_old {So kd kh : Nat} (hkd : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code kd) (hkh : Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code kh) (c3 : ExtraPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ ((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_call_of

theorem prove_to_call_old {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ ((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_call

theorem prove_fault_if_old {Ln : Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_if

theorem prove_fault_old {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (FaultEnd C₀ b tb off S M t x pc f) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault

theorem prove_fault_closed_old {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (FaultEndClosed C₀ b tb off S M t x pc f) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_fault_closed

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.FromCaller

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (callerShape shimShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (CpuProvePreGot ProgramApart StartProgram)


public section


section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_from_caller_old
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall callerShape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (@ProgramEnd callerShape _ Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd S (fun _ ↦ H) x _ Rp) ⟨m, Host.addrOf k⟩ := by
  from_libDf prove_from_caller

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.FromProgram

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr shimShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (CpuProvePreGot ProgramApart StartProgram)


@[expose] public section



end


public section


section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off : Nat}
  {H : BitVec 64 → Prop} {m : MachineData}



end


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop}



end


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd : Nat} {Hm : DataMem → BitVec 64 → Prop} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



end


section

variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_from_program_on_old [shape : CallShape]
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd S (fun _ ↦ H) x Rp) ⟨m, Host.addrOf k⟩ := by
  from_libDf prove_from_program_on

theorem prove_from_program_old
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shimShape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd S (fun _ ↦ H) x Rp) ⟨m, Host.addrOf k⟩ := by
  from_libDf prove_from_program

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.LateProve

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back_from afterProve_ended)

open ProverAsm.Statement (OutRegion)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr TableMem)


@[expose] public section



open Classical in


end


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr}
  {σ' σ : RtState} {m1 m' mc : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {q : BitVec 64}



end


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_late_error_causes_or_old {E' : MachineState → Prop}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ LateEndOf Lc C₀ b tb off cd S M t x st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_late_error_causes_or

theorem prove_late_error_or_old {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ LateEnd C₀ b tb off cd S M t x st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_late_error_or

theorem prove_late_error_causes_old
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (LateEndOf Lc C₀ b tb off cd S M t x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_late_error_causes

theorem prove_late_error_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (LateEnd C₀ b tb off cd S M t x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_late_error

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.LayoutOnRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy Trace)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_layout_on_old {r : Nat → MachineState}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- One execution from Prove's entry.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ i, (ReturnK C₀ b tb x (r i) ∨ AllocAbort (r i) ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r i) ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (r i))) ∨
      AtPublishedEntry Block b tb cell off (callMem tb M t) x (r i) ∧ ThroughLayout r b.rt (execStack b) cd (r i).data i := by
  from_libDf prove_layout_on

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun

namespace ProverX64V3Clmul.Execute.SegRun.Top


open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Model.Execute (WalkState Plan)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (LinksBy)

open ProverX64V3Clmul.DispKit (LegRead)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial

open scoped List


@[expose] public section



end


public section



section

variable [Host] {F : LegRead} {ws : Bool} {Stop : MachineState → Prop} {off : Nat} {End End' : List MachineState → Prop} {L : List MachineState}



end


end


end ProverX64V3Clmul.Execute.SegRun.Top


namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (OnPath namedLeg)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn PassesOn.linked)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_links_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_links

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.OnceClosed

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Statement (AtAllocFailure)

open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn ColdStopIn setupStops_cold setupStops_tied eventually_tied)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)

open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)



public section



variable [Host] {Stp : MachineState → Prop} {K : WalkMem.MemWalkKit} {rt : Runtime} {S b : Nat} {plan : ProverAsm.Model.Execute.Plan} {s : WalkState GPow}



theorem segRun_closed_at_pool_on_old [CallShape] {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.PlanStops J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_at_pool_on

theorem segRun_closed_at_pool_old {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.PlanStops J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_at_pool

theorem segRun_closed_at_on_old [CallShape] {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.PlanStops J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_at_on

theorem segRun_closed_at_old {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.PlanStops J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_at

theorem segRun_closed_tight_pool_on_old [CallShape] {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.KitStops SegRun.Top.FewKit J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_tight_pool_on

theorem segRun_closed_tight_pool_old {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.KitStops SegRun.Top.FewKit J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_tight_pool

theorem segRun_closed_tight_on_old [CallShape] {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.KitStops SegRun.Top.FewKit J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_tight_on

theorem segRun_closed_tight_old {J Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hJ : SegRun.Top.ClaimStops J Stp)
    (hT : SegRun.Top.KitStops SegRun.Top.FewKit J Stp (rt.withBudget Sl) off Sc (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_tight

theorem segRun_closed_pool_on_old [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_pool_on

theorem segRun_closed_pool_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_pool

theorem segRun_closed_on_old [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_on

theorem segRun_closed_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed

theorem once_closed_seg_old {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off)
    (hseg : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_closed_seg

theorem once_closed_in_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) :
    OnceStops (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) tb off (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_closed_in

theorem once_closed_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, SegRun.Top.Prep.JoinStop st → Stp st) (j2 : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_closed

section

variable {Trace Block : Type} {V : ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block}
  {tb : BitVec 64} {off : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}



end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput AtAllocFailure)

open ProverAsm.Model.End

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState ExecError)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.DispKit (Runs Returned SetupStops SetupStopIn setupStops_abort eventually_runsBy)

open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)


@[expose] public section



end


public section


section

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat}
  {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}



end


section

variable [Host] {rt : Runtime} {S : Nat}



theorem once_tied_fault_on_old [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st ∨ LanesLost e s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault_on

theorem once_tied_fault_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st ∨ LanesLost e s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault

theorem once_tied_fault_closed_on_old [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopLanes AtStop (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault_closed_on

theorem once_tied_fault_closed_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopLanes AtStop (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault_closed

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput AtAllocFailure)

open ProverAsm.Model.End

open ProverAsm.Model.End.Repr (shimRepr shimRepr_laws)

open ProverAsm.Model.Execute (WalkState ExecError)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.DispKit (Runs Returned SetupStops SetupStopIn setupStops_ends eventually_runsBy SetupStopOf SetupsEnd)

open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

open ProverAsm.Model.Segments (eventsFit)


public section


variable [Host] {rt : Runtime} {S : Nat}



theorem segRun_closed_lanes_narrow_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hf : eventsFit x.adv = true) (hst : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) :
    SegRunInLanes Stp (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCallsTight (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0) := by
  from_libDf segRun_closed_lanes_narrow

theorem once_tied_fault_ends_old {Et Ep : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hfit : eventsFit x.adv = true) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (ProverX64V3Clmul.Runtime.AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault_ends

theorem once_tied_fault_narrow_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hfit : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (ProverX64V3Clmul.Runtime.AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_fault_narrow

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.OnceNarrow

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (eventsFit)

open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn setupStops_abort)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section


variable [Host] {rt : Runtime} {S : Nat}



theorem segRun_closed_narrow_pool_on_old [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_narrow_pool_on

theorem segRun_closed_narrow_pool_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_narrow_pool

theorem segRun_closed_narrow_on_old [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_narrow_on

theorem segRun_closed_narrow_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) (hf : eventsFit x.adv = true)
    (hst : ∀ st, AllocAbort st → Stp st) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtTight Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_narrow

theorem once_tied_narrow_on_old [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hf : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_narrow_on

theorem once_tied_narrow_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hf : eventsFit x.adv = true) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_narrow

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.OnceTied

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (Region)

open ProverAsm.Model.Execute (Plan WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.DispKit (Runs StopsIn Returned SetupStopIn SetupStopOf SetupsEnd setupStops_ends eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW)

open ProverX64V3Clmul.Runtime (AllocAbort)



public section


variable [Host] {rt : Runtime} {S : Nat}



theorem once_tied_exact_on_old [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_exact_on

theorem once_tied_exact_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_exact

theorem once_tied_on_old [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied_on

theorem once_tied_old {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  from_libDf once_tied

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.PoolAtRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall CallArgs kindOf)

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs SetupStopIn)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

open Wave0.Runtime


@[expose] public section



end


public section



theorem pool_at_run_causes_old [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf pool_at_run_causes

theorem pool_at_run_old [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf pool_at_run

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.PoolItemAtRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)

open ProverX64V3Clmul.Shim

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)

open Wave0.Runtime


@[expose] public section



end


public section


variable [Host]



section

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc So cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {Hm : DataMem → BitVec 64 → Prop} {st : MachineState}



theorem item_at_run_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (PoolItemEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf item_at_run

theorem item_at_run_first_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb (tb + addrOf workerIdDtpoffLabel) off) ∧
      Eventually (step1 Host.exe) (PoolItemEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp)
        ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf item_at_run_first

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open ProverAsm.Commit.X64.Ood.Entry (LendOff)

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Commit (off)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (RunTo SetupStop OwnEnd OwnEnd.from PoolInitIn Trace EachTrace Runs TopoOwn PoolOwn OrOff Visits CanIn namedLeg)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.map)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


@[expose] public section



end


public section


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H H' M : BitVec 64 → Prop} {σ σ0 σd σb : RtState} {m0 m cut : MachineData} {tb : BitVec 64} {tlsOff cd S : Nat} {t : Option Hints.GPowHdr}
  {a : BuildArgs} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {Z R : BitVec 64 → Prop} {buf : BitVec 64} {n unit cap : Nat} {f : MachineState}



end


section

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {tlsOff cd S k ks ke : Nat} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {M : BitVec 64 → Prop}
  {t : Option Hints.GPowHdr} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {D L : List MachineState} {W Et Ep At : MachineState → Prop} {Lc : LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {C₀ : Callees (EntryTypes RunTrace Block)}


end


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_build_each_ends_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `start`'s contract at Prove's call. It has no end for a refused request for random bytes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ False) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    BuildOrEnd md C₀ b tb off cd M t x Rp r := by
  from_libDf prove_build_each_ends

theorem prove_build_each_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`. It has no end for a refused request for random bytes.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    BuildOrEnd md C₀ b tb off cd M t x Rp r := by
  from_libDf prove_build_each

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveFirst

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section





section

variable [Kraken.Labels] {I J K : Image} {R R' : BitVec 64 → Prop} {σ : RtState} {tb buf : BitVec 64} {off n unit cap : Nat} {m : MachineData}



end




section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat}
  {t : Option ProverX64V3Clmul.Hints.GPowHdr}



variable {Sw S Sc cd : Nat} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_published_first_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file. `hg`: the vtable of `TABLES`' `Once`.
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The first state of the process: the loaded image and the statics' first values. The input, the stack and the heap.
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S
      (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_first

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveInOrder

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState planNew)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.TranscriptTier (Region)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs OnPath Can SetupStops SetupStopIn SetupStopOf SetupsEnd setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)

open scoped List


open ProverX64V3Clmul.Execute.SegRun.Top (JoinedCut GoesOn)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_inOrder_ends_old {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off) {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrderOf W Et Ep Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_inOrder_ends

theorem prove_inOrder_of_old {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_inOrder_of

theorem prove_inOrder_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_inOrder

theorem prove_inOrder_first_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_inOrder_first

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveOnPath

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState planNew)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.TranscriptTier (Region)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs OnPath Can CanIn ChainKind SetupStops SetupStopIn SetupStopOf SetupsEnd setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath dispatch_onPath_in)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)

open scoped List


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_onPath_ends_old {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off) {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOnOf W Et Ep Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_onPath_ends

theorem prove_onPath_of_old {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_onPath_of

theorem prove_onPath_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_onPath

theorem prove_onPath_first_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveOn AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_onPath_first

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePackets

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_to_published_entry_ends_old {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (UpToEntryOf W Et Ep E C₀ b tb cell off S (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_published_entry_ends

theorem prove_published_ends_old {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_ends

theorem prove_to_published_entry_called_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtPublishedEntry Block b tb cell off (callMem tb M t) x st ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨
      ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
        (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_published_entry_called

theorem prove_to_published_entry_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtPublishedEntry Block b tb cell off (callMem tb M t) x st ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨
      ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_published_entry

theorem prove_published_or_old {E : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_or

theorem prove_published_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published

theorem prove_published_setups_old {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEndOf (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_setups

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsEach

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Commit (off)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Trace Runs TopoOwn PoolOwn OrOff Visits namedLeg)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_packets_each_ends_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `start`'s contract at Prove's call. It has no end for a refused request for random bytes.
    (hstart : StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ False) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    PlacesOrEnd md C₀ b tb off cd M t x Rp r := by
  from_libDf prove_packets_each_ends

theorem prove_packets_each_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`. It has no end for a refused request for random bytes.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    PlacesOrEnd md C₀ b tb off cd M t x Rp r := by
  from_libDf prove_packets_each

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePacketsLimit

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

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_published_limit_ends_old {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that this run makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEndLimit W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_limit_ends

theorem prove_published_limit_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEndLimit AtStop AtStop AtStop C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_published_limit

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePages

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_pages_called_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PagesEndCalled C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_pages_called

theorem prove_pages_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PagesEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_pages

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePasses

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState planNew)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.TranscriptTier (Region)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Steps Can CanIn ChainKind SetupStops SetupStopIn SetupsEnd setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.first)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)

open scoped List


open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section



variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}


theorem prove_passes_causes_in_old {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  from_libDf prove_passes_causes_in

theorem prove_passes_causes_old {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      Can ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  from_libDf prove_passes_causes

theorem prove_passes_can_in_old {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep LayoutCause N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  from_libDf prove_passes_can_in

theorem prove_passes_can_old {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      Can ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep LayoutCause N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  from_libDf prove_passes_can

theorem prove_passes_of_old {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_passes_of

theorem prove_passes_stops_old {Sp : MachineState → Prop}
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hstart : StartEnds Sp shimRepr b tb x R)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePassesOf firstLeg true .any AtStop AtStop AtStop LayoutCause PagesFrom Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_passes_stops

theorem prove_passes_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_passes

theorem prove_passes_first_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_passes_first

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProvePublication

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.Shim.ProveExec (headPre_of headRepr_run)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)


public section



section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_publication_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublicationEnd C₀ b tb cell off kp cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_publication

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRow

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Runtime ProverX64V3Clmul.Runtime

open ProverAsm.Statement (ValidInput)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverAsm.Model.End (HeapBlock ReplayFacts)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace TopoOwn PoolOwn PoolSet)

open scoped List


public section


variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}



theorem prove_call_row_ends_old {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {i : Nat}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ValidInput x)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- A call of `cpu::prove` on `r`, at a rate that is taken.
    (Q : CallPlace r b tb off R M t x i c σ program bl m) (hρ : x.RateOk) :
    CallRow r Block Et Ep (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S (callMem tb M t) (ProveBack r b tb off M t x) (PoolStartRow Ep r b ke tb off x) x σ program bl m c := by
  from_libDf prove_call_row_ends

theorem prove_call_row_old {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {i : Nat}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ValidInput x)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- A call of `cpu::prove` on `r`, at a rate that is taken.
    (Q : CallPlace r b tb off R M t x i c σ program bl m) (hρ : x.RateOk) :
    CallRow r Block (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S (callMem tb M t) (ProveBack r b tb off M t x) (PoolStartRow (PoolOwn r b.rt tb off) r b ke tb off x) x σ program bl m c := by
  from_libDf prove_call_row

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (EachTrace Runs Steps Can CanIn ChainKind namedLeg firstLeg SetupsEnd setupsEnd_of)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


@[expose] public section



end


public section


section

variable [Host] {off : Nat} {End : List MachineState → Prop} {L : List MachineState}


variable {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {cd S k ke : Nat} {H : BitVec 64 → Prop} {Ep : MachineState → Prop} {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog}
  {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {D : List MachineState}



end


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_causes_each_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    EachTrace ⟨b.m0, Host.addrOf b.k⟩ (RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp) := by
  from_libDf prove_run_causes_each

theorem prove_run_causes_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_causes

theorem prove_run_ends_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut md W Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_ends

theorem prove_run_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run

theorem prove_run_alloc_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_alloc

theorem prove_run_setups_old {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_setups

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunAlong

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit

open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}


variable {Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop}



theorem prove_run_along_old {e : Nat → MachineState}
    -- One modeled execution from Prove's entry.
    (he : Trace e) (he0 : e 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads at each entry of it on `e`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (e p).pc = Kraken.label! poolInitLabel → TopologyAt T (e p).data.dmem → T < threadCap) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ n, Met e (fun L ↦ RunOut md (fun st ↦ AtStop st ∨ OrOff (TopoOwn e b.rt tb) e st ∨ OrOff (SetupEndOn kl W b.rt tb off e) e st) (OrOff (TopoOwn e b.rt tb) e) (OrOff (SetupEndOn kl W b.rt tb off e) e) LayoutCause C₀ b tb off cd S k ks ke M t x Rp L ∧
      ∀ q ∈ L, RunStop md (OrOff (TopoOwn e b.rt tb) e) (OrOff (SetupEndOn kl W b.rt tb off e) e) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md (TopoOwn e b.rt tb) (SetupEndOn kl W b.rt tb off e) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n := by
  from_libDf prove_run_along

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunEach

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (EachTrace Trace Met Runs Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_each_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, Met r (RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp) n := by
  from_libDf prove_run_each

theorem prove_run_allocOnly_each_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, Met r (RunOut .alloc AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t x Rp) n := by
  from_libDf prove_run_allocOnly_each

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunExact

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf Can namedLeg firstLeg SetupsEnd setupsEnd_of)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


open ProverAsm.Runtime.X64 (AllocExact StopsInj allocAbort_exact allocationStop_exact failStop_exact)


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_allocOnly_exact_old
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
        Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop ProverAsm.Contract.Prove.EntryImage.AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_allocOnly_exact

theorem prove_run_fit_exact_old
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
        Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ∨
        ∃ d, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf LayoutCause b.rt (execStack b) cd d q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_fit_exact

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunKnown

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps OrUnmet PoolInitIn.up FewThreads KnownEnd poolInitIn_known)

open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}



theorem prove_run_pool_causes_old {E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The setup's contract with its ends named, at the library's stack. It is added to the trusted contracts of the library (`B`), not in their place.
    (hP : ProverX64V3Clmul.DispKit.PoolInitIn (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) b.rt b.rt.budget tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop E' Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_pool_causes

variable {Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop}



theorem prove_run_pool_old {E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The setup's contract with its ends named, at the library's stack. It is added to the trusted contracts of the library (`B`), not in their place.
    (hP : ProverX64V3Clmul.DispKit.PoolInitIn (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) b.rt b.rt.budget tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet E' ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop E' LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_pool

theorem prove_run_known_causes_old
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_known_causes

theorem prove_run_known_old
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop (KnownEnd kl W ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_known

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf Can namedLeg firstLeg SetupsEnd setupsEnd_of)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_limit_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut (.limit x.adv) AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_limit

theorem prove_run_fit_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_fit

theorem prove_run_allocOnly_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc AtStop AtStop AtStop ProverAsm.Contract.Prove.EntryImage.AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop AtStop ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf AtStop AtStop b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf AtStop (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_allocOnly

theorem prove_run_allocOnly_setups_old {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_allocOnly_setups

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunOr

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (EachTrace Steps CanIn namedLeg SetupsEnd)

open ProverX64V3Clmul.Runtime (AllocAbort)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_causes_or_each_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    EachTrace ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L ∨ ∃ q ∈ L.tail, E' q) := by
  from_libDf prove_run_causes_or_each

theorem prove_run_causes_or_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_causes_or

theorem prove_run_or_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_or

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (EachTrace Trace Met Runs Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of OrOff TopoOwn PoolOwn setupsEnd_own Names)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_ends_on_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Lc : LayoutEnds} {Et Ep : MachineState → Prop} (hLc : HasAlloc Lc)
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups on `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    ∃ n, Met r (fun L ↦ RunOut md (fun st ↦ AtStop st ∨ OrOff Et r st ∨ OrOff Ep r st) (OrOff Et r) (OrOff Ep r) Lc C₀ b tb off cd S k ks ke M t x Rp L ∧
      ∀ q ∈ L, RunStop md (OrOff Et r) (OrOff Ep r) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n := by
  from_libDf prove_run_ends_on

theorem prove_run_own_old {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, Met r (fun L ↦ RunOut md (fun st ↦ AtStop st ∨ OrOff (TopoOwn r b.rt tb) r st ∨ OrOff (PoolOwn r b.rt tb off) r st) (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) AllocCause C₀ b tb off cd S k ks ke M t x Rp L ∧
      ∀ q ∈ L, RunStop md (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n := by
  from_libDf prove_run_own

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveRunRoom

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf OrUnmet FewThreads IdsLeft RoomEnd poolInitIn_room)

open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}

variable {Sp S0 k0 k1 kl St lib : Nat} {A : Attrs} {K : PthreadKeys} {W : MachineState → Prop}



theorem prove_run_room_causes_old
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_room_causes

theorem prove_run_room_alloc_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .alloc (fun st ↦ AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        AllocAbort q ∨ SetupStopOf AtStop (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨ ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧
          PoolStopInOf (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_room_alloc

theorem prove_run_room_old
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- `POOL`'s setup: few threads and ids left in each possible run, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : FewThreads ⟨b.m0, Host.addrOf b.k⟩) (hids : IdsLeft ⟨b.m0, Host.addrOf b.k⟩) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off A K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut md (fun st ↦ AtStop st ∨ OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩ st) AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop md AtStop (OrUnmet (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q →
        RunStop md AtStop (RoomEnd kl W ⟨b.m0, Host.addrOf b.k⟩) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_room

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveSteps

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState planNew)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.TranscriptTier (Region)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Can SetupStops SetupStopIn SetupsEnd setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)

open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)

open ProverX64V3Clmul.Execute.SegRun.Top (FinishOr)

open scoped List


open ProverX64V3Clmul.Execute.SegRun.Top (JoinedCut GoesOn)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section


section

variable [Kraken.Labels] {Block : Type} {N N' : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {V : ExecVocab} {R : EntryImage.OnceRel RunTrace Block} {rt : Runtime} {S : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop}
  {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}



end


section

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd S k ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {L D : List MachineState}


end


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_steps_of_causes_old {Sp : MachineState → Prop} {W Et Ep : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveStepsOf W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_steps_of_causes

theorem prove_steps_of_ends_old {Sp : MachineState → Prop} {W Et Ep : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveStepsOf W Et Ep LayoutCause N Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_steps_of_ends

theorem prove_steps_of_old {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `StartSpecAlloc` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveSteps Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_steps_of

theorem prove_steps_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveSteps AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_steps

theorem prove_steps_first_old
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveSteps AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_steps_first

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveWarm

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Layout.X64.Build.S4 (FillsTo)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of)

open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open scoped List


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_run_warm_old
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .alloc AtStop (fun _ ↦ False) (fun _ ↦ False) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_warm

theorem prove_run_cold_old
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      RunOut .alloc AtStop (fun st ↦ PoolUninit b.m0.dmem ∧ AtStop st) (fun st ↦ PoolUninit b.m0.dmem ∧ AtStop st) AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_run_cold

theorem prove_warm_old
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ WarmEnd C₀ b tb off cd M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_warm

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.ProveWitness

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Trace (Emit)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverAsm.Contract.Prove (WitnessKept)


@[expose] public section



end


public section



variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem prove_witness_kept_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (WitnessEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_witness_kept

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Runtime ProverX64V3Clmul.Runtime

open ProverAsm.Statement (ValidInput faultStatus)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Execute (WalkState ExecError)

open ProverAsm.Model.Orch (Callees Execution)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)

open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (NoneYet OrOff PoolOwn SetupEndOn SetupsEnd TopoOwn Trace)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)


@[expose] public section



end


public section


variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {y : WalkState GPow} {es : List Emit}



theorem prove_late_return_old {So : Nat} {f : MachineState} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    (hf : CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (callMem tb M t m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m f) :
    Eventually (step1 Host.exe) (fun st ↦ LateStatus (serialExec (Block := Block) program y es) program b.outp st.data ∧ (CallStatus x b.outp st.data → ErrorBack b tb off M t x st)) f := by
  from_libDf prove_late_return

theorem prove_fault_return_old {So : Nat} {f : MachineState} {e : ExecError} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    (hf : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (callMem tb M t m.dmem) x program e m f) :
    Eventually (step1 Host.exe) (fun st ↦ (ProverAsm.Statement.status st.data = e.fault.code ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 e.pc) ∧ (CallStatus x b.outp st.data → ErrorBack b tb off M t x st)) f := by
  from_libDf prove_fault_return

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.RowsMasked

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (OnPath Runs SetupStopIn namedLeg)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites startEnds_masked)

open Wave0.Runtime

open scoped List


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem pool_at_run_masked_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random keys, for memory with the path's constant.
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf pool_at_run_masked

theorem prove_links_masked_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The random keys, for memory with the path's constant.
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_links_masked

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.RowsOr

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes ReplayFacts)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (OnPath Runs RunsBy SetupStopIn namedLeg)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)

open Wave0.Runtime

open scoped List


public section


variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}



theorem pool_at_run_causes_or_old
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf pool_at_run_causes_or

theorem pool_at_run_or_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf pool_at_run_or

theorem prove_links_or_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, (AllocAbort q ∨ E' q) ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_links_or

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock ProgramRepr EntryTypes elemsBlocks)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (planNew)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S So Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_own_old {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds Sp shimRepr b tb x R) :
    Eventually (step1 Host.exe) (fun st ↦ AtOwnOnce b tb off So (callMem tb M t) x st ∨ ReturnK C₀ b tb x st ∨ Sp st) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_own

theorem prove_to_seed_own_ends_old {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SeedOwnEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_seed_own_ends

theorem prove_to_seed_own_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SeedOwnEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_seed_own

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes shimRepr_name)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (Plan WalkState planNew maxCells)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.Commit.X64 (PoolReady)

open ProverAsm.Statement.TranscriptTier (Region InRegions)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStops SetupStopIn SetupStopOf SetupsEnd eventually_runsBy setupStops_ends)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch DispatchCuts segRun_cuts cuts_of_launch loopBy_seed pool_of_call joinLib_of_contracts workerPlaced_of_codes gpowNew_of_contracts)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy ShortBy CallLib LaunchLib lib_of_entry)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim (cpuProveLabel WitnessIn)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section


section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}



end


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_segcuts_ends_old {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegCutEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segcuts_ends

theorem prove_to_segcuts_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegCutEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segcuts

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.DispKit (Runs RunsBy StopsIn EndsIn PoolInitIn SetupStopIn SetupStopOf SetupsEnd callOrStop_tied eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin joins_of_launch)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section



variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_segjoin_ends_old {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segjoin_ends

theorem prove_to_segjoin_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segjoin

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegJoinIn

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState planNew)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin FewKit KitStops joins_of_launch_at)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_segjoin_at_old {J : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The claims' stops. The call's other stops are not named here.
    (hJ : StopsOk J)
    (hJ' : ∀ {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
      ProverX64V3Clmul.Shim.StartProgram x program → SerialRun x program m1 y es → ∀ Sc, KitStops FewKit J (fun _ ↦ True) b.rt off Sc
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (SegJoinEndIn J C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segjoin_at

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegJoinLimit

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.DispKit (Runs RunsBy StopsIn EndsIn PoolInitIn SetupStopIn SetupStopOf SetupsEnd callOrStop_tied eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top (AtRet WarmJoin ColdJoin joins_of_launch)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

open ProverX64V3Clmul.Execute.SegRun.Top (LimitStop limitStop_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


public section



variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_segjoin_limit_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegJoinEndIn (LimitStop x.adv) C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segjoin_limit

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegJoinNarrow

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (eventsFit)

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.Execute.SegRun.Top (PlanStops runFits_start)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


public section


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_segjoin_narrow_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The bound on the hints, which no premise of the statement gives.
    (hf : eventsFit x.adv = true) :
    Eventually (step1 Host.exe) (SegJoinEndIn AllocAbort C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_segjoin_narrow

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SegLanes

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Statement (Input ValidInput)

open ProverAsm.Statement.TranscriptTier (Region)

open ProverAsm.Model.Execute (Plan WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.DispKit (Runs StopsIn Returned SetupStops eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)

open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW)


@[expose] public section



end


public section


variable [Host] {rt : Runtime} {S : Nat}



theorem segRun_closed_lanes_on_old [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnceLanes Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_lanes_on

theorem segRun_closed_lanes_old {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnceLanes Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  from_libDf segRun_closed_lanes

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.SerialWalk

namespace ProverX64V3Clmul.Execute.ExecOnce


open ProverAsm.Model.End.Repr (CallShape)

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Runtime

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)

open ProverAsm.Model.End (HeapBlock EntryTypes)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Execute (Plan PlanWF Stop WalkState interpMark)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Segments (Walk Reaches execInterp toExecStop walk_walk)

open ProverAsm.Statement.TranscriptTier (Region)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)


@[expose] public section



end


public section




section

variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y z : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {plan : Plan}



end


variable [Host]





variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}



theorem prove_to_walk_ends_old {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (FirstWalkEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_walk_ends

theorem prove_to_walk_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (FirstWalkEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_to_walk

end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Execute.ExecOnce.UnwrittenProve

namespace ProverX64V3Clmul.Execute.ExecOnce


open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover

open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)

open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Model.Orch (Callees)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Trace (Emit)

open ProverAsm.Statement.Build.X64 (gPowBlocks)

open NativeRustc.ElfWitness (Sizes FlatSec)

open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)

open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)

open ProverAsm.Statement (OutRegion)

open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)

open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverX64V3Clmul.Hints (GPowHdr TableMem)


@[expose] public section



end


public section


section

variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}



end


end


public section


section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}



theorem prove_reads_unwritten_old
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails on a cell that was never written.
    (hR : x.ReadsUnwritten) :
    Eventually (step1 Host.exe) (UnwrittenEnd C₀ b tb off S M t x) ⟨b.m0, Host.addrOf b.k⟩ := by
  from_libDf prove_reads_unwritten

end


end


end ProverX64V3Clmul.Execute.ExecOnce


-- ProverX64V3Clmul.Shim.StartK.OfLibrary

namespace ProverX64V3Clmul.Shim.StartK


open ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64

open ProverAsm.Contract.Prove.EntryImage (ProveLibrary)

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)

open ProverAsm.Model.End.Repr (shimRepr)


public section


variable [Host] {rt : Runtime} {S Sw So off : Nat} {tb cell : BitVec 64} {SM : BitVec 64 → Prop}



theorem startSpec_of_library_old (hl : ListPlaced) (B : ProveLibrary rt S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hrk : RandomStateSpec rt (S - fsz) SM tb) : StartSpecAlloc shimRepr rt S SM tb := by
  from_libDf startSpec_of_library

end


end ProverX64V3Clmul.Shim.StartK


-- ProverX64V3Clmul.Shim.StartK.StartEndsOf

namespace ProverX64V3Clmul.Shim.StartK


open ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.X64

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)

open ProverAsm.Model.End.Repr (shimRepr)

open ProverAsm.Statement.TranscriptTier (InRegions)

open ProverX64V3Clmul.DispKit (Runs)

open ProverX64V3Clmul.Shim.StartK.RandomNew (randomState_specTo)


@[expose] public section



end


public section


section

variable [Host]


end


section

variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {s0 : MachineState}



end


variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {V : Seen} {Q : Retries b.rt} {Sw So off : Nat} {e tb cell : BitVec 64} {x : Input} {R : BitVec 64 → Prop}



theorem startEnds_of_library_old (hl : ListPlaced) (B : ProveLibrary b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hL : HrkLibc Q b.rt.budget e V)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) :
    StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ StartRefused b V e st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) shimRepr b tb x R := by
  from_libDf startEnds_of_library

theorem startEnds_of_file_old {f : NativeRustc.Binary.Elf64.File} (hl : ListPlaced) (B : ProveLibrary b.rt b.S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hL : HrkLibc Q b.rt.budget e V) (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hT : TablesIn f proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) :
    StartEnds (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ StartRefused b V e st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) shimRepr b tb x R := by
  from_libDf startEnds_of_file

end


end ProverX64V3Clmul.Shim.StartK

