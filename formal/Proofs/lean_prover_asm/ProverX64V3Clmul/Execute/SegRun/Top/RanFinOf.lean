module

public import ProverX64V3Clmul.Execute.SegRun.Top.RanFin
public import ProverX64V3Clmul.Execute.LibHoles
public import ProverAsm.Runtime.X64.RustAlloc
public import ProverX64V3Clmul.DropGlue.GPow
public import ProverX64V3Clmul.DropGlue.RunVec2
import ProverAsm.Heavy

/-!
# The runtime premises of `ran_fin` as one (x86-64)

`libs_of_contracts`: the eight contracts that `ran_fin` takes of the callees (`free`, `memcpy`, `__rust_alloc`, `bcmp`, `Prediction::args`, `Mem::grow`, the output's drop and `GPow`'s drop),
from the end statements' `RuntimeContracts` at `S0`, `DfKept`, the placed code, and one stack condition: `S0 + 176 + argsFrame ≤ S`, for `S` the callees' stack (`c.S + walkFrame`).

`ran_fin_of_contracts`: `ran_fin` with those eight, and `TABLE` at the entry (`SegRunPre.table`), replaced by that. `callees_of_contracts`: the `Callees` of `fin_frame` from the same.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemGrowHoleSpec MemFnsPlaced)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Runtime (FailStop)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

public section

/-- **The placed code of the callees' functions** that `ran_fin` takes the contracts of: `Prediction::args` and the seeds' `reserve_rehash` (with the `Mem` functions), `__rust_alloc`, and the drops. -/
structure FinPlaced [Host] : Prop where
  mem : MemFnsPlaced
  args : ∃ k, Placed ProverX64V3Clmul.Execute.PredictionArgs.code k
  seedsRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteCellClosure0.code k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  gpowDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.GPow.gCode k
  outDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.RunVec2.oCode k
  rowSetDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode k
  segDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.Seg.sCode k

section
variable [Host] {rt : Runtime} {S0 Sw S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **The callees' contracts from the runtime's**, at the stack `S` with `S0 + 176 + argsFrame ≤ S`. -/
theorem libs_of_contracts (hP : FinPlaced) (hR : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hS : S0 + 176 + argsFrame ≤ S) :
    FreeSpec rt S ∧ MemcpySpec S ∧ RustAllocSpec rt S ∧ BcmpSpec S ∧ ArgsSpecAbort rt (S - argsFrame) ∧ MemGrowHoleSpec rt S ∧
      ProverX64V3Clmul.DropGlue.RunVec2.RunVec2DropSpecH rt S ∧ ProverX64V3Clmul.DropGlue.GPow.GPowDropSpecH rt S := by
  obtain ⟨-, -, hcpy, -, -, hcmp, hmal, -, -, hpm, hfree, -⟩ := hR.1
  obtain ⟨_, hra⟩ := hP.rustAlloc
  obtain ⟨_, hg⟩ := hP.gpowDrop
  obtain ⟨_, ho⟩ := hP.outDrop
  obtain ⟨_, hrs⟩ := hP.rowSetDrop
  obtain ⟨_, hsg⟩ := hP.segDrop
  obtain ⟨hargs, hgrow⟩ := Execute.libHoles_of_contracts hP.args.choose_spec hP.seedsRehash.choose_spec hP.mem hR hdk hS
  exact ⟨hfree.up (by omega), hcpy.up (by omega), ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hra (hmal.up (by omega)) hpm (by omega),
    hcmp.up (by omega), hargs, hgrow,
    ProverX64V3Clmul.DropGlue.RunVec2.runVec2DropH_placed ho hrs hsg hdk hfree (by omega),
    ProverX64V3Clmul.DropGlue.GPow.gpowDropH_spec hg hdk hfree (by omega)⟩

end

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **`ran_fin` from the runtime's contracts**: its eight contracts of the callees and `htab` are given by `RuntimeContracts` at `S0`, `DfKept`, the placed code (`FinPlaced`),
the stack condition `S0 + 176 + argsFrame ≤ c.S + walkFrame`, and `h0`, the call's own precondition (`SegRunPre.table` is `TABLE`). -/
theorem ran_fin_of_contracts [ObPin] {S0 Sw : Nat} {tb' cell : BitVec 64} {off : Nat}
    (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c) (hdc : DispatchCounts c)
    (hP : FinPlaced) (hR : RuntimeContracts c.rt S0 Sw tb' cell off) (hdk : DfKept) (hS : S0 + 176 + argsFrame ≤ c.S + walkFrame)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hks : ∀ q, c.KSreads q → c.K.reads q) (hk : ObPin.links) (hW : MergeWrites c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (Failed c p n yp) st' ∨
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧ ExecOnce.LinksStatic st'.data.dmem c.ma) ∨
      RetFalse c p n yp st') st := by
  obtain ⟨hfree, hcpy, halloc, hcmp, hargs, hgrow, hout, hdrop⟩ := libs_of_contracts hP hR hdk hS
  exact ran_fin hp hL hpre hdc hfree hcpy halloc hcmp hdk hargs hgrow hout hdrop h0.table.1 hks hk hW h hlk hpin hsi hls

/-- **The `Callees` of `fin_frame` from the runtime's contracts**, on the same premises. -/
theorem callees_of_contracts {S0 Sw : Nat} {tb' cell : BitVec 64} {off : Nat}
    (hp : NativeRustcX64.Placed code c.k) (hL : Layout c)
    (hP : FinPlaced) (hR : RuntimeContracts c.rt S0 Sw tb' cell off) (hdk : DfKept) (hS : S0 + 176 + argsFrame ≤ c.S + walkFrame)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hks : ∀ q, c.KSreads q → c.K.reads q) : Callees c := by
  obtain ⟨hfree, -, halloc, hcmp, hargs, hgrow, hout, -⟩ := libs_of_contracts hP hR hdk hS
  exact
    { code := hp
      layout := hL
      alloc := halloc
      free := hfree
      bcmp := hcmp
      df := hdk
      args := hargs
      grow := hgrow
      drop := outDropSpec hout _ _
      table0 := h0.table.1
      kit := .of_reads fun q hq ↦ .inr (.inl (hks q hq)) }

#guard_axioms libs_of_contracts
#guard_axioms ran_fin_of_contracts
#guard_axioms callees_of_contracts

end

end ProverX64V3Clmul.Execute.SegRun.Top
