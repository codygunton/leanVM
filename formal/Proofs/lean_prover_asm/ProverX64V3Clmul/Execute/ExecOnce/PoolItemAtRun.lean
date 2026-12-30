module

public import ProverAsm.Contract.Prove.BuildCallsAt118
public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverX64V3Clmul.Shim.PoolEntry.PlacementStatement
public import ProverX64V3Clmul.Shim.PoolEntry.ProgressStatement
public import ProverX64V3Clmul.Shim.PoolEntry.WaitStatement
import ProverX64V3Clmul.Shim.PoolEntry.Entry
import ProverX64V3Clmul.Shim.PoolEntry.Placement
import ProverX64V3Clmul.Shim.PoolEntry.Progress
import ProverX64V3Clmul.Shim.PoolEntry.Wait
import ProverAsm.Heavy

/-!
# The pool and its callers in the actual run of Prove (x86-64)

- `PoolParts`: what is proved of the pool's setups, its wait, a dispatch, the placement and `RowSet::append` for each of their calls. These are statements on all calls with their own
  premises. They do not speak of the run.
- `PoolBuildStart`: the build's start at 118 in the run: the pool's state there (`dispatch`), the build's calls of the six fills and its effect on the pool to 2656 (`build`).
- **`item_at_run`**: a legal call of Prove has `PoolParts`, and it runs from its entry to one of the ends of `PublishedEnd`, with all that they say. Where that is `prove_execution`'s entry,
  the run goes on from there to `PoolBuildStart`, an error or a stop of `layout_of`, for the same published run (`PoolItemFrom`, `PoolItemEnd`). `item_at_run_first`: the same for the first call of a process.

The premises are those of `prove_published` and of `prove_published_first`, with `1 ≤ x.rho ≤ 4` and the contract of `start` among them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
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

/-- **The pool's setups, its wait, a dispatch, the placement and `RowSet::append`**, with `S` bytes of stack for the library and `Sw` for a worker, for each of their calls. `setup` and `wait`
are contracts of the library; `claimLib` rests on them and on `DfKept`. The other clauses keep the premises of their own statements. -/
structure PoolParts [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  setup : TopologyInitSpec rt S tb ∧ PoolInitSpec rt S tb off ∧ OnceCallSpec rt S
  wait : P05Wait rt S Sw cell off
  holeWait : P05HoleWait rt S Sw cell off
  claimLib : LoneLib rt tb ∧ ∀ d₀ : DataMem, LoneLib (ProverX64V3Clmul.Runtime.holeRt rt d₀) tb
  dispatch : P05ColdProgress rt S tb off ∧ P05SegmentFinishProgress rt tb cell off
  buildEntry : ∀ Sbuild, P05BuildEntry rt Sbuild tb off
  coldSetup : ∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off
  freshPlacement : P05FreshPlacement rt S tb off
  preservePlacement : P05PreservePlacement rt cell
  appendReturn : P05AppendReturn rt S Sw tb cell off

/-- The regions of the caller that the build's dispatches keep off, at 118. -/
def buildCallers [Kraken.Labels] (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
    ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]

/-- **The build's start at 118 in the run**: the pool's state there, off what the caller keeps; from there the build's calls of the six fills with their returns, and its effect on the pool to
2656 (`FillStart`). -/
structure PoolBuildStart [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) {κ : Nat}
    (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop where
  dispatch : BuildDispatchAt rt S σ tb off hold (buildCallers pi hold a m) m
  build : FillStart rt S Si k σ tb off x pi img steps hold a m st

/-- **`PoolItemFrom` for any causes `Lc` of a stop in `layout_of`.** **The pool's part of the build, at `prove_execution`'s entry with the published run**: for each state `mx` that the run from Prove's entry reaches there, with all that `PublishedEnd.build`
says of it (one `program`, its serial run `y`, `es`, and callees `C` that return that run), the run from `mx` surely reaches the build's start at 118 with `PoolBuildStart`, or `FrontErr`,
or a stop inside `layout_of`. The run in these three ends is the same serial run. -/
def PoolItemFromOf [CallShape] [Host] (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) : Prop :=
  ∀ {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)} {mx : MachineData},
    AtProve b tb cell off Hm x σ program bl m → SerialRun x program m1 y es → y.1.pages ≤ P →
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) →
    Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ →
    AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩ → TablesBuilt mx.dmem →
    ∃ σ1 ebl kbl cold T pool wp sc, Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P)
      ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        fun σ' hold a m1 ↦ PoolBuildStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg mx .r8) ex.memory Rp.steps hold a m1) ⟨mx, Host.addrOf cd⟩

/-- **The pool's part of the build, at `prove_execution`'s entry with the published run**: for each state `mx` that the run from Prove's entry reaches there, with all that `PublishedEnd.build`
says of it (one `program`, its serial run `y`, `es`, and callees `C` that return that run), the run from `mx` surely reaches the build's start at 118 with `PoolBuildStart`, or `FrontErr`,
or a stop inside `layout_of`. The run in these three ends is the same serial run. -/
def PoolItemFrom [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) : Prop :=
  ∀ {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)} {mx : MachineData},
    AtProve b tb cell off Hm x σ program bl m → SerialRun x program m1 y es → y.1.pages ≤ P →
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) →
    Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ →
    AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩ → TablesBuilt mx.dmem →
    ∃ σ1 ebl kbl cold T pool wp sc, Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P)
      ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        fun σ' hold a m1 ↦ PoolBuildStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg mx .r8) ex.memory Rp.steps hold a m1) ⟨mx, Host.addrOf cd⟩

/-- `PoolItemFromOf` gives `PoolItemFrom`. -/
theorem PoolItemFromOf.main [CallShape] [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : PoolItemFromOf ProverAsm.Contract.Prove.EntryImage.LayoutCause Block b tb cell off cd Hm x Rp) :
    PoolItemFrom Block b tb cell off cd Hm x Rp :=
  fun a1 a2 a3 a4 a5 a6 a7 ↦
    let ⟨σ1, ebl, kbl, cold, T, pool, wp, sc, hr⟩ := h a1 a2 a3 a4 a5 a6 a7
    ⟨σ1, ebl, kbl, cold, T, pool, wp, sc, hr.mono fun _ ↦ FromEntryOf.main⟩

/-- **The ends of the run** from Prove's entry `b`, for the statement's execution `ex` on the input and its replay `Rp`:

- `published`: the state `st` is one of the ends of `PublishedEnd`, each with all that it says there;
- `item`: in its end `build` the run is at `prove_execution`'s entry `mx`, and from `mx` it has the pool's part of the build (`PoolItemFrom`). -/
structure PoolItemEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop where
  published : PublishedEnd C₀ b tb cell off cd S Hm x Rp st
  item : PoolItemFrom Block b tb cell off cd Hm x Rp

end

public section

variable [Host]

/-- **`PoolParts` from the library and the placed code**, at each stack from the library's budget to a worker's. -/
theorem poolParts_of_library {rt : Runtime} {S T Sw So : Nat} {tb cell : BitVec 64} {off : Nat} (hl : ListPlaced) (B : ProveLibrary rt T Sw So tb cell off)
    (h1 : rt.budget ≤ S) (h2 : S ≤ Sw) : PoolParts rt S Sw tb cell off := by
  have h : RuntimeContracts rt S Sw tb cell off := ⟨B.contracts.contracts h1 h2, fun S' h3 h4 ↦ B.contracts.2.1 S' (Nat.le_trans h1 h3) h4, B.contracts.2.2⟩
  have dir : ∀ {d : List (String × List Directive)}, d ∈ ProverAsm.Statement.X64.proverDirs → ∀ (i : Nat) {l : String} {F : List Directive},
      d[i]? = some (l, F) → ∃ k, NativeRustcX64.Placed F k := fun hd i _ _ hi ↦ hl _ (List.mem_flatten.mpr ⟨_, hd, List.mem_of_getElem? hi⟩)
  have hb : BodiesPlaced RuntimeBodies := by
    have g1 := dir (d := ProverAsm.Statement.X64.poolFns) (by simp [ProverAsm.Statement.X64.proverDirs]) 10 rfl
    have g2 := dir (d := ProverAsm.Statement.X64.poolFns) (by simp [ProverAsm.Statement.X64.proverDirs]) 11 rfl
    have g3 := dir (d := ProverAsm.Statement.X64.poolFns) (by simp [ProverAsm.Statement.X64.proverDirs]) 17 rfl
    have g4 := dir (d := ProverAsm.Statement.X64.isaFns) (by simp [ProverAsm.Statement.X64.proverDirs]) 27 rfl
    have g5 := dir (d := ProverAsm.Statement.X64.executeFns) (by simp [ProverAsm.Statement.X64.proverDirs]) 27 rfl
    intro c hc
    simp only [RuntimeBodies, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [g1, g2, g3, g4, g5]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, t1, t2, -, t3⟩ := id h.1
  exact {
    setup := ⟨t1, t2, t3⟩
    wait := PoolEntry.p05_wait h
    holeWait := PoolEntry.p05_holeWait (PoolEntry.p05_wait h)
    claimLib := PoolEntry.p05_claimLib B.df B.contracts.1
    dispatch := PoolEntry.p05_dispatch hb
    buildEntry := fun _ ↦ PoolEntry.p05_buildEntry
    coldSetup := fun _ _ ↦ PoolEntry.p05_buildColdSetup
    freshPlacement := PoolEntry.p05_freshPlacement rt S tb off
    preservePlacement := PoolEntry.p05_preservePlacement rt cell
    appendReturn := PoolEntry.p05_appendReturn }

/-- **The pool's state at 118** in the form of `BuildDispatchAt`, from the build's start. -/
theorem buildDispatch_of_entry {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ}
    {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (F : Handoff.Entry rt S σ tb off x pi img steps hold a m) :
    BuildDispatchAt rt S σ tb off hold (buildCallers pi hold a m) m := by
  have h := F.dispatch
  rcases h with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · exact ⟨F.runtime, F.stackOffLive, F.tablesOwned, T, hT, ht, .inl ⟨line, hc, ho⟩⟩
  · exact ⟨F.runtime, F.stackOffLive, F.tablesOwned, T, hT, hready.1.1, .inr ⟨pool, wp, sc, htb, hoff, hready, hplaces, ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩, hs, hb⟩⟩

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc So cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {Hm : DataMem → BitVec 64 → Prop} {st : MachineState}

/-- **`poolItem_from` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem poolItem_from_causes [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) {Rp : ReplayFacts x.prog x.input ex}
    (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) : PoolItemFromOf Lc Block b tb cell off cd Hm x Rp := by
  intro σ program bl m m1 y es P C mx at_ serial pages gives _ entry tables
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hr⟩ :=
    fills_at_execution_causes hLc K L E B hv (runsProg_of_serial hv at_.made serial hex Rp hparts pages (gives _ _ _)) at_ entry tables
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((gives _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he
  refine ⟨σ1, ebl, kbl, cold, T, pool, wp, sc, hr.mono fun s hs ↦ ?_⟩
  cases hs with
  | build d m1 σ' a r a118 en cut => exact .build d m1 σ' a r a118 en ⟨buildDispatch_of_entry en, cut⟩
  | front err => exact .front err
  | layout d r h69 stop => exact .layout d r h69 stop

/-- **The pool's part of the build** at each arrival at `prove_execution`'s entry with the published run. -/
theorem poolItem_from [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) {Rp : ReplayFacts x.prog x.input ex}
    (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) : PoolItemFrom Block b tb cell off cd Hm x Rp :=
  PoolItemFromOf.main (poolItem_from_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hv hex hparts)

/-- **The pool and its callers in a legal call of Prove**, first or later: `PoolParts` at each stack from the library's budget to a worker's, and the run from Prove's entry to
`PoolItemEnd`. The premises are those of `prove_published`. -/
theorem item_at_run
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (PoolItemEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  ⟨fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2, (prove_published hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ h ↦
    ⟨h, poolItem_from (runCode hl hm hcd) L E B hv hex hparts⟩⟩

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_published_first`. -/
theorem item_at_run_first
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
        ⟨b.m0, Host.addrOf b.k⟩ :=
  ⟨fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2, (prove_published_first hl hm hp hcd L hg E hlk B hge h1 h2 h3 hI hP I hv hρ hstart hex Rp hparts).mono fun _ h ↦
    ⟨h, poolItem_from (runCode hl hm hcd) L E B hv hex hparts⟩⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolParts_of_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolItem_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolItem_from_causes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.item_at_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.item_at_run_first
