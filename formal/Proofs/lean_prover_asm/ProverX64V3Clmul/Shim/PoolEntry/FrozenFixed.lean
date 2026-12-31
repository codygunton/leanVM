module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenOf
import ProverX64V3Clmul.Shim.PoolEntry.Build
import ProverX64V3Clmul.Shim.PoolEntry.EntryPairwise
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverX64V3Clmul.Shim.PoolEntry.FillPart
import ProverX64V3Clmul.Shim.PoolEntry.FillInTask
import ProverAsm.Contract.Prove.ProgressAt118
import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Contract.Prove.ProgressLibs
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Layout.X64.Build.ShapePlaced
import ProverAsm.Layout.X64.Build.PoolStart
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Layout.TableFill.Keccak.Claim
import ProverAsm.Heavy

/-!
# P.05 with the facts that its frozen words lack (x86-64)

`P05Fixed` is the frozen `P05` with additions in two of its twelve clauses. **`p05_fixed`** proves it, with no premise. The additions:

- **the return of a table's fill** (`P05TableFillReturnFixed`): the entry that the proof of the fill starts from (`Entry`) at the call, the stack of a claim (`ClaimStack`), and the placed code of `keccak_f`;
- **the build's progress** (`P05BuildProgressFixed`): the exponent of each table's height is below 64 (`TausFit`) at the entry, four relations between the stacks, and the placed code of the functions that the build runs
  and `BuildBodies` does not name (`BuildBodiesMore`). Its premise on the table fills is `P05TableFillReturnFixed`.

**`P05BuildProgressShort`**, `p05_buildProgress_short`: the clause on the build without the premises that its proof does not use. The frozen clause has `P05TableFillReturn` among its premises. Where that is false, the
frozen clause says nothing. The short form has no such premise, nor the contracts of three jobs of which the package has no proof (`PadTailJobSpec`, `MemoryImageJobSpec`, `BytecodeCountersJobSpec`).

**The relation to the frozen words**: each addition is a premise, so the new words ask less. `P05TableFillReturn.fixed`: the frozen clause on the fills gives the new one. `P05BuildProgress.fixed`: the two frozen clauses give
the new clause on the build. `fixed_of_frozen`: so the frozen `P05` gives `P05Fixed`. These three do not use `p05_fixed`. No theorem goes back.

**Limits.** The frozen `TraceAt` stays: the buffer of `bytecode_count` is at a multiple of 8. A state with this buffer at another multiple of 4 is not covered here; `p05_tableFillReturn_gap` and `p05_buildProgress_lacks` cover it.
-/

namespace Frozen.P05

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TausFit)
open ProverAsm.Contract.Prove.EntryImage hiding LinkOk ImageLink PoolPlaces PoolWarm ReadyState LeftReady SetUp
open Wave0.Runtime

@[expose] public section

/-- **The stack of a claim of a fill**: the frame of `KECCAK`'s claim and a call of the library, or of `keccak_f`, below it. -/
def ClaimStack (rt : Runtime) (Sd : Nat) : Prop := rt.budget + 51608 ≤ Sd ∧ 51888 ≤ Sd

/-- A function that a fill's claim runs and `FillBodies` does not name: `keccak_f`. -/
def FillBodiesMore : List (List Directive) := [ProverX64V3Clmul.Keccak.Keccak256KeccakF.code]

open ProverX64V3Clmul.Witness in
/-- The functions that the build runs and `BuildBodies` does not name: two of the `KECCAK` witness, `Table::padding` of the tables, and the sort of `split_stack`. -/
def BuildBodiesMore : List (List Directive) :=
  [ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code, ProverX64V3Clmul.Keccak.WitnessXor.code,
    TablePadding.code, TablePadding2.code, TablePadding3.code, TablePadding4.code, TablePadding5.code,
    SplitStackClosure1Closure0.code, SplitStackClosure1Closure05.code, SplitStackClosure1Closure03.code,
    SplitStackClosure1Closure04.code, SplitStackClosure1Closure02.code]

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- **The return of a table's fill**: the frozen `P05TableFillReturn` with `FillBodiesMore`, `ClaimStack` and `Entry`. -/
def P05TableFillReturnFixed [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies ++ FillBodiesMore) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  ClaimStack rt Sd → MemSpecs rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem ∧
        ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList)

open ProverAsm.Contract.Layout in
/-- **The pool over the build**: the frozen `P05BuildProgress` with the two lists of code, `S + 2728 ≤ Sw`, `ClaimStack`, the stacks of the sort and of the padding, and `TausFit`. -/
def P05BuildProgressFixed [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    S + 2728 ≤ Sw → ClaimStack rt SdFill → 13696 ≤ Ss → S + 512 ≤ Sp →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt.budget → (∀ kind, FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturnFixed rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem ∧ TausFit a.layout)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

open ProverAsm.Contract.Layout in
/-- **`P05BuildProgressFixed` without the premises that its proof does not use**: the first setup of `POOL`, the wait and the library of a claim, the contracts of the jobs, of `lanes`, of `linear`, of the sort and of
`Table::padding`, and the clause on the table fills. No premise here is a clause of P.05. -/
def P05BuildProgressShort [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → MemcpySpec Sm →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    S + 2728 ≤ Sw → ClaimStack rt SdFill → 13696 ≤ Ss → S + 512 ≤ Sp →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt.budget → BlockLanesIntoSpec rt Sb → NCommittedSpec →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem ∧ TausFit a.layout)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

/-- The joined returns: the frozen `P05JoinedReturn` over the two clauses above. -/
def P05JoinedReturnFixed [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  P05AppendReturn rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturnFixed rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgressFixed rt S Sw Sbuild tb cell off)

/-- **P.05 with the additions**: the frozen `P05` over `P05JoinedReturnFixed`. -/
def P05Fixed [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  P05ClaimLib rt tb cell off ∧ P05Dispatch rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntry rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off) ∧
  P05FreshPlacement rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05JoinedReturnFixed rt S Sw tb cell off

end

public section

variable [Host] {rt : Runtime} {S Sw Sbuild Sf Sd : Nat} {tb cell : BitVec 64} {off : Nat}

/-! ## The frozen words give the new ones -/

private theorem placed_left {l l' : List (List Directive)} (h : BodiesPlaced (l ++ l')) : BodiesPlaced l := fun c hc ↦ h c (List.mem_append_left _ hc)

private theorem placed_right {l l' : List (List Directive)} (h : BodiesPlaced (l ++ l')) : BodiesPlaced l' := fun c hc ↦ h c (List.mem_append_right _ hc)

/-- **The frozen clause on the fills gives the new one.** -/
theorem P05TableFillReturn.fixed (h : P05TableFillReturn rt S Sw Sf Sd cell tb off) : P05TableFillReturnFixed rt S Sw Sf Sd cell tb off :=
  fun hb hrc h1 h2 h3 h4 _ hm v kind hk hD σ T p wp sc a ht ho m ⟨hpre, hP, _⟩ ↦
    h (placed_left hb) hrc h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a ht ho m ⟨hpre, hP⟩

/-- **The two frozen clauses give the new one on the build.** The clause on the fills is a premise in both texts, so the frozen one is needed. -/
theorem P05BuildProgress.fixed (h : P05BuildProgress rt S Sw Sbuild tb cell off) (hf : ∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) : P05BuildProgressFixed rt S Sw Sbuild tb cell off :=
  fun hb hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 _ _ _ _ a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 _ a36
      σ T p wp sc a ht ho m ⟨hpre, hP, _⟩ ↦
    h (placed_left (placed_left hb)) hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34
      (hf Sf SdFill) a36 σ T p wp sc a ht ho m ⟨hpre, hP⟩

/-- **The frozen `P05` gives the new one.** -/
theorem fixed_of_frozen (h : P05 rt S Sw tb cell off) : P05Fixed rt S Sw tb cell off := fun a b c d ↦
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h a b c d
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun Sf Sd ↦ (h11 Sf Sd).fixed, fun Sbuild hS ↦ (h12 Sbuild hS).fixed h11⟩

/-! ## The new words hold -/

/-- The claims of each fill, at a stack with `ClaimStack`. -/
private theorem claims_fixed (hb : BodiesPlaced FillBodies) (hk : BodiesPlaced FillBodiesMore) (h : ClaimStack rt Sd) (kind : ProverAsm.Model.Witness.Tables.TableKind) :
    ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind :=
  fillClaimIn_placed hb (hk _ (List.mem_singleton_self _)) h.1 h.2 kind

/-- **The return of a table's fill.** -/
theorem p05_tableFillReturn_fixed : P05TableFillReturnFixed rt S Sw Sf Sd cell tb off :=
  fun hb hrc h1 h2 h3 h4 hs hm _ kind hk _ σ T p wp sc a _ ho m ⟨_, hP, hE⟩ ↦
    ProverX64V3Clmul.Shim.PoolEntry.fillReturn_of_clause
      (ProverX64V3Clmul.Shim.PoolEntry.fillClause_placed (placed_left hb) hrc h1 h2 h3 h4 hm hk (claims_fixed (placed_right (placed_left hb)) (placed_right hb) hs kind).claimAt) σ T p wp sc a ho m ⟨hE, hP⟩

open ProverAsm.Contract.Prove.Progress ProverAsm.Layout.X64.Build ProverAsm.Layout.TableFill in
/-- **The pool over the build, without the premises that the proof does not use.** The build gives `Entry` at each call of a fill itself (`S4.fills_run`). -/
theorem p05_buildProgress_short : P05BuildProgressShort rt S Sw Sbuild tb cell off := by
  intro hbm hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hB hS1 hS2 hSi hcpyM hSb hSl hSp hSf
    hSs hD1 hD2 hD3 hF1 hF2 hF3 hroom hcs hSs2 hSp2 hRA hRes hMem hBL hNC σ T p wp sc a htb hoff m ⟨hpre₀, hP, hτ⟩
  have hpre := hpre₀.today
  have hbp := placed_left (placed_left hbm)
  have hbf₀ := placed_right hbp
  have hkf := placed_right (placed_left hbm)
  have hmore := placed_right hbm
  have plB : ∀ {c}, c ∈ BuildBodies → ∃ k, Placed c k := fun hc ↦ hbp _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have hbf : BodiesPlaced (RuntimeBodies ++ FillBodies) := fun c hc ↦ hbp c (by
    simp only [List.mem_append] at hc ⊢
    exact hc.elim (fun h ↦ .inl (.inl h)) .inr)
  obtain ⟨kt, hpT⟩ := plB (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [BuildBodies])
  obtain ⟨kj, hpJ⟩ := plB (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨kR, hpR⟩ := plB (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [BuildBodies])
  obtain ⟨kc, hpC⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨km, hpM⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [BuildBodies])
  have plM : ∀ {c}, c ∈ BuildBodiesMore → ∃ k, Placed c k := fun hc ↦ hmore _ hc
  obtain ⟨kL, hpL⟩ := plM (c := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code) (by simp [BuildBodiesMore])
  obtain ⟨kLin, hpLin⟩ := plM (c := ProverX64V3Clmul.Keccak.WitnessXor.code) (by simp [BuildBodiesMore])
  have hsort : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced := ⟨plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore])⟩
  have hpk2 := paddingKept_placed hrc (fun c hc ↦ hmore c (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [BuildBodiesMore])) hSp2
  have hc : BuildCode k kt kj kR kL kLin kc km := ⟨hpk, hpT, hpJ, hpR, hpL, hpLin, hpC, hpM⟩
  have hz : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm := {
    runtime := hrc.1.1.1
    reserve := hB.reserve
    setup := hB.setup
    drain := hB.drain
    sort := hB.sort
    padding := hB.padding
    workerRuntime := hB.workerRuntime
    claim := hB.claim
    linear := hB.linear
    inlineClaim := hB.inlineClaim
    laterCopy := hB.laterCopy
    fillClaim := hB.fillClaim
    fillDrain := hB.fillDrain
    fillLibc := hB.fillLibc
    fillSetup := hB.fillSetup
    jobLow := hS1
    jobHigh := hS2
    setupLow := hSi
    blockLanes := hSb
    lanes := hSl
    pad := hSp
    fill := hSf
    fillLow := hD1
    fillHigh := hD2
    fillJob := hD3
    fillRuntime := hF1
    fillInit := hF2
    fillPool := hF3 }
  have hfs : FillsSpecOn rt Sf cell tb sc.off AtStop := by
    rw [hoff]
    exact fun v kind hk σ T pool wp sc a ho hst m he ↦
      ProverX64V3Clmul.Shim.PoolEntry.fillClause_placed hbf hrc hD1 hD2 hF1 hF3 hMem hk
        (claims_fixed hbf₀ hkf hcs kind).claimAt σ T pool wp sc a ho hst stopsOk_atStop m he
  obtain ⟨Sr, Sd, S2', hs, h1, h2, h3, h4⟩ := hz.stacks hroom
  have hC := contracts_up hrc.1 h1
  have hf : FillsRun AtStop (rt.withBudget S) Sbuild k T p wp cell tb sc :=
    S4.fills_run (Sr := Sr) (Sp := Sp) hpk hs.lib hSf hC.2.2.2.2.2.2.2.2.1 hNC hSp hpk2 (fillsSpecOn_withBudget hfs)
  refine (build_run hc hs (buildLibs_of_contracts hrc hMem hRA hRes hBL htb hoff h1 h2 h3 h4 (sortHole_placed hsort hSs2) hf)
    hC.2.2.2.2.2.2.2.2.2.2.2.1 hC.2.2.1 hC.1 hcpyM (buildPreAt_withBudget.2 hpre.held.1) hτ hpre.held.2).mono fun st hx ↦ ?_
  rcases hx with hx | ⟨hpc, hq⟩
  · exact .inr hx
  refine .inl ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := ProverAsm.Layout.X64.Build.Back.placed_of_build hpre.held.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-- The form with fewer premises gives the one with the frozen premises. -/
theorem P05BuildProgressShort.fixed (h : P05BuildProgressShort rt S Sw Sbuild tb cell off) : P05BuildProgressFixed rt S Sw Sbuild tb cell off :=
  fun hb hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 _ _ a8 _ _ a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 b1 b2 b3 b4 a22 a23 a24 _ _ _ _ _ _ _ a32 a33 _ _ _ ↦
    h hb hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 a8 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 b1 b2 b3 b4 a22 a23 a24 a32 a33

/-- **The pool over the build.** -/
theorem p05_buildProgress_fixed : P05BuildProgressFixed rt S Sw Sbuild tb cell off :=
  p05_buildProgress_short.fixed

/-- **P.05 with the additions holds**, for every runtime, stack and thread base. -/
theorem p05_fixed : P05Fixed rt S Sw tb cell off := fun a b c d ↦ by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, h9, h10⟩ := p05Rest a b c d
  exact ⟨h1, h2, h3, h4, fun hb ↦ ⟨coldProgress, (h5 hb).2⟩, fun _ ↦ buildEntry, fun _ _ ↦ buildColdSetup, freshPlacement, h9, h10, fun _ _ ↦ p05_tableFillReturn_fixed, fun _ _ ↦ p05_buildProgress_fixed⟩

end

end Frozen.P05

#guard_axioms Frozen.P05.fixed_of_frozen
#guard_axioms Frozen.P05.p05_tableFillReturn_fixed
#guard_axioms Frozen.P05.p05_buildProgress_short
#guard_axioms Frozen.P05.p05_buildProgress_fixed
#guard_axioms Frozen.P05.p05_fixed
