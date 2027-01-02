module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenText
public import ProverAsm.Bus.X64.Sort.IpnP.Closed
public import ProverAsm.Layout.X64.Tables.KeccakPadding
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import ProverAsm.Layout.TableFill.OfPre
public import ProverAsm.Contract.Prove.PoolPlacesFrozen
public import ProverAsm.Contract.Prove.LinkPairwise
public import ProverX64V3Clmul.Shim.PoolEntry.EntryFrozen
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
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
# The frozen P.05 from the proofs of today, with what is missing (x86-64)

- **`frozen_p05_iff`**, **`frozen_p05_of`**: `Frozen.P05.P05`, the frozen statement word for word, is two of its twelve clauses, `P05TableFillReturn` and `P05BuildProgress`. The other ten are proved.
- **`tableFillReturn_at`**, **`buildProgress_at`**: these two clauses with one more fact of the state: `Entry` at a call of a fill, `TausFit` at the build's entry. The other premises have names and are on the
  sizes and the code only.
- `TraceAt.today`, `BuildPre.today`, `TableFillPre.today`, `ImageLink.today`, `LeftReady.frozen`: a frozen premise gives the premise that the proofs of today take.
- `fillClaimS_placed`: with 51,608 bytes of stack above the library's and `keccak_f` placed, the claims of each fill run confined, for a buffer of `bytecode_count` at any multiple of 4. So `h_fillClaims` asks
  nothing at the sizes of the prover.
- `sortHole_placed`, `paddingKept_placed`: the conclusions of `h_sortHole` and `h_paddingKept` from the placed code, for the stacks that the code takes.
- **`not_p05`**: the frozen `P05` is false if one call of a fill has the frozen precondition, a window over the caller's `IN_TASK` byte whose column has another byte than 0 there, and an execution that meets no stop.
  `no_fillEntry`: at such a call no list `R` gives `Entry`.

**Limits.** The frozen text is not refuted: no full state as in `not_p05` is built here. `bareLayout_shape` has a layout with a table of the height `2 ^ 64` that meets the clauses of the build's precondition on
the layout's values. So this precondition is not known to give `TausFit`. At the states that the prover reaches both added facts hold (`Entry.gap`, `progressLacks_of_run`).
-/

namespace Frozen.P05

open NativeRustcX64 Wave0.Runtime
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (BuildArgs FillArgs BuildLoc FillEnv proveBuildLoc TausFit Vec32At NCommittedSpec PaddingSpec PaddingKeptSpec IpnsortSpec)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverAsm.Contract.Prove.EntryImage hiding LinkOk ImageLink PoolPlaces PoolWarm ReadyState LeftReady SetUp
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Statement.Build.X64 (TableVtable)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- **`P05TableFillReturn` with one more fact of the call**: the entry that the proof of the fill starts from (`Entry`), for some list `R` of the bytes that the fill reads. -/
def P05TableFillReturnAt [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  MemSpecs rt rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem ∧
        ∃ R : BitVec 64 → Prop, ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, { a with reads := R }, m, none⟩)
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
/-- **`P05BuildProgress` with one more fact of the entry**: the height of each table is below `2 ^ 64` (`TausFit`). -/
def P05BuildProgressAt [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec rt Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt rt.budget → (∀ kind, FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturn rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem ∧ TausFit a.layout)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

end

public section

/-! ## A frozen premise gives the one of today -/

section
variable {d : DataMem} {b : BitVec 64}

/-- A buffer at a multiple of 8 is at a multiple of 4. -/
theorem vec32At_of_vecAt {p : BitVec 64} {n : Nat} (h : ProverAsm.Statement.Commit.VecAt d b p n) : Vec32At d b p n :=
  let ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨cap, h1, h2, h3, h4, h5, h6, by omega⟩

theorem TraceAt.today {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat} (h : TraceAt d b tr bc n) : ProverAsm.Contract.Layout.TraceAt d b tr bc n :=
  let ⟨h1, h2, h3, h4, h5, h6, ⟨p, h7, h8⟩, h9⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, ⟨p, vec32At_of_vecAt h7, h8⟩, h9⟩

theorem ExecAt.today {a : BuildArgs} (h : ExecAt d b a) : ProverAsm.Contract.Layout.ExecAt d b a :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨h1, h2, h3, h4, h5, h6.today, h7⟩

theorem BuildArgs.At.today {a : BuildArgs} {loc : BuildLoc} {m : MachineData} (h : BuildArgs.At a loc m d) : a.At loc m d :=
  ⟨h.1.today, h.2⟩

theorem FillCtxAt.today {kind : TableKind} {a : FillArgs} (h : FillCtxAt d b kind a) : ProverAsm.Contract.Layout.FillCtxAt d b kind a :=
  let ⟨h1, ⟨ta, h2, h3⟩, h4⟩ := h
  ⟨h1, ⟨ta, h2, h3.today⟩, h4⟩

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {p wp cell tb : BitVec 64} {sc : Scratches} {m m' : MachineData} {d : DataMem} {I : Image} {M : BitVec 64 → Prop}
  {line : BitVec 64 × Nat} {hold rs : List (BitVec 64 × Nat)}

theorem BuildPre.today {loc : BuildLoc} {a : BuildArgs} (h : BuildPre rt S σ T p wp cell tb sc loc a m) : ProverAsm.Contract.Layout.BuildPre rt S σ T p wp cell tb sc loc a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10.today, fun d hd ↦ (h11 d hd).today, h12⟩

theorem TableFillPre.today {kind : TableKind} {a : FillArgs} (h : TableFillPre rt S σ T p wp cell tb sc kind a m) : ProverAsm.Contract.Layout.TableFillPre rt S σ T p wp cell tb sc kind a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.today, h13, fun d hd ↦ ⟨(h14 d hd).1.today, (h14 d hd).2⟩, h15,
    ⟨fun r hr ↦ h16.1 r ((List.filter_sublist.append_right _).subset hr), h16.2.sublist (List.filter_sublist.append_right _)⟩, h17⟩

theorem FillInv.today {kind : TableKind} {y : FillEnv} {a : FillArgs} {bl : List (BitVec 64 × Nat)} (h : FillInv kind y a bl d) : ProverAsm.Contract.Layout.FillInv kind y a bl d :=
  let ⟨h1, h2, h3, h4⟩ := h
  ⟨h1, h2.today, fun d' hd ↦ (h3 d' hd).today, h4⟩

theorem LinkOk.pairwise (h : LinkOk I) : LinkOkPairwise I :=
  ⟨h.noWrap, h.got, h.off, h.align, h.apart, h.gotOff, h.tlsOff, h.groups⟩

theorem ImageLink.pairwise (h : ImageLink I tb) : ImageLinkPairwise I tb :=
  ⟨h.link.pairwise, h.cellsNoWrap, h.cellsGot, h.cellsOff, h.cellsApart, h.path⟩

theorem ImageLink.today (h : ImageLink I tb) : ProverAsm.Contract.Prove.EntryImage.ImageLink I tb :=
  h.pairwise.imageLink

theorem poolPlaces_iff : PoolPlaces σ T p wp cell sc d ↔ PoolPlacesFrozen σ T p wp cell sc d :=
  ⟨fun h ↦ ⟨h.start, h.lines, h.cells⟩, fun h ↦ ⟨h.start, h.lines, h.cells⟩⟩

theorem PoolWarm.frozen (h : PoolWarm σ tb cell off M d) : PoolWarmFrozen σ tb cell off M d :=
  let ⟨T, p, wp, sc, h1, h2, h3, h4, h5⟩ := h
  ⟨T, p, wp, sc, h1, h2, h3, fun hT ↦ poolPlaces_iff.mp (h4 hT), h5⟩

theorem ReadyState.frozen (h : ReadyState σ tb cell off M d) : ReadyStateFrozen σ tb cell off M d :=
  ⟨h.topology, h.pool.imp_right (·.frozen), h.starts, h.tables, h.tablesMem, h.panic, h.env, h.random, h.inTask, h.thread⟩

theorem LeftReady.frozen (h : LeftReady I rt σ tb cell off M m) : LeftReadyFrozen I rt σ tb cell off M m :=
  ⟨h.run, h.ready.frozen, h.safe, h.file, h.loader, h.image, h.hole⟩

theorem setUp_iff : SetUp I rt S σ σ' tb off line T p wp m m' ↔ SetUpFrozen I rt S σ σ' tb off line T p wp m m' :=
  ⟨fun h ↦ ⟨h.ready, poolPlaces_iff.mp h.places, h.src, h.main, h.run, h.file, h.loader, h.image, h.hole, h.std, h.random, h.saved, h.kept⟩,
    fun h ↦ ⟨h.ready, poolPlaces_iff.mpr h.places, h.src, h.main, h.run, h.file, h.loader, h.image, h.hole, h.std, h.random, h.saved, h.kept⟩⟩

theorem buildDispatchAt_of (h : BuildDispatchAtFrozen rt S σ tb off hold rs m) : BuildDispatchAt rt S σ tb off hold rs m :=
  let ⟨h1, h2, h3, T, hT, ht, h4⟩ := h
  ⟨h1, h2, h3, T, hT, ht, h4.imp_right fun ⟨p, wp, sc, a1, a2, a3, a4, a5⟩ ↦ ⟨p, wp, sc, a1, a2, a3, fun h ↦ poolPlaces_iff.mpr (a4 h), a5⟩⟩

theorem ColdSite.today {c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx} (h : ColdSite I c σ tb off line d) : ProverX64V3Clmul.Execute.SegRun.Top.ColdSite I c σ tb off line d :=
  ⟨h.cold, h.link.today, h.sub, h.topo, h.two, h.lt, h.rt, h.stk⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sbuild Sf Sd Si : Nat} {tb cell : BitVec 64} {off : Nat}

/-! ## The clauses that need no more -/

theorem claimLib : P05ClaimLib rt tb cell off := fun hk h ↦
  have L := ProverX64V3Clmul.Runtime.loneLib_of_contracts (.of_kept hk h.2.2.2.2.2.1) h
  ⟨L, fun _ ↦ ProverX64V3Clmul.Runtime.loneLib_hole L⟩

theorem coldProgress : P05ColdProgress rt S tb off := fun c hc ↦ by
  have h := ProverX64V3Clmul.Shim.PoolEntry.p05_coldProgress (rt := rt) (S := S) (tb := tb) (off := off) c hc
  exact ⟨fun I σ _ _ _ _ h1 h2 h3 h4 ↦ h.1 I σ h1 (.of_spec h2 h3) h4.today, fun σ Sd line tbl lv d I k n h1 h2 h3 h4 h5 ↦ h.2 σ Sd line tbl lv d I k n h1 (.of_spec h2 h3) h4 h5.today⟩

theorem buildEntry : P05BuildEntry rt S tb off := fun k σ M hold rs st hk hpc hl hr a1 a2 a3 a4 a5 a6 ↦
  buildDispatchAt_of (p05_buildEntry_pairwise k σ M hold rs st hk hpc hl.pairwise hr.frozen a1 a2 a3 a4 a5 a6)

theorem buildColdSetup : P05BuildColdSetup rt Si tb off := fun hb hs hl σ line T m h1 h2 h3 h4 h5 ↦
  (p05_buildColdSetup_pairwise hb hs hl.pairwise σ line T m h1 h2 h3 h4 h5).mono fun _ h ↦ h.imp_left fun ⟨a1, a2, σ', p, wp, su⟩ ↦ ⟨a1, a2, σ', p, wp, setUp_iff.mpr su⟩

theorem freshPlacement : P05FreshPlacement rt S tb off := fun e σ σ' line T p wp m m' hl hc hs ↦
  p05_freshPlacement_pairwise e σ σ' line T p wp m m' hl.pairwise hc (setUp_iff.mp hs)

/-! ## The claims of the fills -/

/-- The claims of today give the frozen ones. -/
theorem FillClaimIn.of_today {kind : TableKind} (h : ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind) : FillClaimIn rt Sd kind :=
  fun T y vt a bl cell c hc m ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ↦ h T y vt a bl cell c hc m ⟨a1, a2, a3, a4, a5, a6, a7, a8.today, a9⟩

/-- **The claims of each fill run confined**, to any stops that `FillStop` allows, from the placed code, if a claim has the stack that `KECCAK`'s takes. -/
theorem fillClaimS_placed (hb : BodiesPlaced FillBodies) (hk : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) (h1 : rt.budget + 51608 ≤ Sd) (h2 : 51888 ≤ Sd)
    (kind : TableKind) : ProverAsm.Layout.TableFill.FillClaimS rt Sd kind := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := rt.budget) (Sd := Sd) h1 h2
  obtain ⟨_, tS⟩ := hb ProverX64V3Clmul.Witness.Closure0Closure22.code (by simp [FillBodies])
  obtain ⟨_, tD⟩ := hb ProverX64V3Clmul.Witness.Closure0Closure23.code (by simp [FillBodies])
  obtain ⟨_, tJ⟩ := hb ProverX64V3Clmul.Witness.Closure2Closure2.code (by simp [FillBodies])
  obtain ⟨_, tA⟩ := hb ProverX64V3Clmul.Witness.Closure0Closure24.code (by simp [FillBodies])
  obtain ⟨_, tK⟩ := hb ProverX64V3Clmul.Witness.Closure0Closure2.code (by simp [FillBodies])
  obtain ⟨_, pC⟩ := hb ProverX64V3Clmul.Verifier.FieldClmul.code (by simp [FillBodies])
  obtain ⟨_, pI⟩ := hb ProverX64V3Clmul.Field.F64Inv.code (by simp [FillBodies])
  obtain ⟨_, pF⟩ := hb ProverX64V3Clmul.Field.Gf264Frobenius.code (by simp [FillBodies])
  obtain ⟨_, pK⟩ := hk
  cases kind with
  | arith x => exact fun _ _ _ _ _ _ _ hst ↦ ProverAsm.Contract.Layout.FillTramp.Arith.arith_claim x hst tA pC le_rfl b4
  | set => exact fun _ _ _ _ _ _ _ hst ↦ ProverAsm.Contract.Layout.FillTramp.Set.set_claim hst tS pC le_rfl b1
  | deref => exact fun _ _ _ _ _ _ _ hst ↦ ProverAsm.Contract.Layout.FillTramp.Deref.deref_claim hst tD pC le_rfl b2
  | jump => exact fun _ _ _ _ _ _ _ hst ↦ ProverAsm.Contract.Layout.FillTramp.Jump.jump_claim hst tJ pC pI pF le_rfl b3
  | keccak => exact (ProverAsm.Layout.TableFill.keccak_claim tK pC pK b5 b6 b7)

/-- The claims of today at each stack, from `fillClaimS_placed` and, where a claim has less stack or `keccak_f` is not placed, from `h_fillClaims`. -/
theorem fillClaims_today (hb : BodiesPlaced FillBodies) (h1 : S ≤ Sd) (h2 : Sd ≤ Sw)
    (h_fillClaims : ∀ Sd kind, S ≤ Sd → Sd ≤ Sw → (Sd < rt.budget + 51608 ∨ Sd < 51888 ∨ ¬ ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) →
      FillClaimIn rt Sd kind → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind)
    {kind : TableKind} (h : FillClaimIn rt Sd kind) : ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind := by
  by_cases hc : Sd < rt.budget + 51608 ∨ Sd < 51888 ∨ ¬ ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k
  · exact h_fillClaims Sd kind h1 h2 hc h
  · simp only [not_or, Nat.not_lt] at hc
    exact (fillClaimS_placed hb (Classical.not_not.mp hc.2.2) hc.1 hc.2.1 kind).claim

/-! ## The sort and the padding, from the placed code -/

/-- What `h_sortHole` asks, from the placed code of the sort, with 13,696 bytes of stack. -/
theorem sortHole_placed {Ss : Nat} (hp : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hS : 13696 ≤ Ss) : IpnsortHoleSpec rt Ss :=
  ProverAsm.Bus.X64.Sort.IpnP.ipnsort_hole_closed hp hS

open ProverX64V3Clmul.Witness in
/-- What `h_paddingKept` asks, from the placed code of `Table::padding`, with 512 bytes of stack above the library's. -/
theorem paddingKept_placed {Sp : Nat} (h : RuntimeContracts rt S Sw tb cell off) (hp : BodiesPlaced [TablePadding.code, TablePadding2.code, TablePadding3.code, TablePadding4.code, TablePadding5.code])
    (hS : S + 512 ≤ Sp) : PaddingKeptSpec rt Sp := by
  obtain ⟨_, p1⟩ := hp TablePadding.code (by simp)
  obtain ⟨_, p2⟩ := hp TablePadding2.code (by simp)
  obtain ⟨_, p3⟩ := hp TablePadding3.code (by simp)
  obtain ⟨_, p4⟩ := hp TablePadding4.code (by simp)
  obtain ⟨_, p5⟩ := hp TablePadding5.code (by simp)
  exact ProverAsm.Layout.X64.Tables.paddingSpec p3 p4 p2 p5 p1 h.1.2.2.2.2.2.2.2.1 hS

/-! ## The two clauses that need more -/

/-- **The return of a table's fill, at each call with `Entry`.** -/
theorem tableFillReturn_at
    (h_fillClaims : ∀ Sd kind, S ≤ Sd → Sd ≤ Sw → (Sd < rt.budget + 51608 ∨ Sd < 51888 ∨ ¬ ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) →
      FillClaimIn rt Sd kind → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind) :
    P05TableFillReturnAt rt S Sw Sf Sd cell tb off := by
  intro hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a ht hoff m ⟨_, hP, R, hE⟩
  have hD := fillClaims_today (fun c hc ↦ hb c (List.mem_append_right _ hc)) h1 h2 h_fillClaims hD
  exact ProverX64V3Clmul.Shim.PoolEntry.fillReturn_of_clause (ProverX64V3Clmul.Shim.PoolEntry.fillClause_placed hb h h1 h2 h3 h4 hm hk hD.claimAt) σ T p wp sc { a with reads := R } hoff inferInstance ProverAsm.Layout.TableFill.stopsOk_atStop m ⟨hE, hP⟩

/-- `FillGap` at the call gives the fact of `P05TableFillReturnAt`, with the bytes `a.reads`. -/
theorem fillEntry_of_gap {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {kind : TableKind} {a : FillArgs} {m : MachineData} (h : TableFillPre rt Sf σ T p wp cell tb sc kind a m)
    (hg : ProverAsm.Layout.TableFill.FillGap ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩) :
    ∃ R : BitVec 64 → Prop, ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, { a with reads := R }, m, none⟩ :=
  ⟨a.reads, ProverAsm.Layout.TableFill.entry_of_pre h.today hg⟩

open ProverAsm.Contract.Prove.Progress ProverAsm.Layout.X64.Build ProverAsm.Layout.TableFill in
/-- **The pool over the build, at each entry with `TausFit`**, from six named premises:

- `h_fillClaims`: the claims of a fill that run confined for a buffer of `bytecode_count` at a multiple of 8 do so at a multiple of 4. It is asked only where a claim has less stack than the claims of `KECCAK`
  take, or where `keccak_f` is not placed: else `fillClaimS_placed` proves it;
- `h_claimRoom`: if `S` is more than the least stack of the library, a worker's stack holds the frames of a claim above `S`;
- `h_sortHole`, `h_paddingKept`: the sort and `Table::padding` leave the hole unmapped, and `Table::padding` keeps the other live blocks (`sortHole_placed`, `paddingKept_placed`);
- `h_lanesCode`, `h_linearCode`: two functions that the build runs are placed. The frozen list `BuildBodies` does not name them. -/
theorem buildProgress_at
    (h_fillClaims : ∀ Sd kind, S ≤ Sd → Sd ≤ Sw → (Sd < rt.budget + 51608 ∨ Sd < 51888 ∨ ¬ ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k) →
      FillClaimIn rt Sd kind → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind)
    (h_claimRoom : rt.budget < S → S + 2728 ≤ Sw)
    (h_sortHole : ∀ Ss, IpnsortSpec rt Ss → IpnsortHoleSpec rt Ss)
    (h_paddingKept : ∀ Sp, PaddingSpec rt Sp → PaddingKeptSpec rt Sp)
    (h_lanesCode : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k)
    (h_linearCode : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Keccak.WitnessXor.code k) :
    P05BuildProgressAt rt S Sw Sbuild tb cell off := by
  intro hbp hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hB hS1 hS2 hSi _ _ hcpyM _ _ hSb hSl hSp hSf
    hSs hD1 hD2 hD3 hF1 hF2 hF3 hRA hRes hMem hFCI _ _ _ _ _ _ hBL hNC hPad _ hSort σ T p wp sc a htb hoff m ⟨hpre₀, hP, hτ⟩
  have hpre := hpre₀.today
  have hroom : S + 2728 ≤ Sw := by
    rcases Nat.lt_or_ge rt.budget S with h | h
    · exact h_claimRoom h
    · have h1 := hB.workerRuntime
      have h2 := hB.claim
      omega
  have plB : ∀ {c}, c ∈ BuildBodies → ∃ k, Placed c k := fun hc ↦ hbp _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have hbf : BodiesPlaced (RuntimeBodies ++ FillBodies) := fun c hc ↦ hbp c (by
    simp only [List.mem_append] at hc ⊢
    exact hc.elim (fun h ↦ .inl (.inl h)) .inr)
  obtain ⟨kt, hpT⟩ := plB (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [BuildBodies])
  obtain ⟨kj, hpJ⟩ := plB (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨kR, hpR⟩ := plB (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [BuildBodies])
  obtain ⟨kc, hpC⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨km, hpM⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [BuildBodies])
  obtain ⟨kL, hpL⟩ := h_lanesCode
  obtain ⟨kLin, hpLin⟩ := h_linearCode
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
        (fillClaims_today (fun c hc ↦ hbf c (List.mem_append_right _ hc)) hD1 hD2 h_fillClaims (hFCI kind)).claimAt σ T pool wp sc a ho hst stopsOk_atStop m he
  obtain ⟨Sr, Sd, S2', hs, h1, h2, h3, h4⟩ := hz.stacks hroom
  have hC := contracts_up hrc.1 h1
  have hf : FillsRun AtStop (rt.withBudget S) Sbuild k T p wp cell tb sc :=
    S4.fills_run (Sr := Sr) (Sp := Sp) hpk hs.lib hSf hC.2.2.2.2.2.2.2.2.1 hNC hSp (h_paddingKept Sp hPad) (fillsSpecOn_withBudget hfs)
  refine (build_run hc hs (buildLibs_of_contracts hrc hMem hRA (.of_spec hRes) (.of_spec hBL) htb hoff h1 h2 h3 h4 (.of_spec (h_sortHole Ss hSort)) hf)
    hC.2.2.2.2.2.2.2.2.2.2.2.1 hC.2.2.1 hC.1 hcpyM (buildPreAt_withBudget.2 hpre.held.1) hτ hpre.held.2).mono fun st hx ↦ ?_
  rcases hx with hx | ⟨hpc, hq⟩
  · exact .inr hx
  refine .inl ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := ProverAsm.Layout.X64.Build.Back.placed_of_build hpre.held.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-! ## The whole statement -/

/-- **The frozen P.05 is its two clauses on the table fills and on the build's progress**: the other ten hold with no premise. -/
theorem frozen_p05_iff : P05 rt S Sw tb cell off ↔ (S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off → RuntimeContracts rt S Sw tb cell off →
    (∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) ∧ ∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off) := by
  refine ⟨fun h a b c d ↦ ?_, fun h a b c d ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2⟩ := h a b c d
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, h3, -, h5, -, -, -, h9, h10⟩ := p05Rest a b c d
    exact ⟨h1, h2, h3, claimLib, fun hb ↦ ⟨coldProgress, (h5 hb).2⟩, fun _ ↦ buildEntry, fun _ _ ↦ buildColdSetup, freshPlacement, h9, h10, h a b c d⟩

/-- **The frozen P.05 from the proofs of today.** The two premises are frozen clauses, word for word:

- `h_tableFillReturn`: `tableFillReturn_at` proves it at each call with `Entry`. The frozen precondition does not give `Entry`: it lets a window hold the caller's `IN_TASK` byte (`not_p05`);
- `h_buildProgress`: `buildProgress_at` proves it at each entry with `TausFit`, from premises on the sizes and the code. -/
theorem frozen_p05_of (h_tableFillReturn : ∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) (h_buildProgress : ∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off) :
    P05 rt S Sw tb cell off :=
  frozen_p05_iff.2 fun _ _ _ _ ↦ ⟨h_tableFillReturn, h_buildProgress⟩

/-! ## A call where the frozen text can not hold -/

section
variable {v : TableVtable} {kind : TableKind} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : FillArgs} {m : MachineData} {i j : Nat}

/-- **At a call with `IN_TASK` in a window no list `R` gives `Entry`.** -/
theorem no_fillEntry (h : InRegions a.regions (tb + addrOf inTaskDtpoffLabel)) (R : BitVec 64 → Prop) :
    ¬ ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, { a with reads := R }, m, none⟩ :=
  fun he ↦ ProverX64V3Clmul.Shim.PoolEntry.inTask_not_window he.gap h

/-- **The frozen `P05` is false if one such call has an execution `t` that meets no stop**: `IN_TASK` is byte `j` of window `i`, which has the height, and byte `j` of its column is not `0`. The clause asks for the
column there and for `0`. -/
theorem not_p05 (h1 : BodiesPlaced (RuntimeBodies ++ FillBodies)) (h2 : RuntimeContracts rt S Sw tb cell off) (hS : S ≤ Sw) (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hoff : ScratchDtpoff off)
    (h3 : S ≤ Sd) (h4 : Sd ≤ Sw) (h5 : S + 72464 ≤ Sf) (h6 : 72464 + Sd + drainFrame ≤ Sf) (h7 : MemSpecs rt rt.budget) (hk : (v, kind) ∈ ProverAsm.Contract.Layout.tableKinds)
    (hD : FillClaimIn rt Sd kind) (ht : sc.tbs 0 = tb) (ho : sc.off = off) (hpre : TableFillPre rt Sf σ T p wp cell tb sc kind a m) (hP : PoolPlacement σ T p wp cell sc m.dmem)
    (hi : i < a.windows.length) (hh : a.windows[i].2 = a.height) (hj : j < (((kind.fill (a.ctx kind) a.out).getD i #[]).toList.flatMap K.toBytes).length)
    (he : ProverAsm.Statement.Commit.off a.windows[i].1 j = tb + addrOf inTaskDtpoffLabel) (hne : (((kind.fill (a.ctx kind) a.out).getD i #[]).toList.flatMap K.toBytes)[j] ≠ 0)
    {t : Nat → MachineState} (hr : ProverX64V3Clmul.DispKit.Trace t) (hbase : (t 0).data.fsBase = Host.tp) (h0 : t 0 = ⟨m, Kraken.label! v.fill⟩) (hs : ∀ n, ¬ AtStop (t n)) : ¬ P05 rt S Sw tb cell off := fun h ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := h hS hcell hoff h2
  obtain ⟨n, -, hn⟩ := (h Sf Sd h1 h2 h3 h4 h5 h6 h7 v kind hk hD σ T p wp sc a ht ho m ⟨hpre, hP⟩).along_trace hr hbase h0
  exact hn.elim (fun ⟨_, _, _, _, _, _, hit, _, _, hw⟩ ↦ hne (ProverX64V3Clmul.Shim.PoolEntry.inTask_column (hw i hi hh) hj he hit)) (hs n)

end

end

end

end Frozen.P05

#guard_axioms Frozen.P05.frozen_p05_iff
#guard_axioms Frozen.P05.frozen_p05_of
#guard_axioms Frozen.P05.tableFillReturn_at
#guard_axioms Frozen.P05.buildProgress_at
#guard_axioms Frozen.P05.fillClaimS_placed
#guard_axioms Frozen.P05.not_p05
