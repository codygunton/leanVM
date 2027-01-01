module

public import ProverAsm.Contract.Prove.PoolPlacesFrozen
public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
import ProverX64V3Clmul.Shim.PoolEntry.Entry
import ProverX64V3Clmul.Shim.PoolEntry.Placement
import ProverAsm.Heavy

/-!
# The build's entry, the pool's first setup and the new placement, without the clause on what a set-up writes (x86-64)

`P05BuildEntry`, `P05BuildColdSetup` and `P05FreshPlacement` speak of `PoolPlaces`, through `LeftReady`, `BuildDispatchAt` and `SetUp`. `PoolPlaces` has a clause `words`: the workers' thread-locals are off the statics that a set-up writes. Here are the
three statements over `PoolPlacesFrozen`, which has no such clause, in the same words but for the names; and the proof of each, with no further premise:

- **`p05_buildEntry_frozen`**: the state at 118, from what a return left (`LeftReadyFrozen`), for a process with no pool and with one. The proof hands the pool's places on, and reads nothing of `words`;
- **`p05_buildColdSetup_frozen`**: from `p05_buildColdSetup`, as `SetUp` gives `SetUpFrozen`;
- **`p05_freshPlacement_frozen`**: from `p05_freshPlacement`, as after a setup `SetUpFrozen` gives `SetUp` (`SetUpFrozen.setUp`).

**The image's addresses** are `ImageLink`, which lets two tables of equal bytes of one group be at one address (`GroupApart`). A statement that asks all objects of a group to be pairwise apart asks more, and follows (`GroupApart.of_pairwise`).
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **`SetUp` with `PoolPlacesFrozen`.** -/
structure SetUpFrozen [Kraken.Labels] (I : Image) (rt : Runtime) (S : Nat) (σ σ' : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (T : Nat) (p wp : BitVec 64) (m m' : MachineData) : Prop where
  ready : PoolReady σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  places : PoolPlacesFrozen σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  src : ∀ q, PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨
    2 ≤ T ∧ LateOwn σ' T σ'.tls q → (InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q) ∨
      InRange (lineBlock line).1 (lineBlock line).2 q ∨ ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)
  main : σ'.tls 0 = tb
  run : RtAt rt σ' m'.dmem
  file : FileAt I m'.dmem
  loader : LoaderAt I off m'
  image : ∀ r ∈ imageRegions I tb, Mapped m'.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m'.dmem
  std : StdUsable tb m'.dmem
  random : RandomStatics m'.dmem
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  kept : SetupKept S σ σ' tb (.static (poolLabel, 16) :: spawnObjs) m m'

/-- **`LeftReady` with `ReadyStateFrozen`.** -/
structure LeftReadyFrozen [Kraken.Labels] (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (mr : MachineData) : Prop where
  run : RtAt rt σ mr.dmem
  ready : ReadyStateFrozen σ tb cell off M mr.dmem
  safe : MemSafe I σ M
  file : FileAt I mr.dmem
  loader : LoaderAt I off mr
  image : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, Mapped mr.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped mr.dmem

/-- **`BuildDispatchAt` with `PoolPlacesFrozen`.** -/
def BuildDispatchAtFrozen [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (off : Nat) (hold rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  let low := rspOf m - BitVec.ofNat 64 S
  let guarded := (low, S + 2888) :: rs
  RtPre rt S σ m ∧ StackOffLive σ low (S + 8) ∧
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) ∧
    ∃ T < 2 ^ 64, TopologyAt T m.dmem ∧
      ((∃ line, ColdAt proveImage rt σ tb off line m ∧
        RegionsApart [(scratchCell tb off, scratchCellBytes), lineBlock line] guarded) ∨
       ∃ p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧
         (2 ≤ T → PoolPlacesFrozen σ T p wp cell sc m.dmem) ∧
         PoolPlacement σ T p wp cell sc m.dmem ∧
         ScratchPre T sc guarded ∧
         ProverAsm.Contract.Layout.BlocksOffPool σ p wp T sc.tbs m.dmem guarded)

/-- **`P05BuildEntry` over `LeftReadyFrozen` and `BuildDispatchAtFrozen`.** -/
def P05BuildEntryFrozen [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k σ (M : BitVec 64 → Prop) hold rs (st : MachineState),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 118) →
    let m := st.data
    let cell := tb + addrOf workerIdDtpoffLabel
    let low := rspOf m - BitVec.ofNat 64 S
    let guarded := (low, S + 2888) :: rs
    ImageLink proveImage tb → LeftReadyFrozen proveImage rt σ tb cell off M m →
    (∃ T < 2 ^ 64, TopologyAt T m.dmem) →
    RtPre rt S σ m → StackOffLive σ low (S + 8) →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) →
    (∀ q, InRegions guarded q → ¬ StartStatic q ∧ (M q → Still tb m.dmem q)) →
    (∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp cell sc m.dmem →
      PoolPlacement σ T p wp cell sc m.dmem) →
    BuildDispatchAtFrozen rt S σ tb off hold rs m

/-- **`P05BuildColdSetup` with `SetUpFrozen`.** -/
def P05BuildColdSetupFrozen [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → PoolInitSpec rt Si tb off → ImageLink proveImage tb →
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last =>
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧
        ∃ σ' p wp, SetUpFrozen proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      (ProverX64V3Clmul.DispKit.SetupStop rt last ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ last))
      ⟨m, Kraken.label! poolInitLabel⟩

/-- **`P05FreshPlacement` with `SetUpFrozen`.** -/
def P05FreshPlacementFrozen [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ (e : Entry) σ σ' line T p wp (m m' : MachineData),
    ImageLink e.image tb → ColdAt e.image rt σ tb off line m →
    SetUpFrozen e.image rt S σ σ' tb off line T p wp m m' →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q →
      ¬ InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem) q) →
    PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) m'.dmem

end

public section

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {S off T : Nat} {σ σ' : RtState} {tb cell p wp : BitVec 64} {line : BitVec 64 × Nat} {M : BitVec 64 → Prop} {m m' : MachineData}

theorem _root_.ProverAsm.Contract.Prove.EntryImage.SetUp.frozen (h : SetUp I rt S σ σ' tb off line T p wp m m') : SetUpFrozen I rt S σ σ' tb off line T p wp m m' :=
  ⟨h.ready, (poolPlaces_iff.mp h.places).1, h.src, h.main, h.run, h.file, h.loader, h.image, h.hole, h.std, h.random, h.saved, h.kept⟩

/-- A static that a set-up writes is one of the setups' objects, and it is neither `SCRATCH` nor `WORKER_ID`. -/
private theorem setupStatic_other {q : BitVec 64} (h : SetupStatic tb q) :
    ∃ o ∈ setupObjs, (o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (workerIdDtpoffLabel, 8)) ∧ InRange (o.at tb).1 (o.at tb).2 q := by
  rcases h with h | h
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (topoStatics_eq (tb := tb) ▸ h)
    have ⟨h1, h2⟩ := (by decide +kernel : ∀ o ∈ topoObjs, o ∈ setupObjs ∧ o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (workerIdDtpoffLabel, 8)) o ho
    exact ⟨o, h1, h2, hin⟩
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tb) ▸ h)
    have ⟨h1, h2⟩ := (by decide +kernel : ∀ o ∈ spawnObjs, o ∈ setupObjs ∧ o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (workerIdDtpoffLabel, 8)) o ho
    exact ⟨o, h1, h2, hin⟩

/-- **After a setup of a process with no pool, the workers' thread-locals are off what a set-up writes**: they are the dispatcher's own, its scratch line, or memory that the setup took. So `SetUpFrozen` gives `SetUp`. -/
theorem SetUpFrozen.setUp (hl : ImageLink I tb) (h : ColdAt I rt σ tb off line m) (hI : setupImage.Sub I) (su : SetUpFrozen I rt S σ σ' tb off line T p wp m m') :
    SetUp I rt S σ σ' tb off line T p wp m m' := by
  refine ⟨su.ready, poolPlaces_iff.mpr ⟨su.places, fun i _ hi q hq hx ↦ ?_⟩, su.src, su.main, su.run, su.file, su.loader, su.image, su.hole, su.std, su.random, su.saved, su.kept⟩
  have hx : SetupStatic (σ'.tls 0) q := hx
  rw [su.main] at hx
  obtain ⟨o, ho, ⟨n1, n2⟩, hin⟩ := setupStatic_other hx
  have ho := setupObj_in hI ho
  have hb := h.image _ (Obj.region (tb := tb) ho)
  have cell0 : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel
  have work0 : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by decide +kernel
  rcases su.src q (.inr (hq.imp (fun hq ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩) fun hq ↦ .inl ⟨i, hi, hq⟩)) with (hy | hy) | hy | ⟨hy, -⟩
  · rw [scratchCell_obj h.loader.scratch] at hy
    exact obj_disjoint hl ho (setupObj_in hI cell0) n1 hin hy
  · exact obj_disjoint hl ho (setupObj_in hI work0) n2 hin hy
  · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hy
    exact (hb.2 q hin).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hy
  · exact not_taken (BarFix.mapped hb.1 hin) (hb.2 q hin).1 hy

theorem BuildDispatchAt.frozen {hold rs : List (BitVec 64 × Nat)} (h : BuildDispatchAt rt S σ tb off hold rs m) : BuildDispatchAtFrozen rt S σ tb off hold rs m :=
  let ⟨h1, h2, h3, T, hT, ht, h4⟩ := h
  ⟨h1, h2, h3, T, hT, ht, h4.imp_right fun ⟨p, wp, sc, a1, a2, a3, a4, a5⟩ ↦ ⟨p, wp, sc, a1, a2, a3, fun h ↦ (poolPlaces_iff.mp (a4 h)).1, a5⟩⟩

end

variable [Host] {rt : Runtime} {S Si : Nat} {tb : BitVec 64} {off : Nat}

/-- With no pool the two states are the same. -/
theorem LeftReadyFrozen.of_uninit {I : Image} {σ : RtState} {cell : BitVec 64} {M : BitVec 64 → Prop} {m : MachineData} (h : LeftReadyFrozen I rt σ tb cell off M m) (hu : PoolUninit m.dmem) : LeftReady I rt σ tb cell off M m :=
  ⟨h.run, h.ready.of_uninit hu, h.safe, h.file, h.loader, h.image, h.hole⟩

/-- **The runtime's part of the state at 118**, from a warm or a cold process, with no premise on the statics that a set-up writes. -/
theorem p05_buildEntry_frozen : P05BuildEntryFrozen rt S tb off := by
  intro k σ M hold rs st hk hpc m cell low guarded hl h ⟨T, hT, ht⟩ hpre hso hhold hq hplace
  rcases h.ready.pool with hc | ⟨T', p, wp, sc, hb, ho, hr, hpl, hM⟩
  · exact (ProverX64V3Clmul.Shim.PoolEntry.p05_buildEntry k σ M hold rs st hk hpc hl (h.of_uninit hc.once) ⟨T, hT, ht⟩ hpre hso hhold hq hplace).frozen
  · obtain rfl : T' = T := ProverX64V3Clmul.Shim.PoolEntry.topologyAt_unique hr.1.1 ht
    exact ⟨hpre, hso, hhold, T', hT, ht, .inr ⟨p, wp, sc, hb, ho, hr, hpl, hplace _ _ _ _ hb ho hr, ProverX64V3Clmul.Shim.PoolEntry.warm_off hM hq⟩⟩

theorem p05_buildColdSetup_frozen : P05BuildColdSetupFrozen rt Si tb off := fun hb hs hl σ line T m h2 hT hc hst ht ↦
  (ProverX64V3Clmul.Shim.PoolEntry.p05_buildColdSetup hb hs hl σ line T m h2 hT hc hst ht).mono fun _ h ↦ h.imp_left fun ⟨a1, a2, σ', p, wp, su⟩ ↦ ⟨a1, a2, σ', p, wp, su.frozen⟩

theorem p05_freshPlacement_frozen (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : P05FreshPlacementFrozen rt S tb off := fun e σ σ' line T p wp m m' hl h su hg hline ↦
  ProverX64V3Clmul.Shim.PoolEntry.p05_freshPlacement rt S tb off e σ σ' line T p wp m m' hl h (su.setUp hl h (ProverX64V3Clmul.Shim.PoolEntry.entry_sub e)) hg hline

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_buildEntry_frozen
#guard_axioms Wave0.Runtime.p05_buildColdSetup_frozen
#guard_axioms Wave0.Runtime.p05_freshPlacement_frozen
