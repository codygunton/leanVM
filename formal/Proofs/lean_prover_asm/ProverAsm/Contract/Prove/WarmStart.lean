module

public import ProverAsm.Contract.Prove.ArgsFoot
public import ProverAsm.Contract.Prove.BuildEntry
public import ProverAsm.Contract.Prove.ReadyState
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Layout.X64.Build.Entry
import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Frag.Frame
public import ProverAsm.Contract.Prove.Assembly

/-!
# `BuildPre` at 118 from the facts of the state, for a pool that is set up

`WarmStart` lists what holds of the state `m` at directive 118 of `prove_execution`, with no reference to an earlier
state. `WarmStart.buildPre` gives `BuildPre` there. The state itself is taken as the warm state of `StartFacts`, and
the arguments are taken with the bytes that they are read from as their inputs (`onFoot`).

**Open.** Nothing here proves a `WarmStart`. A pool that is not set up yet is not covered.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Model.End
open ProverAsm.Layout.X64.Build (entryM entryM_rsp raise_iff entryM_toNat execAt_mapped blocksAt_mapped vecAt_mapped
  instrs_mapped shiftsFit_of_layoutOf)
open ProverX64V3Clmul.Runtime (inRange_iff)
open LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Parameters LeanVM.Extraction LeanVM

@[expose] public section

/-- The stack below the frame of 2888 bytes, and the frame. -/
def frameRegion (S : Nat) (m : MachineData) : BitVec 64 × Nat := (rspOf m - BitVec.ofNat 64 S, S + 2888)

/-- The caller's regions at 118: those that the build's arguments are read from, and the layout's blocks. -/
def callerRegions (a : BuildArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  argRegions a m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)

/-- All bytes of the image at `tb`. -/
def imageList [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  proveImageAll.fixed ++ proveImageAll.writable ++ proveImageAll.cells tb

/-- The bytes of the image that a warm call holds: what the image fixes, the statics of the pool, of its threads and
of `TABLES`, and the dispatcher's `IN_TASK` and `WORKER_ID`. -/
def warmList [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  proveImageAll.fixed ++ warmStatics.map (fun l ↦ (addrOf l.1, l.2)) ++
    [(tb + addrOf inTaskDtpoffLabel, 1), (tb + addrOf workerIdDtpoffLabel, 8)]

/-- **The state `m` at 118 with a pool that is set up**, the runtime at `σ`, `S` bytes of stack, the arguments `a`.

- `rows` to `liveIn`: the arguments are a run's, with its layout, and lie in memory; the steps' lanes only if `a`
  holds them (`BuildArgs.LanesHeld`), since a start after 2022 has freed them.
- `frame` to `hole`: the frame, the runtime and the image.
- `tables` to `tablesOff`: `TABLES` is built, its buffers are none of the caller's regions.
- `owned` to `readsOff`: the caller's regions are live or off the image, and apart.
- `tbs` to `thread`: the pool, its threads and the places of both. -/
structure WarmStartAt [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs)
    (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  rows : RunRows prog img steps a
  counters : RunCounters prog.logSize a
  layout : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)
  admitted : a.layout.shape.mu ≤ Whir.maxLogStack
  args : a.AtStart proveBuildLoc m m.dmem
  liveIn : proveBuildLoc.liveIn m
  eight : 8 ≤ S
  frame : OwnFrame σ 2888 m
  stackOffLive : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)
  align : (rspOf m).toNat % 16 = 0
  df : m.df = false
  runtime : RtPre rt S σ m
  link : ImageLink proveImageAll tb
  buildLink : BuildLink
  file : FileAt proveImageAll m.dmem
  loader : LoaderAt proveImageAll tlsOff m
  image : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  imageOffFrame : RegionsApart (imageList tb) [frameRegion S m]
  hole : HoleUnmapped m.dmem
  tables : GPowTablesAt σ m.dmem
  built : TablesBuilt m.dmem
  tablesOff : RegionsApart (gPowBlocks m.dmem) (callerRegions a m)
  owned : ∀ b ∈ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
    layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∈ σ.live
  layoutOffTaken : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken
  regions : Regions σ m S (argRegions a m)
  frameOff : RegionsApart [(rspOf m, 2888)] (argRegions a m)
  readsOff : RegionsApart (warmList tb) (buildReads proveBuildLoc m)
  tbs : sc.tbs 0 = tb
  offEq : sc.off = tlsOff
  ready : PoolAtStart cold σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  places : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  placed : PoolPlaced σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  inTask : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  scratchOff : ScratchPre T sc (frameRegion S m :: callerRegions a m)
  offPool : BlocksOffPool σ pool wp T sc.tbs m.dmem (frameRegion S m :: callerRegions a m)
  tlsOffImage : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q
  thread : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
    RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m)

/-- **`WarmStartAt` for a pool that is set up.** -/
abbrev WarmStart [Host] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs)
    (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop :=
  WarmStartAt none rt S σ tb tlsOff prog img steps a T pool wp sc m

/-- The state `m` with a pointer to its frame in RSI, as the state at the image's call. -/
def imageM (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsi (rspOf m) }

theorem imageM_rsp (m : MachineData) : rspOf (imageM m) = rspOf m := by
  show (m.regs.set64 .rsi (rspOf m)).get64 .rsp = _
  rfl

theorem imageM_rsi (m : MachineData) : reg (imageM m) .rsi = rspOf m := by
  show (m.regs.set64 .rsi (rspOf m)).get64 .rsi = _
  rfl

/-- These are bytes of the image. -/
theorem warmList_image [Kraken.Labels] {tb q : BitVec 64} (h : InRegions (warmList tb) q) :
    InRegions (imageList tb) q := by
  obtain ⟨r, hr, hq⟩ := h
  refine ⟨r, ?_, hq⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, warmStatics_prove l hl, rfl⟩))
  · have h1 : (inTaskDtpoffLabel, 1) ∈ proveImageAll.locals := by decide +kernel
    have h2 : (workerIdDtpoffLabel, 8) ∈ proveImageAll.locals := by decide +kernel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h1, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h2, rfl⟩)

theorem inRange_le {a q : BitVec 64} {n k : Nat} (h : InRange a n q) (hk : n ≤ k) : InRange a k q :=
  Nat.lt_of_lt_of_le h hk

namespace WarmStartAt
variable {cold : Option Nat}
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {q : BitVec 64}
variable (F : WarmStartAt cold rt S σ tb tlsOff prog img steps a T pool wp sc m)
include F

local notation "Hw" => warmHold σ tb T pool wp sc m.dmem

/-! ## The frame -/

theorem in_frame : InRange (frameRegion S m).1 (frameRegion S m).2 q ↔
    (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 2888 := by
  have h1 := F.runtime.1.1
  have h2 := F.frame.top
  unfold NoWrap at h2
  have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
  have hs : (rspOf m).toNat - S + (S + 2888) = (rspOf m).toNat + 2888 := by
    rw [← Nat.add_assoc, Nat.sub_add_cancel h1]
  have h := inRange_iff (q := q) (a := rspOf m - BitVec.ofNat 64 S) (n := S + 2888) (by rw [e, hs]; exact h2)
  rwa [e, hs] at h

/-- The stack of the function's entry is the stack and the frame. -/
theorem entry_frame : scratchRet (entryM m) (S + 2880) q ↔ InRange (frameRegion S m).1 (frameRegion S m).2 q := by
  have h2 := F.frame.top
  unfold NoWrap at h2
  rw [F.in_frame]
  exact raise_iff (k := 2880) F.runtime.1.1 (entryM_toNat h2) h2

theorem frame_split (h : InRange (frameRegion S m).1 (frameRegion S m).2 q) :
    scratchRet m S q ∨ InRange (rspOf m) 2888 q := by
  have h1 := F.runtime.1.1
  have h2 := F.frame.top
  unfold NoWrap at h2
  rw [F.in_frame] at h
  have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
  by_cases hq : q.toNat < (rspOf m).toNat
  · refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  · refine .inr ?_
    rw [inRange_iff h2]
    omega

theorem frame_of (h : scratch m S q ∨ Fragment.InFrag m 2888 q) :
    InRange (frameRegion S m).1 (frameRegion S m).2 q := by
  have h1 := F.runtime.1.1
  have h2 := F.frame.top
  have h8 := F.frame.low
  have hS := F.eight
  unfold NoWrap at h2
  rw [F.in_frame]
  rcases h with h | h
  · have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
    unfold scratch at h
    rw [inRange_iff (by rw [e]; omega), e] at h
    omega
  · have := (F.frame.inFrag_iff).mp h
    omega

theorem frame_of_rsp (h : InRange (rspOf m) 2888 q) : InRange (frameRegion S m).1 (frameRegion S m).2 q :=
  F.frame_of (.inr (rsp_frag h))

theorem frame_isSome (h : InRange (frameRegion S m).1 (frameRegion S m).2 q) : (m.dmem.get? q).isSome := by
  rcases F.frame_split h with h | h
  · exact BarFix.mapped (n := S + 8) F.runtime.1.2.2 h
  · exact BarFix.mapped F.frame.map h

theorem frame_off_live {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) :
    ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q := fun h ↦ by
  have hn := (F.runtime.2.2.1.2.2 b hb).2.1
  have h1 := F.runtime.1.1
  have h2 := F.frame.top
  have h3 := F.runtime.1.2.1
  have h8 := F.frame.low
  unfold NoWrap at h2
  rcases F.frame_split h with h | h
  · refine not_both_of_apart (F.stackOffLive b hb) hn ?_ hq h
    unfold NoWrap
    rw [Fragment.sub_toNat h1]
    omega
  · exact not_both_of_apart (F.frame.live b hb) hn F.frame.noWrap hq (rsp_frag h)

/-! ## The warm set -/

theorem callImage : CallImage proveImageAll σ tb tlsOff 0 0 (fun _ ↦ False) 0 0 (imageM m) := by
  have key : ∀ r ∈ imageList tb, Mapped (imageM m).dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σ 0 0 (fun _ ↦ False) 0 0 (imageM m) q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := F.image r hr
    refine ⟨h1, fun q hq ↦ ⟨(h2 q hq).1, (h2 q hq).2, ?_⟩⟩
    have hf : ¬ InRange (rspOf m) 2888 q := fun hx ↦
      F.imageOffFrame q ⟨r, hr, hq⟩ ⟨_, List.mem_singleton_self _, F.frame_of_rsp hx⟩
    rintro (hx | hx | hx | hx)
    · exact hx
    · rw [imageM_rsi] at hx
      exact hf (inRange_le hx (by decide))
    · unfold InRange at hx
      omega
    · unfold scratchRet at hx
      rw [imageM_rsp, BitVec.sub_zero] at hx
      exact hf (inRange_le hx (by decide))
  exact {
    link := F.link.link
    file := F.file
    loader := ⟨F.loader.got, F.loader.weak, F.loader.tls, F.loader.scratch, F.loader.cxa⟩
    held := {
      held := fun r hr ↦ key r (List.mem_append_left _ hr)
      cells := fun r hr ↦ key r (List.mem_append_right _ hr)
      cellsNoWrap := F.link.cellsNoWrap
      cellsGot := F.link.cellsGot
      cellsOff := F.link.cellsOff
      cellsApart := F.link.cellsApart } }

theorem warmBase : WarmBaseAt cold σ (imageM m) tb tlsOff 0 0 (fun _ ↦ False) 0 0 T pool wp
    (tb + addrOf workerIdDtpoffLabel) sc where
  image := F.callImage
  poolReady := F.ready
  tbs := F.tbs
  offEq := F.offEq
  inTask := F.inTask
  hole := F.hole
  cells := F.tlsOffImage
  threads := fun i h0 hi ↦ by
    rw [← F.tbs]
    exact fun hx ↦ (F.places (by omega)).cells i h0 hi _ hx (.inr (.inr (.inl rfl)))

/-- **A region that the pool, its threads and the scratches are off** holds no flat byte when it holds none of the
image's that a warm call holds. -/
theorem not_flat {r : BitVec 64 × Nat} (hr : r ∈ frameRegion S m :: callerRegions a m) (hq : InRange r.1 r.2 q)
    (hi : ¬ InRegions (warmList tb) q) : ¬ WarmFlat tb T sc q := by
  rintro (⟨r', hr', hx⟩ | ⟨r', hr', hx⟩ | hx | ⟨i, hiT, hx | hx⟩)
  · exact hi ⟨r', List.mem_append_left _ (List.mem_append_left _ hr'), hx⟩
  · exact hi ⟨r', List.mem_append_left _ (List.mem_append_right _ hr'), hx⟩
  · exact hi ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩
  · exact F.scratchOff q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hiT, List.mem_cons_self⟩, hx⟩ ⟨r, hr, hq⟩
  · by_cases h0 : 0 < i
    · refine F.offPool r hr q hq (.inr ⟨by omega, ?_⟩)
      rcases hx with hx | ⟨-, hx⟩
      · exact .inr ⟨i, h0, hiT, hx⟩
      · exact .inl (.inl ⟨i, h0, hiT, .inr hx⟩)
    · obtain rfl : i = 0 := by omega
      rcases hx with hx | ⟨h, -⟩
      · rw [F.tbs] at hx
        exact hi ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩
      · exact h0 h

/-- **The frame is off the warm set.** -/
theorem held_frame (h : (Hw).F q) : ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q := fun hq ↦ by
  rcases h with h | h | ⟨b, hb, -, hx⟩
  · exact hole_isSome F.hole (F.frame_isSome hq) h
  · exact F.not_flat List.mem_cons_self hq (fun hx ↦ F.imageOffFrame q (warmList_image hx)
      ⟨_, List.mem_singleton_self _, hq⟩) h
  · exact F.frame_off_live hb hx hq

/-- **A caller's region is off the warm set**, when it holds none of the image's bytes and none of the dispatcher's
thread's record, if that has one. -/
theorem not_held {r : BitVec 64 × Nat} (hr : r ∈ callerRegions a m) (hq : InRange r.1 r.2 q)
    (hm : (m.dmem.get? q).isSome) (hi : ¬ InRegions (warmList tb) q)
    (ht : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      ¬ InRange (threadOf m.dmem wp 0) threadBytes q) : ¬ (Hw).F q := by
  have hP := F.offPool r (List.mem_cons_of_mem _ hr) q hq
  rintro (h | h | ⟨b, hb, h, hx⟩)
  · exact hole_isSome F.hole hm h
  · exact F.not_flat (List.mem_cons_of_mem _ hr) hq hi h
  · rcases h with ⟨hT, rfl | rfl | ⟨i, hiT, ho, rfl⟩ | ⟨i, h0, hiT, rfl⟩⟩ | ⟨i, hiT, rfl⟩ | h
    · exact hP (.inl ⟨hT, .inl hx⟩)
    · exact hP (.inl ⟨hT, .inr (.inl hx)⟩)
    · by_cases h0 : 0 < i
      · rw [((F.ready.live hT).2.2.2 i h0 hiT).2.2.1 ho] at hx
        exact hP (.inr ⟨hT, .inl (.inl ⟨i, h0, hiT, .inl hx⟩)⟩)
      · obtain rfl : i = 0 := by omega
        exact ht hT ho hx
    · exact hP (.inr ⟨hT, .inl (.inl ⟨i, h0, hiT, .inl hx⟩)⟩)
    · exact F.scratchOff q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hiT,
        List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, hx⟩ ⟨r, List.mem_cons_of_mem _ hr, hq⟩
    · exact F.tablesOff q ⟨b, h, hx⟩ ⟨r, hr, hq⟩

/-- A live block of the caller's is off the warm set. -/
theorem live_not_held {r : BitVec 64 × Nat} (hr : r ∈ callerRegions a m) (hl : r ∈ σ.live) (hq : InRange r.1 r.2 q) :
    ¬ (Hw).F q := by
  have hla := F.runtime.2.2.1
  refine F.not_held hr hq (live_isSome hla hl hq) (fun hx ↦ let ⟨r', hr', hx⟩ := warmList_image hx
    ((F.image r' hr').2 q hx).2 r hl hq) fun hT ho
      hx ↦ ?_
  have hb := ((F.ready.live hT).2.2.1 0 F.warmBase.pos ho).1
  obtain rfl := live_eq hla hl hb hq hx
  have hp : InRange (threadOf m.dmem wp 0) threadBytes
      (threadOf m.dmem wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 0) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_offset (by decide)
  exact F.offPool _ (List.mem_cons_of_mem _ hr) _ hp (.inl ⟨hT, .inr (.inr ⟨0, F.warmBase.pos, ho,
    inRange_offset (by decide)⟩)⟩)

theorem entry : HeldAt Hw (S + 2880) σ (entryM m) :=
  { warmHold_held (m := imageM m) F.callImage F.runtime.2.2.1 F.ready F.hole with
    stack := fun _ hq hx ↦ F.held_frame hq (F.entry_frame.mp hx)
    got := warm_got (m := imageM m) F.callImage F.ready F.runtime.2.2.2.2.1 F.hole }

/-! ## The arguments -/

theorem live_byte {r : BitVec 64 × Nat} (hr : r ∈ callerRegions a m) (hl : r ∈ σ.live) (hq : InRange r.1 r.2 q) :
    CallerByte Hw (S + 2880) (entryM m) σ m q where
  some := live_isSome F.runtime.2.2.1 hl hq
  own := by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact F.runtime.2.2.1.1 r hl i hi
  got := byte_got (F.runtime.2.2.2.2.1.2.1 r hl) hq
  stack := fun hx ↦ F.frame_off_live hl hq (F.entry_frame.mp hx)
  held := F.live_not_held hr hl hq

theorem reads_mapped {r : BitVec 64 × Nat} (hr : r ∈ buildReads proveBuildLoc m) : 0 < r.2 ∧ Mapped m.dmem r.1 r.2 := by
  obtain ⟨h1, h2, h3, -⟩ := F.args
  unfold buildReads at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨Nat.succ_pos _, execAt_mapped h1⟩
  · exact ⟨Nat.succ_pos _, h3.1⟩
  · obtain ⟨_, hv, -⟩ := h2
    exact ⟨Nat.succ_pos _, vecAt_mapped hv⟩
  · refine ⟨?_, instrs_mapped h2⟩
    obtain ⟨_, ⟨_, -, -, hl, -⟩, -⟩ := h2
    dsimp only
    rw [wordOf_usizeAt hl, F.rows.size]
    have := Nat.two_pow_pos prog.logSize
    omega

theorem arg_live {r : BitVec 64 × Nat}
    (hr : r ∈ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) : r ∈ σ.live :=
  F.owned r (List.mem_append_left _ hr)

theorem mine {r : BitVec 64 × Nat} (hr : r ∈ argRegions a m) :
    0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → CallerByte Hw (S + 2880) (entryM m) σ m q := by
  have hc : r ∈ callerRegions a m := List.mem_append_left _ hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨h0, hm⟩ := F.reads_mapped h
    obtain ⟨⟨hn, hs⟩, ho, hg⟩ := F.regions.1 r hr
    refine ⟨h0, hn, fun q hq ↦ ⟨BarFix.mapped hm hq, fun hx ↦ ?_, byte_got hg hq, fun hx ↦ ?_,
      F.not_held hc hq (BarFix.mapped hm hq) (fun hx ↦ F.readsOff q hx ⟨r, h, hq⟩) fun hT hw hx ↦
        F.thread hT hw q ⟨_, List.mem_singleton_self _, hx⟩ ⟨r, h, hq⟩⟩⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ho i hi hx
    · rcases F.frame_split (F.entry_frame.mp hx) with hx | hx
      · refine not_both_of_apart hs hn ?_ hq hx
        have h1 := F.runtime.1.1
        have h3 := F.runtime.1.2.1
        unfold NoWrap
        rw [Fragment.sub_toNat h1]
        omega
      · exact F.frameOff q ⟨_, List.mem_singleton_self _, hx⟩ ⟨r, hr, hq⟩
  · have hl := F.arg_live h
    obtain ⟨-, hn, -, -, h0, -⟩ := F.runtime.2.2.1.2.2 r hl
    exact ⟨h0, hn, fun q hq ↦ F.live_byte hc hl hq⟩

/-- The placements' block is one of the layout's. -/
theorem place_mem : vecBlock m.dmem (off (proveBuildLoc.layout m) 72) 24 ∈
    layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨p, ⟨cp, hv0, -, -, hle, -⟩, -⟩, -⟩ := F.args
  have h0 : 0 < a.layout.placements.length := by
    rw [F.layout]
    exact placements_pos _ _ _
  have w0 := wordOf_usizeAt hv0
  have e0 : fieldOf m.dmem (off (proveBuildLoc.layout m) 72) 0 = wordOf m.dmem (off (proveBuildLoc.layout m) 72) 8 := by
    show wordOf m.dmem (off (proveBuildLoc.layout m) 72 + BitVec.ofNat 64 (8 * 0)) 8 = _
    rw [Nat.mul_zero, BitVec.add_zero]
  refine List.mem_append_right _ ?_
  unfold vecBuf
  rw [e0, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact List.mem_singleton_self _

theorem layout_live {b : BitVec 64 × Nat} (hb : b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) :
    b ∈ callerRegions a m ∧ b ∈ σ.live :=
  ⟨List.mem_append_right _ hb, F.owned b (List.mem_append_right _ hb)⟩

theorem layoutOff : LayoutOff proveBuildLoc (onFoot a m) m := fun d w hd hw ↦ by
  refine layoutAt_move F.args.2.2.2.2 (fun i hi ↦ hw i hi) fun q hq ↦ ?_
  obtain ⟨b, hb, hx⟩ := id hq
  obtain ⟨hc, hl⟩ := F.layout_live hb
  exact hd q (.inr (.inr hq)) (live_isSome F.runtime.2.2.1 hl hx)
    (fun h ↦ F.frame_off_live hl hx (F.frame_of_rsp h)) (F.layoutOffTaken q hq)

theorem buildRows : BuildRows (onFoot a m) := by
  have h := buildRows_of_run F.rows F.counters F.layout
  exact ⟨h.length, h.lanes, h.vars, h.carve, h.window, h.counts, h.counters, h.rows, h.keccak⟩

theorem buildIn : BuildIn rt Hw (S + 2880) S (entryM m) σ m (onFoot a m) := by
  have hp := F.layout_live F.place_mem
  exact {
    df := F.df
    align := F.align
    rt := F.runtime
    low := F.frame.low
    top := F.frame.top
    stack := fun _ hq ↦ F.entry_frame.mpr (F.frame_of hq)
    frame := fun _ hq ↦ ⟨F.frame.isSome F.runtime.1 F.eight hq, F.frame.byte hq, byte_got F.frame.got hq⟩
    offLive := F.frame.live
    liveIn := F.liveIn
    atStart := F.args
    at_ := fun hL d hd ↦ (at_foot F.args d hd).toAt hL
    inputs := fun q hq ↦ by
      rcases hq with ⟨r, hr, hq⟩ | hq | ⟨b, hb, hq⟩
      · exact .inl ((F.mine hr).2.2 q hq)
      · exact .inr hq
      · obtain ⟨hc, hl⟩ := F.layout_live hb
        exact .inl (F.live_byte hc hl hq)
    mine := fun _ hr ↦ F.mine hr
    apart := F.regions.2
    live := fun _ hb ↦ F.arg_live hb
    rows := F.buildRows
    shifts := by
      show ShiftsFit a.layout
      have h := F.admitted
      rw [F.layout] at h ⊢
      exact shiftsFit_of_layoutOf h
    placeWrap := (F.runtime.2.2.1.2.2 _ hp.2).2.1
    place := fun q hq ↦ ⟨.inr (.inr ⟨_, F.place_mem, hq⟩), F.live_byte hp.1 hp.2 hq⟩
    layoutOff := F.layoutOff }

/-! ## The precondition -/

theorem startFacts : StartFacts cold rt σ σ σ (imageM m) (entryM m) m tb tlsOff 0 0 (fun _ ↦ False) 0 0 T pool wp
    (tb + addrOf workerIdDtpoffLabel) sc (S + 2880) S (onFoot a m) := by
  have hla := F.runtime.2.2.1
  have hh : ProverAsm.Runtime.Held Hw σ m.dmem := warmHold_held (m := imageM m) F.callImage hla F.ready F.hole
  exact {
    warm := F.warmBase
    placed := F.placed
    lives := hla
    tables := F.tables
    built := F.built
    link := F.buildLink
    entry := F.entry
    start := F.warmBase.at F.tables hla F.entry hh hla fun _ hq ↦ F.entry_frame.mpr (F.frame_of hq)
    held := hh
    args := F.buildIn
    eight := F.eight }

/-- **`BuildPre` at 118 from the facts of the state.** -/
theorem buildPre : BuildPreAt cold rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m)
    m :=
  F.startFacts.buildPre

end WarmStartAt

end

#guard_axioms WarmStartAt.buildPre

end ProverAsm.Contract.Prove.EntryImage
