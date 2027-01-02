module

public import ProverAsm.Contract.Prove.PoolStays
public import ProverAsm.Contract.Prove.LeftCommit
public import ProverAsm.Contract.Prove.RetainedOf
public import ProverAsm.Contract.Prove.WarmDrop
public import ProverAsm.Contract.Prove.Handoff.PacketRun
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import all ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmBuild
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# The memory that the process keeps over the build and the trace's drop (118 to 2658)

The ready state at 2656 and at 2658, with its memory named: `WarmMem` of the pool, the threads and the lines that are there at that state. Each of its bytes was in the memory
`M` of the ready state at 118, or was the runtime's, unmapped or in a live block there (`SrcByte`).

- `StaysAt`: which bytes and blocks of the caller's stay as they are from the start, over the build (`WarmStartAt.stays`) and the drop (`EndAt.dropStays`);
- `RetainedAt`: these clauses for a state after the start; **`RetainedAt.off`**: its memory is off the objects that `M` is off (`retained_off`);
- `WarmStartAt.warmMem_sub`, `WarmStartAt.readyAt`: at 118 the pool's names are words of the memory, so `WarmMem` there is a part of `M`, and is the memory of a ready state;
- **`WarmStartAt.retained`**: over the build, from what the build's result says (`BuildEndAt`), for a pool that is there or one thread;
- **`EndAt.toReturnReady`**: over the drop of the trace, for every start: the memory is the same one. The machine reaches 2658 with it and with what `EndAt.toReturn` says;
- **`packets_retained`**: `packets_run` with `RetainedAt`, and the image's fixed bytes as at the start, at 2656 and at 2658, for the pool, the lines and the
  runtime of the same `PacketAt`, for a start with a pool that is there and for one with no pool and one thread. `RetainedCutsOf.packets` forgets the clauses.

The premises of `packets_retained` beside those of `packets_run`: at 118 the ready state with a memory `M` (`ReadyState`) that is off the runtime, the GOT slots and the image
(`MemSafe`).

**Open**: these two at the state that the run reaches at 118. A start with no pool and two threads or more is in `RetainedAll.lean`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

/-- **The memory that the process keeps at the state `m`**, from the start `m0` with the runtime at `σ` and the ready state's memory `M`: the ready state with the memory
`WarmMem` of the pool that is there, and where that memory comes from. `back`: a byte that the runtime or the heap can give at `m` is one at `m0`, so the clause goes on over the
next piece of the run. -/
structure RetainedAt [Host] (σ : RtState) (M : BitVec 64 → Prop) (m0 : MachineData) (σ' : RtState) (tb : BitVec 64) (tlsOff T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  ready : ReadyAt σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m.dmem) m
  back : ∀ q, SrcByte σ' m q → SrcByte σ m0 q
  src : ∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m.dmem q → M q ∨ SrcByte σ m0 q

/-- **What stays as it is from the start `m0`**, with the runtime at `σ`, to the state `m`, for a caller with memory of its own. `M` is the ready state's memory at the start and
`freed` the blocks that the run between the two hands back.

- `byte`: a byte of data memory off the heap, in none of `M`, of the statics that the calls share (`StatByte`), and of the stack and the frame;
- `block`: a live block that is not handed back and has no byte of `M` stays live, with its bytes;
- `warm`: the memory that the process keeps has no byte of such a block: each was in `M`, the runtime's, unmapped, or in a block that is handed back. -/
structure StaysAt [Host] (S : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (freed : List (BitVec 64 × Nat)) (m0 : MachineData) (σ' : RtState) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  byte : ∀ q, (m0.dmem.get? q).isSome → ProverAsm.Commit.X64.Keep.OffHeap σ q → ¬ M q → ¬ StatByte tb q → ¬ InRange (frameRegion S m0).1 (frameRegion S m0).2 q →
    m.dmem.get? q = m0.dmem.get? q
  block : ∀ b ∈ σ.live, b ∉ freed → (∀ q, InRange b.1 b.2 q → ¬ M q) → b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m.dmem.get? q = m0.dmem.get? q
  warm : ∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m.dmem q → M q ∨ σ.own q ∨ (m0.dmem.get? q).isNone ∨ ∃ b ∈ freed, b ∈ σ.live ∧ InRange b.1 b.2 q

/-- The blocks that the build and the trace's drop hand back, at 118. -/
abbrev buildFreed (a : BuildArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)

end

public section

/-- **The memory that is kept is off the regions `rs`** that `M` is off, if they are mapped at the start and off the runtime, the heap and the call's objects. -/
theorem RetainedAt.off [Host] {n unit cap tlsOff T : Nat} {σ σ' : RtState} {M R : BitVec 64 → Prop} {m0 m : MachineData} {tb pool wp buf : BitVec 64}
    {sc : Scratches} {rs : List (BitVec 64 × Nat)} (h : RetainedAt σ M m0 σ' tb tlsOff T pool wp sc m)
    (hr : ∀ r ∈ rs, Mapped m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m0 q) (hM : ∀ q, M q → ¬ InRegions rs q) :
    ∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m.dmem q → ¬ InRegions rs q := retained_off hr h.src hM

/-- **What the pool, its threads and the scratches keep** a dispatch or a thread uses, or it is in a scratch. -/
theorem poolPart_user [Host] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem} {q : BitVec 64}
    (h : PoolMem pool wp T d q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q) :
    Shared σ T pool wp cell sc d q ∨ InRegions (sc.regions T) q := by
  rcases h with h | h | ⟨i, hi, h | ⟨i0, l, hl, h⟩⟩ | ⟨h2, ⟨i, i0, hi, h⟩ | ⟨i, i0, hi, h⟩⟩
  · exact .inl (.inl (.inl h))
  · exact .inr h
  · exact .inl (.inr (.inl ⟨i, hi, .inr h⟩))
  · exact .inl (.inr (.inr ⟨by omega, .inl ⟨i, i0, hi, .inr ⟨l, hl, h⟩⟩⟩))
  · exact .inl (.inr (.inr ⟨h2, .inl ⟨i, i0, hi, h⟩⟩))
  · exact .inl (.inr (.inl ⟨i, hi, .inr h⟩))

/-- **Where a byte of `WarmMem` is, by its user**: a dispatch and the threads, a scratch, the dispatcher's `IN_TASK` or `SPAWN_HOOKS`, or `TABLES`' buffers. -/
theorem warmMem_user [Host] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem} {q : BitVec 64}
    (hc : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel) (h0 : 0 < T) (h : WarmMem σ T pool wp sc cell d q) :
    Shared σ T pool wp cell sc d q ∨ InRegions (sc.regions T) q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (spawnHooksCell (sc.tbs 0)) 16 q ∨
      InRegions (gPowBlocks d) q := by
  rcases h with h | (h | h | h | h) | h
  · exact (poolPart_user h).imp_right .inl
  · exact .inr (.inl (cell_regions h0 h))
  · exact .inl (.inr (.inl ⟨0, h0, .inr (hc ▸ h)⟩))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}

/-- The build's frame has, among its regions, what it frees and `IN_TASK`. -/
private theorem buildPre_frame (h : BuildPreAt none rt S σ T pool wp cell tb sc loc a m) : ∃ rs ro, (∀ r ∈ a.taken, r ∈ rs) ∧ (tb + addrOf inTaskDtpoffLabel, 1) ∈ rs ∧
    FragmentFrame σ pool wp cell T sc S loc.frameBytes rs m ro :=
  ⟨_, _, fun _ hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr))))),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))), h.2.2.1⟩

/-- `IN_TASK` is one of the regions that the scratches are off. -/
private theorem buildPre_scratch (h : BuildPreAt none rt S σ T pool wp cell tb sc loc a m) : ∃ rs, (tb + addrOf inTaskDtpoffLabel, 1) ∈ rs ∧ ScratchPre T sc rs :=
  ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _)))))), h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- What a dispatch and the threads use is none of what the build frees, and not `IN_TASK`; and `IN_TASK` is in no scratch. -/
private theorem buildPre_apart (h : BuildPreAt none rt S σ T pool wp cell tb sc loc a m) :
    (∀ q, Shared σ T pool wp cell sc m.dmem q → ¬ InRegions a.taken q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∧
      ∀ q, InRegions (sc.regions T) q → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  obtain ⟨rs, ro, h1, h2, hF⟩ := buildPre_frame h
  obtain ⟨rs', h3, hs⟩ := buildPre_scratch h
  refine ⟨fun q hq ↦ ?_, fun q hq hx ↦ hs q hq ⟨_, h3, hx⟩⟩
  have h := (hF.sharedApart.2.2.2.1 q hq).2.2.2
  exact ⟨fun ⟨b, hb, hx⟩ ↦ h ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (h1 b hb)), hx⟩,
    fun hx ↦ h ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ h2), hx⟩⟩

end

namespace WarmStartAt
variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m m' : MachineData} {q : BitVec 64} {lines : Nat → BitVec 64 × Nat} {M : BitVec 64 → Prop}

local notation "cell" => tb + addrOf workerIdDtpoffLabel

section
variable (F : WarmStart rt₀ S σ tb tlsOff prog img steps a T pool wp sc m)
include F

/-- **The pool's own bytes are the ready state's**, at the names that the start has: they are words of the memory. -/
theorem poolMem_sub (hR : ReadyState σ tb cell tlsOff M m.dmem)
    (h : PoolMem pool wp T m.dmem q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q) : M q := by
  have hP : PoolReady σ T pool wp cell sc m.dmem := F.ready
  have ht := F.tbs
  have ho := F.offEq
  by_cases h2 : 2 ≤ T
  · rcases hR.pool with hc | ⟨T', p', wp', sc', e1, e2, h3, -, hin⟩
    · exact absurd hc.once (ready_not_uninit hP h2)
    obtain ⟨rfl, hb, hs⟩ := poolReady_names h3 hP (ho.trans e2.symm)
    obtain ⟨rfl, rfl⟩ := hb h2
    refine (hin q ?_).1
    rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨-, h⟩
    · exact .inl h
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      rw [(hs i (List.mem_range.mp hi)).1, (hs i (List.mem_range.mp hi)).2, ho.trans e2.symm] at hr
      exact .inr (.inl ⟨r, List.mem_flatMap.mpr ⟨i, hi, hr⟩, h⟩)
    · unfold ThreadWord at h
      rw [(hs i hi).1] at h
      exact .inr (.inr (.inl ⟨i, hi, h⟩))
    · refine .inr (.inr (.inr ⟨h2, ?_⟩))
      rcases h with ⟨i, h0, hi, h⟩ | ⟨i, h0, hi, h⟩
      · rw [(hs i hi).1] at h
        exact .inl ⟨i, h0, hi, h⟩
      · rw [(hs i hi).1] at h
        exact .inr ⟨i, h0, hi, h⟩
  · have hT : T = 1 := by have := F.warmBase.pos; omega
    subst hT
    have s := (hP.1.2.2.2.1 0 Nat.one_pos).1
    rw [ht, ho] at s
    rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | h
    · exact absurd h.1 h2
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      obtain rfl : i = 0 := by have := List.mem_range.mp hi; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hR.thread q (.inl (by rw [← ht, ← ho]; exact h))
      obtain rfl := List.mem_singleton.mp hr
      rcases hR.pool with hc | ⟨T', p', wp', sc', e1, e2, h3, -, hin⟩
      · obtain ⟨l, h1, h4⟩ := hc.scratch
        rw [scratchAt_unique s (h1 0 Nat.one_pos).1] at h
        exact (h4 q h).1
      · obtain rfl := topologyAt_unique hP.1.1 h3.1.1
        have s' := (h3.1.2.2.2.1 0 Nat.one_pos).1
        rw [e1, e2] at s'
        rw [scratchAt_unique s s'] at h
        exact (hin q (.inr (.inl (line_regions Nat.one_pos h)))).1
    · obtain rfl : i = 0 := by omega
      refine hR.thread q (.inr (.inl ?_))
      rw [← ht]
      exact h.resolve_right fun hx ↦ absurd hx.1 (Nat.lt_irrefl 0)
    · exact absurd h.1 h2

/-- **The memory that the pool, the dispatcher and `TABLES` use at 118 is a part of the ready state's memory `M`.** -/
theorem warmMem_sub (hR : ReadyState σ tb cell tlsOff M m.dmem) (h : WarmMem σ T pool wp sc cell m.dmem q) : M q := by
  rcases h with h | h | h
  · exact F.poolMem_sub hR h
  · rw [F.tbs, F.offEq] at h
    exact hR.thread q h
  · exact hR.tablesMem q h

/-- The pool's own bytes at 118 are off what no dispatch writes. -/
theorem still_off (hR : ReadyState σ tb cell tlsOff M m.dmem)
    (h : PoolMem pool wp T m.dmem q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q) : ¬ Still tb m.dmem q := by
  have hP : PoolReady σ T pool wp cell sc m.dmem := F.ready
  by_cases h2 : 2 ≤ T
  · exact (hR.pool.resolve_left fun hc ↦ ready_not_uninit hP h2 hc.once).still_off hP F.offEq h
  have hT : T = 1 := by have := F.warmBase.pos; omega
  subst hT
  -- with one thread: the dispatcher's cell, its line and its number
  have key : (∃ l ∈ [(scratchDtpoffLabel, scratchCellBytes), (workerIdDtpoffLabel, 8)], InRange (tb + addrOf l.1) l.2 q) ∨
      ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ InRegions (sc.regions 1) q := by
    rcases h with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | h
    · exact absurd h.1 h2
    · obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr
      obtain rfl : i = 0 := by have := List.mem_range.mp hi; omega
      rcases List.mem_cons.mp hr' with rfl | hr'
      · refine .inl ⟨_, List.mem_cons_self, ?_⟩
        rw [F.tbs, F.offEq, scratchCell_obj F.loader.scratch] at h
        exact h
      · obtain rfl := List.mem_singleton.mp hr'
        exact .inr ⟨_, line_live (cold := none) hP Nat.one_pos h, h, _, hr, h⟩
    · obtain rfl : i = 0 := by omega
      refine .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [← F.tbs]
      exact h.resolve_right fun hx ↦ absurd hx.1 (Nat.lt_irrefl 0)
    · exact absurd h.1 h2
  have hloc : ∀ l ∈ [(scratchDtpoffLabel, scratchCellBytes), (workerIdDtpoffLabel, 8)], l ∈ proveImageAll.locals ∧ l ≠ (spawnHooksDtpoffLabel, 16) := by decide +kernel
  have hcell : ∀ {l}, l ∈ proveImageAll.locals → (tb + addrOf l.1, l.2) ∈ proveImageAll.cells tb := fun hl ↦ List.mem_map.mpr ⟨_, hl, rfl⟩
  rintro (hx | ⟨l, hl, hx⟩ | hx)
  · rcases key with ⟨l, hl, hq⟩ | ⟨_, -, -, hq⟩
    · obtain ⟨b, hb, hx⟩ := hx
      exact ((F.image _ (List.mem_append_right _ (hcell (hloc l hl).1))).2 q hq).2 b (gPow_live F.tables hb) hx
    · exact (F.placed.buffers q hx).2 hq
  · have hs := static_image (tb := tb) (proveImageAll_statics.statics l hl)
    rcases key with ⟨l', hl', hq⟩ | ⟨b, hb, hq, -⟩
    · exact F.link.cellsOff (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr ⟨l, proveImageAll_statics.statics l hl, rfl⟩)) _ (hcell (hloc l' hl').1) q hx hq
    · exact ((F.image _ hs).2 q hx).2 b hb hq
  · rcases key with ⟨l', hl', hq⟩ | ⟨b, hb, hq, -⟩
    · exact F.link.cellsApart l' (hloc l' hl').1 _ proveImageAll_statics.hooks (hloc l' hl').2 q hq hx
    · exact ((F.image _ (List.mem_append_right _ (hcell proveImageAll_statics.hooks))).2 q hx).2 b hb hq

/-- **The ready state at 118 with the memory `WarmMem`**, from the ready state with a memory `M` that is safe. -/
theorem readyAt (hR : ReadyState σ tb cell tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    ReadyAt σ tb cell tlsOff (WarmMem σ T pool wp sc cell m.dmem) m := by
  have hP : PoolReady σ T pool wp cell sc m.dmem := F.ready
  have hla := F.runtime.2.2.1
  have hw : PoolWarm σ tb cell tlsOff (WarmMem σ T pool wp sc cell m.dmem) m.dmem :=
    ⟨T, pool, wp, sc, F.tbs, F.offEq, hP, F.places, fun p hp ↦ ⟨.inl hp, F.still_off hR hp⟩⟩
  exact {
    ready := { hR with
      pool := .inr hw
      tablesMem := fun p hp ↦ .inr (.inr hp)
      thread := fun p hp ↦ .inr (.inl (by rw [F.tbs, F.offEq]; exact hp)) }
    warm := hw
    safe := fun p hp ↦ hS p (F.warmMem_sub hR hp)
    map := fun p hp ↦ by
      rcases warmMem_kind hP F.tables hp with ⟨b, hb, hx⟩ | ⟨i, hi, hx⟩ | ⟨r, hr, hx⟩
      · exact live_isSome hla hb hx
      · exact (PoolReady.tlsByte hP hi hx).1
      · rw [F.tbs] at hr
        exact BarFix.mapped (F.image r (List.mem_append_right _ hr)).1 hx
    image := F.image
    live := hla
    hole := F.hole }

/-- What a dispatch and the threads use is none of what the build frees, and not `IN_TASK`; and `IN_TASK` is in no scratch. -/
theorem build_apart : (∀ q, Shared σ T pool wp cell sc m.dmem q → ¬ InRegions a.taken q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∧
    ∀ q, InRegions (sc.regions T) q → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := buildPre_apart (a := onFoot a m) F.buildPre

/-- The stack and the frame are in the frame's region. -/
theorem code_frame (h : CodeByte S m q) : InRange (frameRegion S m).1 (frameRegion S m).2 q :=
  h.elim (fun h ↦ inRange_le h (show S + 8 ≤ S + 2888 by omega)) fun h ↦ F.frame_of (.inr h)

/-- `IN_TASK` is one of the image's regions. -/
theorem inTask_image : InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ CodeByte S m q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun hq ↦ by
  have h : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageList tb := List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩)
  exact ⟨fun hx ↦ F.imageOffFrame q ⟨_, h, hq⟩ ⟨_, List.mem_singleton_self _, F.code_frame hx⟩, ((F.image _ h).2 q hq).2⟩

/-- **The bytes that a dispatch must keep** are off the pool, the threads, the scratches and what the build frees. -/
theorem keep_off (h : KeepByte sc m.dmem q) : PoolOff σ T pool wp sc m.dmem q ∧ ¬ InRegions a.taken q := by
  obtain ⟨h1, h2⟩ := F.build_apart
  rcases h with hq | hq
  · obtain ⟨h1, h2⟩ := F.placed.buffers q hq
    exact ⟨⟨fun hx ↦ h1 (.inl (.inl hx)), fun hx ↦ h1 (late_shared (.inr hx)), h2⟩, fun ⟨b, hb, hx⟩ ↦
      F.tablesOff q hq ⟨b, List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)), hx⟩⟩
  · rw [F.tbs] at hq
    exact ⟨⟨fun hx ↦ (h1 q (.inl (.inl hx))).2 hq, fun hx ↦ (h1 q (late_shared (.inr hx))).2 hq, fun hx ↦ h2 q hx hq⟩, fun ⟨b, hb, hx⟩ ↦
      (F.inTask_image hq).2 b (F.taken_live hb) hx⟩

/-- **They and the statics that a call reads are off the stack and the frame.** -/
theorem keep_code (h : KeepByte sc m.dmem q ∨ ReadyByte q) : ¬ CodeByte S m q := by
  rcases h with (⟨b, hb, hq⟩ | hq) | ⟨l, hl, hq⟩
  · exact fun hx ↦ F.frame_off_live (gPow_live F.tables hb) hq (F.code_frame hx)
  · rw [F.tbs] at hq
    exact (F.inTask_image hq).1
  · exact fun hx ↦ F.imageOffFrame q ⟨_, static_image (proveImageAll_statics.statics l hl), hq⟩ ⟨_, List.mem_singleton_self _, F.code_frame hx⟩

/-- **What the build writes, with `IN_TASK` left out**: it is clear at both ends. -/
theorem build_same (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') :
    SameOutside m.dmem m'.dmem fun q ↦ DispatchMem S σ pool wp T sc m q ∨ InRegions a.taken q ∨ CodeByte S m q := by
  obtain ⟨_, -, -, -, -, -, -, -, hit, -, hsame, -⟩ := hE
  have hbyte : m'.dmem.get? (tb + addrOf inTaskDtpoffLabel) = m.dmem.get? (tb + addrOf inTaskDtpoffLabel) := (zero_byte hit).trans (zero_byte F.inTask).symm
  refine fun q hq ↦ ?_
  by_cases hi : InRange (tb + addrOf inTaskDtpoffLabel) 1 q
  · rw [BarFix.one hi]
    exact hbyte
  refine hsame q ?_
  rintro (hx | hx | ⟨r, hr, hx⟩ | hx)
  · exact hq (.inl hx)
  · exact hi hx
  · refine hq (.inr (.inr (.inr ?_)))
    obtain ⟨i, hi', rfl⟩ := range_offset hx
    simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact inFrag_slot (o := 0) (n := 472) (by decide) hi'
    · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi'
  · exact hq (.inr (.inl hx))

/-- **The ready state at 2656**, from the build's result: the memory that is kept is `WarmMem` of the lines that the build leaves, and each of its bytes was in `M`, or was the
runtime's, unmapped or in a live block at 118. -/
theorem retained (hR : ReadyState σ tb cell tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M)
    (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') (hh : HoleKept m m') :
    RetainedAt σ M m σ' tb tlsOff T pool wp { sc with lines := lines } m' := by
  have hA := (F.readyAt hR hS).toReadyOff
  have hs := F.build_same hE
  have hsub := fun q ↦ F.warmMem_sub (q := q) hR
  have hP : PoolReady σ T pool wp cell sc m.dmem := F.ready
  have hfl : ∀ b ∈ a.taken, b ∈ σ.live := fun b hb ↦ F.taken_live hb
  have hap := F.build_apart.1
  have hcode := fun q ↦ F.keep_code (q := q)
  have hoff := fun q ↦ F.keep_off (q := q)
  have hl := F.link.link
  have hu := F.hole
  have e1 := F.tbs
  have e2 := F.offEq
  obtain ⟨_, -, -, -, -, -, hD, hk, -⟩ := hE
  clear F hR hS
  subst e1 e2
  obtain ⟨h1, h2, -, h4⟩ := hA.dispatch hl hP hD hk hs hfl (fun q hq hx ↦ (hap q hx).1 hq) hcode hoff
  exact ⟨⟨h2, fun q hq ↦ hh q hq (hu q hq)⟩, fun _ hq ↦ h1.src hq, fun q hq ↦ (h4 q (.inr hq)).elim (fun hx ↦ .inl (hsub q hx)) fun hx ↦ freed_src hfl (.inr hx)⟩

/-- **What the pool, its threads and the scratches use** is of the ready state's memory `M`, or a static that the calls share. -/
theorem user_kind (hR : ReadyState σ tb cell tlsOff M m.dmem) (h : PoolLate σ pool wp T sc.tbs m.dmem q ∨ InRegions (sc.regions T) q) : M q ∨ StatByte tb q := by
  rcases h with (h | ⟨h2, h⟩) | h
  · exact .inl (F.poolMem_sub hR (.inl h))
  · exact (lateMem_iff.mp h).imp (fun h ↦ F.poolMem_sub hR (.inr (.inr (.inr ⟨h2, h⟩)))) fun h ↦ .inr (.inl h)
  · exact .inl (F.poolMem_sub hR (.inr (.inl h)))

/-- **What stays over the build**, for a pool that is there or one thread. -/
theorem stays (hR : ReadyState σ tb cell tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M)
    (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') :
    StaysAt S σ M tb (buildFreed a m) m σ' T pool wp { sc with lines := lines } m' where
  byte q hm ho hM hs hf := by
    have hu := fun h ↦ (F.user_kind hR h).elim hM hs
    exact F.byte_same hE hm ho.1 hf (fun h ↦ hM (hR.thread q (.inr (.inr (.inl h))))) (fun ⟨b, hb, hx⟩ ↦ ho.2 b (F.taken_live hb) hx) (fun h ↦ hu (.inl h)) fun h ↦ hu (.inr h)
  block b hb hn hM := by
    have hu : ∀ q, InRange b.1 b.2 q → ¬ (PoolLate σ pool wp T sc.tbs m.dmem q ∨ InRegions (sc.regions T) q) := fun q hq h ↦ (F.user_kind hR h).elim (hM q hq) fun h ↦ by
      obtain ⟨r, hr, hx⟩ := stat_image h
      refine ((F.image r ?_).2 q hx).2 b hb hq
      unfold imageList
      rw [List.append_assoc]
      exact List.mem_append_right _ hr
    exact F.kept hE hb (fun q hq ⟨c, hc, hx⟩ ↦ hn (List.mem_append_left _ (live_eq F.runtime.2.2.1 hb (F.taken_live hc) hq hx ▸ hc))) (fun q hq h ↦ hu q hq (.inr h))
      fun q hq h ↦ hu q hq (.inl h)
  warm := by
    have hA := (F.readyAt hR hS).toReadyOff
    have hs := F.build_same hE
    have hsub := fun q ↦ F.warmMem_sub (q := q) hR
    have hP : PoolReady σ T pool wp cell sc m.dmem := F.ready
    have hfl : ∀ b ∈ a.taken, b ∈ σ.live := fun b hb ↦ F.taken_live hb
    have hap := F.build_apart.1
    have hcode := fun q ↦ F.keep_code (q := q)
    have hoff := fun q ↦ F.keep_off (q := q)
    have hl := F.link.link
    have e1 := F.tbs
    have e2 := F.offEq
    obtain ⟨_, -, -, -, -, -, hD, hk, -⟩ := hE
    clear F hR hS
    subst e1 e2
    obtain ⟨-, -, -, h4⟩ := hA.dispatch hl hP hD hk hs hfl (fun q hq hx ↦ (hap q hx).1 hq) hcode hoff
    exact fun q hq ↦ (h4 q (.inr hq)).elim (fun hx ↦ .inl (hsub q hx)) fun hx ↦ .inr (hx.imp_right fun hx ↦ hx.imp_right fun ⟨b, hb, hx⟩ ↦
      ⟨b, List.mem_append_left _ hb, hfl b hb, hx⟩)

end
end WarmStartAt

/-! ## The trace's drop -/

section
variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ σ' σd : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {a : BuildArgs} {T T₀ : Nat} {pool wp pool₀ wp₀ : BitVec 64} {sc sc0 : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness}
  {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64} {hold bs : List (BitVec 64 × Nat)}
  {m m1 m2 : MachineData} {q : BitVec 64} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {cold : Option Nat}

section
variable (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q iv pi p hold bs m m1) (t : TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList bs m m1)
  (F : WarmStartAt cold rt₀ S σ tb tlsOff prog img steps a T₀ pool₀ wp₀ sc0 m) (htb : sc.tbs 0 = tb)
include E t F htb

/-- **The memory that is kept at 2656 is off the trace's blocks and off the callees' stack.** -/
theorem EndAt.warm_off (h : WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem q) : ¬ InRegions bs q ∧ ¬ scratchRet m1 S q := by
  have H := E.state
  have hT : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := H.ready.1.1
    exact h1
  have himg : ∀ r ∈ imageList tb, InRange r.1 r.2 q → ¬ InRegions bs q ∧ ¬ scratchRet m1 S q := fun r hr hq ↦ by
    refine ⟨fun ⟨b, hb, hx⟩ ↦ ((E.image r hr).2 q hq).2 b (t.lend.live b hb) hx, fun hx ↦ F.imageOffFrame q ⟨r, hr, hq⟩ ⟨_, List.mem_singleton_self _, ?_⟩⟩
    unfold scratchRet at hx
    rw [E.rsp] at hx
    exact inRange_le hx (show S + 8 ≤ S + 2888 by omega)
  have hc : ∀ {l}, l ∈ proveImageAll.locals → (tb + addrOf l.1, l.2) ∈ imageList tb := fun hl ↦ List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩)
  rcases warmMem_user (by rw [htb]) hT h with h | h | h | h | ⟨b, hb, h⟩
  · exact ⟨fun hx ↦ t.lend.shared q hx h, (shared_safe H.ready H.frame h).2.1⟩
  · exact ⟨fun hx ↦ t.lend.scratch q hx h, fun hx ↦ H.frame.stackScratch hx h⟩
  · rw [htb] at h
    exact himg _ (hc proveImageAll_statics.inTask) h
  · rw [htb] at h
    exact himg _ (hc proveImageAll_statics.hooks) h
  · exact ⟨fun ⟨c, hc, hx⟩ ↦ E.tablesApart.freed b hb (live_eq H.rt.2.2.1 (gPow_live E.tables hb) (t.lend.live c hc) h hx ▸ hc), E.tablesApart.stack q ⟨b, hb, h⟩⟩

/-- **The ready state over the drop**: the memory that is kept is the same one, and the piece of the run writes the callees' stack only. -/
theorem EndAt.dropReady (Z : ProverAsm.Commit.X64.Ood.Entry.Quiet (lendRt rt bs) S (lend σ' bs) [] noVec m1 σd m2) (hR : ReadyAt σ' tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) m1) :
    WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) m2.dmem = WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem ∧ ReadyAt σd tb (tb + addrOf workerIdDtpoffLabel) tlsOff (WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) m2.dmem) m2 ∧
      HeapSeg (scratchRet m1 S) σ' m1 σd m2 := by
  have hbl : ∀ q, InRegions bs q → SrcByte σ' m1 q := fun q ⟨b, hb, hx⟩ ↦ .inr (.inr ⟨b, t.lend.live b hb, hx⟩)
  have hseg : HeapSeg (scratchRet m1 S) σ' m1 σd m2 := {
    own := fun q hq ↦ by
      rcases Z.own q hq with (h | h) | h
      · exact .inl h
      · exact hbl q h
      · exact .inr (.inl h)
    live := fun b hb q hq ↦ by
      rcases Z.newLive b hb with h | h
      · exact .inr (.inr ⟨b, (mem_lend.mp h).1, hq⟩)
      · rcases Z.block b h q hq with (h | h) | h
        · exact .inl h
        · exact hbl q h
        · exact .inr (.inl h)
    gone := fun q hq ↦ by
      by_contra hx
      have hm : (m1.dmem.get? q).isSome := by
        by_contra h
        exact hx (.inr (.inl (by simpa using h)))
      exact isNone_not_some hq (Z.kept q (fun h ↦ h.elim (fun h ↦ hx (.inl h)) fun h ↦ hx (hbl q h)) hm)
    same := Z.same.mono fun q hq ↦ by
      rcases hq with (h | h) | h | h | ⟨_, h, -⟩
      · exact .inl h
      · exact (hbl q h).heap
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
      · cases h }
  have hthr : SameThreads σ' σd := Z.threads
  have hM : ∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem q → m2.dmem.get? q = m1.dmem.get? q := fun q hq ↦
    have h := E.warm_off t F htb hq
    drop_same Z (hR.map q hq) (hR.safe q hq).1 h.1 h.2
  have hS : ∀ q, ReadyByte q → m2.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    have hn := hR.ready_src hq
    obtain ⟨l, hl, hin⟩ := hq
    refine drop_same Z (by_contra fun h ↦ hn (.inr (.inl (by simpa using h)))) (fun h ↦ hn (.inl h)) (fun h ↦ hn (hbl q h)) fun hx ↦
      F.imageOffFrame q ⟨_, static_image (proveImageAll_statics.statics l hl), hin⟩ ⟨_, List.mem_singleton_self _, ?_⟩
    unfold scratchRet at hx
    rw [E.rsp] at hx
    exact inRange_le hx (show S + 8 ≤ S + 2888 by omega)
  have hW : WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) m2.dmem = WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem :=
    warmMem_same hthr hM (gPowBlocks_same fun i hi ↦ hS _ ⟨(gPowTablesLabel, 56), by decide +kernel, ProverAsm.Runtime.inRange_add hi⟩)
  refine ⟨hW, ⟨?_, fun q hq ↦ Z.hole q hq (hR.hole q hq)⟩, hseg⟩
  rw [hW]
  exact hR.toReadyOff.step hseg hthr Z.liveApart hM hS fun b hb q hq hx ↦ Z.live b (mem_lend.mpr ⟨hb, fun h ↦ (E.warm_off t F htb hx).1 ⟨b, h, hq⟩⟩)

omit htb in
/-- **What stays over the drop too**, of what stayed over the build. -/
theorem EndAt.dropStays {M : BitVec 64 → Prop} (Z : ProverAsm.Commit.X64.Ood.Entry.Quiet (lendRt rt bs) S (lend σ' bs) [] noVec m1 σd m2)
    (hK : RetainedAt σ M m σ' tb tlsOff T pool wp sc m1) (hY : StaysAt S σ M tb (buildFreed a m) m σ' T pool wp sc m1)
    (hW : WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) m2.dmem = WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) :
    StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc m2 := by
  have hstk : ∀ q, ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q → ¬ scratchRet m1 S q := fun q hf hx ↦ hf (by
    unfold scratchRet at hx
    rw [E.rsp] at hx
    exact inRange_le hx (show S + 8 ≤ S + 2888 by omega))
  exact {
    byte := fun q hm ho hM hs hf ↦ by
      have e := hY.byte q hm ho hM hs hf
      have hn : ¬ SrcByte σ' m1 q := fun h ↦ by
        rcases hK.back q h with h | h | ⟨b, hb, h⟩
        · exact ho.1 h
        · exact isNone_not_some h hm
        · exact ho.2 b hb h
      exact (drop_same Z (e ▸ hm) (fun h ↦ hn (.inl h)) (fun ⟨b, hb, h⟩ ↦ hn (.inr (.inr ⟨b, t.lend.live b hb, h⟩))) (hstk q hf)).trans e
    block := fun b hb hn hM ↦ by
      obtain ⟨h1, h2⟩ := hY.block b hb hn hM
      obtain ⟨h3, h4⟩ := drop_block E t Z h1 (fun hx ↦ hn (List.mem_append_right _ (t.same ▸ hx))) fun q hq ↦ hstk q (F.frame_off_live hb hq)
      exact ⟨h3, fun q hq ↦ (h4 q hq).trans (h2 q hq)⟩
    warm := fun q hq ↦ hY.warm q (hW ▸ hq) }

end

/-- **From 2656 to 2658, with the memory that is kept**: what `EndAt.toReturn` says, `RetainedAt` at 2658 with the memory of 2656, and what stays (`StaysAt`). `hK`, `hY`: these
two at 2656. -/
theorem EndAt.toReturnReady {M : BitVec 64 → Prop} {k Sd : Nat} (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q iv pi p hold bs m m1)
    (t : TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList bs m m1) (F : WarmStartAt cold rt₀ S σ tb tlsOff prog img steps a T₀ pool₀ wp₀ sc0 m) (htb : sc.tbs 0 = tb)
    (hK : RetainedAt σ M m σ' tb tlsOff T pool wp sc m1) (hY : StaysAt S σ M tb (buildFreed a m) m σ' T pool wp sc m1)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hdrop : DropTraceSpecNoStop rt Sd) (hSd : Sd + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
      σd.live = bs.foldl List.erase σ'.live ∧ EndAt rt S σ σd T pool wp tb tlsOff sc a w Q iv pi p hold [] m st.data ∧
      witnessBlocks st.data.dmem (proveBuildLoc.witness m) = witnessBlocks m1.dmem (proveBuildLoc.witness m) ∧
      layoutBlocks a.layout st.data.dmem (frameAt st.data 1896) = layoutBlocks a.layout m1.dmem (frameAt m1 1896) ∧
      gPowBlocks st.data.dmem = gPowBlocks m1.dmem ∧
      WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) st.data.dmem = WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem ∧ RetainedAt σ M m σd tb tlsOff T pool wp sc st.data ∧
      StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc st.data)
      ⟨m1, Host.addrOf (k + 2656)⟩ := by
  obtain rfl := t.now
  have H := E.state
  refine (drop_quiet_live hp hdrop hSd H.rt H.align H.frame H.df ⟨_, _, _, t.at_⟩ t.regions t.lend.live).mono
    fun st ⟨hpc, σd, Z, hi, hdf, hsav, hlv⟩ ↦ ?_
  have hE := E.drop t Z F hi hdf (hsav .rbp rfl)
  obtain ⟨hW, hR, hseg⟩ := E.dropReady t F htb Z hK.ready
  refine ⟨hpc, σd, hlv, hE, drop_witness E t Z, hE.layoutSame.trans E.layoutSame.symm, hE.tablesSame.trans E.tablesSame.symm, hW, ⟨hR,
    fun q hq ↦ hK.back q (hseg.src hq), fun q hq ↦ hK.src q (hW ▸ hq)⟩, E.dropStays t F Z hK hY hW⟩

end

end

#guard_axioms RetainedAt.off
#guard_axioms WarmStartAt.readyAt
#guard_axioms WarmStartAt.retained
#guard_axioms EndAt.toReturnReady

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

/-- **`EndCut` with the memory that the process keeps**: at 2656 and at 2658, `RetainedAt` for the pool and the runtime of the packet there, from the start `m` with the runtime at
`σ` and the ready state's memory `M`. The drop leaves this memory as it is. And the bytes that the image fixes are as at the start, and what stays
(`StaysAt`). `WitnessKept`: the whole `Witness`, for the witness `w` of the packet. -/
def RetainedCut [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (stop : MachineState) : Prop :=
  ∃ σb T pool wp sc chunk w, 0 < chunk ∧
    ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
    let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
    freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
    PacketAt rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w stop.data ∧
    WitnessKept a w stop.data ∧
    (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
    LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
    Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
    RetainedAt σ M m σb tb tlsOff T pool wp sc stop.data ∧
    (∀ q, FixedByte q → stop.data.dmem.get? q = m.dmem.get? q) ∧ StaysAt S σ M tb (buildFreed a m) m σb T pool wp sc stop.data ∧ PoolFrom σ m.dmem σb T pool wp ∧
    Eventually (step1 Host.exe) (fun ret ↦
      ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd, σd.live = freed.foldl List.erase σb.live ∧
        PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w ret.data ∧
        WitnessKept a w ret.data ∧
        (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
        witnessBlocks ret.data.dmem (proveBuildLoc.witness m) = witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
        layoutBlocks a.layout ret.data.dmem (frameAt m 1896) = layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
        gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem ∧
        WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) ret.data.dmem = WarmMem σb T pool wp sc (tb + addrOf workerIdDtpoffLabel) stop.data.dmem ∧
        RetainedAt σ M m σd tb tlsOff T pool wp sc ret.data ∧
        (∀ q, FixedByte q → ret.data.dmem.get? q = m.dmem.get? q) ∧ StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc ret.data) stop

/-- **`PacketCuts` with the memory that the process keeps** at the build's end and after the drop (`RetainedCut`). -/
def RetainedCutsOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStopOf Ep rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data) (keccakInputsOf a.blocks (shape a).n).toList ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStopOf Ep rt k tb tlsOff m stop ∨
        (stop.pc = Host.addrOf (k + 2656) ∧ RetainedCut rt S k σ M tb tlsOff x pi hold a m cut.data stop)) joined)) cut)

/-- **`RetainedCutsOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev RetainedCuts [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  RetainedCutsOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ M tb tlsOff x pi hold a m cut

end

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop}

/-- The end's cut without the clauses on the memory that is kept. -/
theorem RetainedCut.endCut {cut : MachineData} {stop : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop) :
    EndCut rt S k tb tlsOff x pi hold a m cut stop := by
  obtain ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, h3, h4, h5, -, h6, h7, h8, -, -, -, -, h9⟩ := h
  exact ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, h3, h4, h5, h6, h7, h8, h9.mono
    fun _ ⟨p, σd, q1, q2, _, q3, q4, q5, q6, _⟩ ↦ .inr ⟨p, σd, q1, q2, q3, q4, q5, q6⟩⟩

/-- **The cuts of `packets_run`** are these without the clauses on the memory that is kept. -/
theorem RetainedCutsOf.packets {Ep : MachineState → Prop} {cut : MachineState} (h : RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m cut) : PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m cut :=
  h.imp_right fun ⟨p, σw, hw, hx⟩ ↦ ⟨p, σw, hw, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, hk, hx⟩ ↦ ⟨p, hk, hx.mono fun _ hx ↦
    hx.imp_right fun ⟨p, hx⟩ ↦ ⟨p, hx.endCut⟩⟩⟩

/-- `RetainedCut` from the build's end and the ready state there. -/
theorem retained_of_build {rt₀ : Runtime} {σb : RtState} {cold : Option Nat} {T₀ T : Nat} {pool₀ wp₀ pool wp : BitVec 64}
    {sc₀ sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {cut : MachineData} {stop : MachineState}
    (K : RunCode k) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (hpow : ProgramPowersAt σ m.dmem)
    (W : WarmStartAt cold rt₀ S σ tb tlsOff x.prog img steps a T₀ pool₀ wp₀ sc₀ m) (hpc : stop.pc = Host.addrOf (k + 2656))
    (E : EndAt rt S σ σb T pool wp tb tlsOff sc a w (ProverAsm.Layout.X64.Build.stackQ cut) (fiatShamirIv (bytecodeWords x.prog))
      (publicInputDigest x.input) pi hold (traceBlocks stop.data.dmem (frameAt stop.data 536)) m stop.data)
    (t : TraceEnd S σb T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList (traceBlocks stop.data.dmem (frameAt stop.data 536)) m
      stop.data)
    (R : RetainedAt σ M m σb tb tlsOff T pool wp sc stop.data) (Y : StaysAt S σ M tb (buildFreed a m) m σb T pool wp sc stop.data)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) (hle : 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) (hpf : PoolFrom σ m.dmem σb T pool wp) :
    RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop := by
  obtain ⟨_, hdropc⟩ := K.dropTrace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcb, -⟩ := K.build
  have hL := B.fillL
  have hdrop := ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop (S := Sr + 48) hdropc B.free (Nat.le_refl _)
  obtain ⟨chunk, h0, hbuild⟩ := E.build
  have hfr : ∀ k, frameAt m k = frameAt stop.data k := fun k ↦ by
    unfold frameAt
    rw [E.rsp]
  have e536 : proveBuildLoc.trace m = frameAt stop.data 536 := hfr 536
  have h904 : (ProverAsm.Layout.X64.Build.stackQ cut).1.toNat = frameWord cut 904 := by
    show (BitVec.ofNat 64 (frameWord cut 904)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨P1, P2⟩ := packet_of_end (cut := cut) F hpow E htb hoff hT h904 rfl
  refine ⟨σb, T, pool, wp, sc, chunk, w, h0, hbuild, ?_⟩
  dsimp only
  rw [e536]
  refine ⟨t.at_, t.same.symm, P1, E.witness, P2, t.lend, t.regions, R, E.state.image.same, Y, hpf, ?_⟩
  have hret := E.toReturnReady t W htb R Y hcb.main hdrop (by omega)
  obtain ⟨st, pc⟩ := stop
  obtain rfl : pc = _ := hpc
  refine hret.mono fun ret ⟨hpc, σd, hlv, hE2, b1, b2, b3, r1, r2, r3⟩ ↦ ⟨hpc, σd, hlv, ?_⟩
  obtain ⟨P3, P4⟩ := packet_of_end (cut := cut) F hpow hE2 htb hoff hT h904 rfl
  have e2 : frameAt m 1896 = frameAt ret.data 1896 := by
    unfold frameAt
    rw [hE2.rsp]
  refine ⟨P3, hE2.witness, P4, b1, ?_, b3, r1, r2, hE2.state.image.same, r3⟩
  rw [← e2, ← hfr] at b2
  exact b2

/-- **What the build leaves from a start with a pool**: the window of `WindowAt` at 1856, and at 2656 `RetainedCut`. -/
private theorem warm_ends (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m) (hT : T < 2 ^ 64)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    (∀ {cut : MachineData}, (∃ σw, ProverAsm.Layout.X64.Build.Back.StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut) → (∃ σw, WindowAt rt S σ σw tb tlsOff a m cut) ∧ 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) ∧
    ∀ {cut : MachineData} {stop : MachineState}, 8 * frameWord cut 904 ≤ 2 ^ 63 - 8 → stop.pc = Host.addrOf (k + 2656) →
      BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m stop.data → ProverAsm.Layout.X64.Build.Back.StackAt (ProverAsm.Layout.X64.Build.stackQ cut) stop.data → RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop := by
  have htb := W.tbs
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hseed : SeedIn S σ T pool wp tb sc (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (inRegions_sub hx hsS)
    offPool := fun b hbm ↦ hb b (hsS b hbm) }
  have hkeep : Keeps σ T pool wp sc a hold m := ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff,
    fun q hq hx ↦ hs q hq (inRegions_sub hx hsH), fun b hbm ↦ hb b (hsH b hbm)⟩
  refine ⟨fun ⟨σw, hw⟩ ↦ ⟨⟨σw, window_of_state hw W.buildPre htb W.offEq hT F.rows.agrees.blocksSize⟩, hw.stackLe⟩, fun hle hpc hE hQ ↦ ?_⟩
  obtain ⟨σb, lines, hB⟩ := BuildPostRtTabs.toEnd hE.1
  obtain ⟨w, E, t⟩ := WarmStart.endAt W hB hE.2 hQ hseed (F.rate.1 ▸ F.rate.2) hkeep n6
  have hpl : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem := W.ready
  obtain ⟨_, -, -, -, -, -, hD, -⟩ := id hB
  exact retained_of_build K B F hpow W hpc E t (W.retained hR hS hB hE.2) (W.stays hR hS hB) htb W.offEq hT hle
    ⟨fun _ h ↦ topologyAt_unique hpl.1.1 h, fun _ ↦ ⟨hD.2.2.2.2.2.2.2, .of_ready hpl⟩⟩

/-- The run where a pool is there at 118, or none is needed. -/
private theorem retained_warm {Ep : MachineState → Prop} (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m) (hT : T < 2 ^ 64)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have htb := W.tbs
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  obtain ⟨hwin, hend⟩ := warm_ends K F B hpow W hT hs hb n6 hR hS
  refine (W.build (S2 := S2) (Sm := Sm) F.args.lanesHeld F.spanBound hcb.main hcb.gPowers hcb.padTail hka hcs hcb.run hcb.lanes
    hcb.counters hcb.memory K.fills B.pad B.malloc B.calloc B.realloc B.aligned B.free B.memset B.tls B.plt B.drain B.budget
    B.claim B.copyM B.linear (htb.symm ▸ B.lone) B.memcpy B.memcpyM B.mem B.fillB B.fillS B.fillD B.fillL).mono fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, hw, hx⟩
  · exact .inl (.inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
  obtain ⟨⟨σw, hw⟩, hle⟩ := hwin hw
  refine .inr ⟨hpc, σw, hw, hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ .inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (.inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩))
  exact hx.mono fun stop ⟨hpc, hE, hQ⟩ ↦ .inr ⟨hpc, hend hle hpc hE hQ⟩

/-- **A start that does not set the pool up** has a pool at 118, or one thread: it is a `WarmStart`, and what the build leaves from there is as the next stage wants it. -/
theorem warm_start_ends (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) (hu : ¬ (PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem)) :
    ∃ T pool wp sc, WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m ∧
      (∀ {cut : MachineData}, (∃ σw, ProverAsm.Layout.X64.Build.Back.StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut) → (∃ σw, WindowAt rt S σ σw tb tlsOff a m cut) ∧ 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) ∧
      ∀ {cut : MachineData} {stop : MachineState}, 8 * frameWord cut 904 ≤ 2 ^ 63 - 8 → stop.pc = Host.addrOf (k + 2656) →
        BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m stop.data → ProverAsm.Layout.X64.Build.Back.StackAt (ProverAsm.Layout.X64.Build.stackQ cut) stop.data → RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  have h8 : 8 ≤ S := by have := B.si; omega
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
    obtain rfl : T = 1 := by
      by_contra hne
      exact hu ⟨hc.once, T, by omega, ht⟩
    have W := (F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image).one F.link
    exact ⟨_, _, _, _, W, warm_ends K F B hpow W hT (scratchPre_cold ho) blocksOffPool_one n6 hR hS⟩
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    have W := (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image)
    exact ⟨_, _, _, _, W, warm_ends K F B hpow W hT hs hb n6 hR hS⟩

/-- **The build's run and the trace's drop, with the memory that the process keeps**: `packets_run` for a start that does not set the pool up (`hu`), from the ready state at 118
with the safe memory `M`. At 2656 and at 2658 the ready state holds `WarmMem` of the packet's pool, whose bytes were in `M`, or the runtime's, unmapped or in a live block
at 118. -/
theorem packets_retained {Ep : MachineState → Prop} (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) (hu : ¬ (PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem)) :
    Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  have h8 : 8 ≤ S := by have := B.si; omega
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
    obtain rfl : T = 1 := by
      by_contra hne
      exact hu ⟨hc.once, T, by omega, ht⟩
    have W := (F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image).one F.link
    exact retained_warm K F B hpow W hT (scratchPre_cold ho) blocksOffPool_one n6 hR hS
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact retained_warm K F B hpow (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image) hT hs hb n6 hR hS

end

#guard_axioms RetainedCutsOf.packets
#guard_axioms packets_retained
#guard_axioms warm_start_ends

end ProverAsm.Contract.Prove.Handoff
