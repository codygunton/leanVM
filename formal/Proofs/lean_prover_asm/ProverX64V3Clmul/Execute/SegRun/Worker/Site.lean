module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.Mono
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# The segment worker's call sites: the stack and allocation conditions (x86-64)

NOT A CLOSED WORKER LINK. Nothing calls these producers yet (the Launch→Ran part and the segment job's
`JobSpec` are not built), and the pool entry's `liveOff` is an explicit local hypothesis `hsl`:
no current assumption derives it (a state satisfying `JobPre` can have a live block on the trampoline's
stack). **`hsl` has no producer at the trampoline's contract** (`JobSpecIn`): that contract quantifies an
arbitrary runtime state `σ` satisfying `JobPre`, and `DrainSpecRaceFree` consumes the job's proof for every
such `σ`, so an invariant `drain`'s caller holds about the actual `σ` (`Runtime.PoolSiteStacks`) cannot
flow into it. `hsl` is a tracked auxiliary hypothesis, not a requirement added to a trusted statement;
closing it needs the trampoline's contract to state it (owner: Agent B / the reviewer, the pool contract).

The worker (`ExecuteRunClosure0`, `WorkerPre`) is entered from two places of the pinned assembly:

* **inline**, `segments::run` with fewer than two threads (`callq` at directive `.Ltmp7450`, after
  `.LBB485_277`'s `cmpq $2`): RSP at the call is `R = rspOf m0 - 2440` (`Ctx.R`), so the worker's RSP at its
  entry is `rspOf m0 - 2448`, `2448 = 2440 + 8` (the return address). The call has `c.S + segRunFrame`
  bytes below `rspOf m0`, `segRunFrame = 2448 + walkFrame` (`WalkMem.walkFrame = 2688`);
* **through the pool**, `drain`'s `call_once` of the job's vtable slot `24`, the shim `ExecuteRunShim`
  (`pushq %rax; movq (%rdi),%rax; movq %rax,(%rsp); movq %rsp,%rdi; callq closure; popq %rax; retq`):
  RSP at the worker's entry is `16` below the trampoline's (the pushed word and the return address).

`StackPre rt S σ m` is the part of `WorkerPre` that no later cut can supply: its runtime precondition
`RtPre rt (S + workerFrame)`, the direction flag, RSP `8` modulo `16`, and no live block on the stack
(`liveOff`). Both entries produce it:

* `StackPre.inline`: from `Top.Sofar` (the runtime's precondition at `c.S + segRunFrame`, kept; the
  stack off the live blocks, `Sofar.stackLive`). The stack budget is `S + workerFrame + 2448 ≤ c.S +
  segRunFrame`, that is `S + workerFrame ≤ c.S + walkFrame` (`inline_budget_iff`).
* `StackPre.shim`: from the trampoline's entry (`JobPre`: `ClaimPre`'s stack, `RtAt`, `OffRt` on the stack)
  with budget `S + workerFrame + 16 ≤ S_job`. **`JobPre` does not give `liveOff`**: a live block is not tied
  to a thread's stack by `RtAt`, `HeapPre` (only the job's own heap `H`) or `OffRt` (`¬ σ.own`, GOT). The
  shim entry takes it as `hsl`, `StackOffLive σ (rspOf mj - S_job) (S_job + 8)`; the pool's contract has
  to state it (see `JobSpec`).

The other stack facts of `WorkerPre` (`Hints.ConstArea`, `TableOffStack`, `TableBlocksOffStack`,
`VtableOffStack`, ...) are statements about a region apart from `rspOf m - S .. rspOf m + 8`: `apart_entry`
moves each from the caller's stack budget to the worker's.

The allocation conditions the worker's callees ask (`Worker.Callees`'s `malloc`, `calloc`, `free`,
`memcpy`; `SegWalkCallees`'s `u32Reserve`, `lanesGrowOne`) come from the runtime's `Contracts rt S0 ..`
at any budget `S ≥ S0` (`MallocSpec.up`, ...): `alloc_fields`, `u32Reserve_of_contracts`,
`lanesGrowOne_of_contracts`, `eventGrowOne_of_contracts`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker.Site

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_callee_stack)
open ProverX64V3Clmul.Execute.SegRun.Top (Ctx Sofar)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints

public section

/-! ## From the caller's stack to the worker's -/

section Entry

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {m0 m : MachineData}

/-- **The runtime's precondition at the worker's entry**, `j` bytes below the caller's RSP (its pushes and the
return address), the memory changed only in those `j` bytes. -/
theorem rtPre_entry {S Sw j : Nat} (h : RtPre rt S σ m0) (hS : Sw + j ≤ S)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hk : Kept m0.dmem m.dmem)
    (hw : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j)) : RtPre rt Sw σ m :=
  ProverX64V3Clmul.Runtime.RtPre.of_push (RtPre.down hS h) hrsp hk hw

/-- RSP at the worker's entry is `8` modulo `16` when the caller's is and `j` is a multiple of `16`. -/
theorem align_entry {S j : Nat} (h : RtPre rt S σ m0) (hj : j ≤ S) (h16 : j % 16 = 0)
    (halign : (rspOf m0).toNat % 16 = 8) (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) :
    (rspOf m).toNat % 16 = 8 := by
  have h1 : S ≤ (rspOf m0).toNat := h.1.1
  rw [hrsp, rsp_sub (by omega)]
  omega

/-- The worker's stack and return address are inside the caller's. -/
theorem scratchRet_entry {S Sw j : Nat} (h : RtPre rt S σ m0) (hS : Sw + j ≤ S)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) {p : BitVec 64} (hp : scratchRet m Sw p) :
    scratchRet m0 S p :=
  (rtPre_callee_stack h hS hrsp hp).1

/-- **A region apart from the caller's stack is apart from the worker's.** -/
theorem apart_entry {S Sw j : Nat} {a : BitVec 64} {n : Nat} (h : RtPre rt S σ m0) (hS : Sw + j ≤ S)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hap : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 Sw) (Sw + 8) := by
  have h1 : S ≤ (rspOf m0).toNat := h.1.1
  have e1 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub h1
  have e2 : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hrsp]; exact rsp_sub (by omega)
  have e3 : (rspOf m - BitVec.ofNat 64 Sw).toNat = (rspOf m).toNat - Sw := rsp_sub (by omega)
  unfold Apart at hap ⊢
  rw [e1] at hap
  rw [e3, e2]
  omega

theorem constArea_entry {S Sw j : Nat} {a : BitVec 64} {n : Nat} (h : RtPre rt S σ m0)
    (hS : Sw + j ≤ S) (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hc : ConstArea σ m0 S a n) : ConstArea σ m Sw a n :=
  ⟨hc.1, apart_entry h hS hrsp hc.2.1, hc.2.2⟩

theorem tableOffStack_entry {S Sw j : Nat} (h : RtPre rt S σ m0) (hS : Sw + j ≤ S)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (ht : TableOffStack m0 S) :
    TableOffStack m Sw :=
  apart_entry h hS hrsp ht

theorem tableBlocksOffStack_entry {S Sw j : Nat} {tb : Option GPowHdr} (h : RtPre rt S σ m0)
    (hS : Sw + j ≤ S) (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (ht : TableBlocksOffStack tb m0 S) : TableBlocksOffStack tb m Sw :=
  fun hb e b hbm ↦ apart_entry h hS hrsp (ht hb e b hbm)

theorem vtableOffStack_entry {S Sw j : Nat} (h : RtPre rt S σ m0) (hS : Sw + j ≤ S)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hv : VtableOffStack σ m0 S) :
    VtableOffStack σ m Sw :=
  constArea_entry h hS hrsp hv

end Entry

/-! ## No live block on the stack -/

/-- **A stack off the live blocks has no live byte**: `StackOffLive` says each live block is apart from the
`S` bytes below RSP and the return address. -/
theorem liveOff_of_stackOffLive [Kraken.Labels] {σ : RtState} {S : Nat} {m : MachineData}
    (hs : StackOk m S) (hla : LiveApart σ m.dmem)
    (hsl : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)) :
    ∀ b ∈ σ.live, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) := by
  intro b hb i hi hsc
  have hnw : NoWrap b.1 b.2 := (hla.2.2 b hb).2.1
  have h1 : S ≤ (rspOf m).toNat := hs.1
  have h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hs.2.1
  have ha : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := rsp_sub h1
  unfold NoWrap at hnw
  have hp : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  unfold scratchRet at hsc
  rw [inRange_iff (by rw [ha]; omega), ha, hp] at hsc
  have hap := hsl b hb
  unfold Apart at hap
  rw [ha] at hap
  omega

/-! ## `StackPre` -/

/-- **The stack and allocation facts of `WorkerPre` at an entry**, for `S` bytes below the worker's frame: the
runtime's precondition for the frame and the callees' stack, the direction flag clear, RSP `8` modulo `16`,
and no live block on the stack. -/
structure StackPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  rt : RtPre rt (S + workerFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  liveOff : ∀ b ∈ σ.live, ∀ i < b.2, ¬ scratchRet m (S + workerFrame) (b.1 + BitVec.ofNat 64 i)

/-- **`StackPre` at an entry `j` bytes below a caller** whose stack has `S0` bytes below its RSP: the caller's
runtime precondition, RSP `8` modulo `16`, its stack off every live block; the worker's budget
`S + workerFrame + j ≤ S0`; the memory changed only in the `j` bytes. -/
theorem StackPre.of_entry [Kraken.Labels] {rt : Runtime} {S0 S j : Nat} {σ : RtState} {m0 m : MachineData}
    (h : RtPre rt S0 σ m0) (hS : S + workerFrame + j ≤ S0) (h16 : j % 16 = 0)
    (halign : (rspOf m0).toNat % 16 = 8)
    (hsl : StackOffLive σ (rspOf m0 - BitVec.ofNat 64 S0) (S0 + 8))
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hk : Kept m0.dmem m.dmem)
    (hw : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j))
    (hdf : m.df = false) : StackPre rt S σ m where
  rt := rtPre_entry h hS hrsp hk hw
  df := hdf
  align := align_entry h (by omega) h16 halign hrsp
  liveOff := fun b hb i hi hsc ↦
    liveOff_of_stackOffLive h.1 h.2.2.1 hsl b hb i hi (scratchRet_entry h hS hrsp hsc)

/-! ## The inline call in `segments::run` -/

/-- **The inline call's stack budget**: the worker's `S + workerFrame` bytes below its entry's RSP
(`rspOf m0 - 2448`) fit in the call's `c.S + segRunFrame` iff `S + workerFrame ≤ c.S + walkFrame` (`2688`). -/
theorem inline_budget_iff [Kraken.Labels] {c : Ctx} {S : Nat} :
    S + workerFrame + 2448 ≤ c.S + segRunFrame ↔
      S + workerFrame ≤ c.S + ProverX64V3Clmul.Execute.WalkMem.walkFrame := by
  unfold segRunFrame
  omega

/-- **`StackPre` at the inline call** of the worker from `segments::run`, from `Sofar` (the runtime's
precondition and the stack off the live blocks, kept along the run), the call's RSP `R` (`Ctx.R`) and
alignment at the entry, and the 8 bytes of the return address as the call's only write. -/
theorem StackPre.inline [Kraken.Labels] {c : Ctx} {σ : RtState} {lv : List (BitVec 64 × Nat)} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {S : Nat} (hS : S + workerFrame + 2448 ≤ c.S + segRunFrame)
    (halign : (rspOf c.m0).toNat % 16 = 8) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    (hk : Kept d m.dmem) (hw : SameOutside d m.dmem (InRange (c.R - 8#64) 8)) (hdf : m.df = false) :
    StackPre c.rt S σ m := by
  have hv : rspOf (c.virt d) = rspOf c.m0 := rfl
  have e : c.R - 8#64 = rspOf (c.virt d) - BitVec.ofNat 64 2448 := by
    rw [hv]
    unfold Ctx.R
    rw [BitVec.sub_sub]
    rfl
  have hw' : SameOutside (c.virt d).dmem m.dmem
      (InRange (rspOf (c.virt d) - BitVec.ofNat 64 2448) 2448) := by
    intro p hp
    refine hw p fun hin ↦ hp ?_
    rw [← e]
    unfold InRange at hin ⊢
    omega
  exact StackPre.of_entry (m0 := c.virt d) h.rtPre hS (by decide) halign h.stackLive (hrsp.trans e) hk hw'
    hdf

/-! ## The pool's call through the shim `ExecuteRunShim` -/

/-- **The runtime's precondition at the trampoline's entry**, from `JobPre`'s facts: the stack (`ClaimPre`'s
`StackOk`), the runtime's state in memory (`RtAt`) and the stack off the runtime's state (`OffRt`: not
the runtime's, no GOT slot). -/
theorem rtPre_of_jobPre [Kraken.Labels] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} (hs : StackOk m S)
    (hrt : RtAt rt σ m.dmem) (hoff : ∀ p, scratchRet m S p → OffRt σ T tbs off lines p) :
    RtPre rt S σ m :=
  ⟨hs, hrt.1, hrt.2.1, fun p hp ↦ (hoff p hp).1, hrt.2.2,
    fun l hl i hi h ↦ (hoff _ h).2.1 l hl i hi (by unfold InRange; simp)⟩

/-- **`StackPre` at the shim's call of the worker**, `16` bytes below the trampoline's entry `mj` (the shim's
pushed word and the return address), from `JobPre`'s facts, the budget `S + workerFrame + 16 ≤ S_job`, and the
trampoline's stack off every live block (`hsl`), which `JobPre` does not state. `hsl` is a LOCAL AUXILIARY
HYPOTHESIS with no producer at the trampoline's contract: `JobSpecIn` quantifies every `σ` meeting `JobPre`,
so `Runtime.hsl_of_offLiveOn`, which needs an invariant about the actual `σ`, does not apply there; this is
not a closed worker link. -/
theorem StackPre.shim [Kraken.Labels] {rt : Runtime} {Sj S T off : Nat} {tbs : Nat → BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {mj m : MachineData} (hs : StackOk mj Sj)
    (hrt : RtAt rt σ mj.dmem) (hoff : ∀ p, scratchRet mj Sj p → OffRt σ T tbs off lines p)
    (hS : S + workerFrame + 16 ≤ Sj) (halign : (rspOf mj).toNat % 16 = 8)
    (hsl : StackOffLive σ (rspOf mj - BitVec.ofNat 64 Sj) (Sj + 8))
    (hrsp : rspOf m = rspOf mj - BitVec.ofNat 64 16) (hk : Kept mj.dmem m.dmem)
    (hw : SameOutside mj.dmem m.dmem (InRange (rspOf mj - BitVec.ofNat 64 16) 16))
    (hdf : m.df = false) : StackPre rt S σ m :=
  StackPre.of_entry (rtPre_of_jobPre hs hrt hoff) hS (by decide) halign hsl hrsp hk hw hdf

/-! ## The allocator's contracts at the worker's budget -/

section Alloc

variable [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`Worker.Callees`' allocator fields** (`malloc`, `calloc`, `free`, `memcpy`) at the worker's budget, from
the runtime's contracts at `S0 ≤ S` (the contracts only grow with the budget). -/
theorem alloc_fields (hc : Contracts rt S0 tb cell off) (hS : S0 ≤ S) :
    MallocSpec rt S ∧ CallocSpec rt S ∧ FreeSpec rt S ∧ MemcpySpec S := by
  obtain ⟨hcpy, -, -, -, hmal, hcal, -, -, hfree, -⟩ := hc
  exact ⟨hmal.up hS, hcal.up hS, hfree.up hS, hcpy.up hS⟩

/-- **`SegWalkCallees.u32Reserve`** (`Vec<u32>`'s `do_reserve_and_handle`, the links' and the counts') from
the allocator's `malloc` and `realloc` at `S0`, `S0 + 128 ≤ S`. -/
theorem u32Reserve_of_contracts {k kf : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hc : Contracts rt S0 tb cell off)
    (hS : S0 + 128 ≤ S) :
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 4 4 true rt S := by
  obtain ⟨-, -, -, -, hmal, -, hre, -⟩ := hc
  exact ProverAsm.Runtime.X64.Reserve.reserve_core_spec hp hpf hmal hre hS (by decide) (by decide)
    (by decide)

/-- **`SegWalkCallees.lanesGrowOne`** (`RawVec<[u64; 25]>::grow_one`, the KECCAK handler's lanes) from the
allocator's `malloc` and `realloc` at `S0`: `finish_grow` takes `80` bytes more, `grow_one` `48`. -/
theorem lanesGrowOne_of_contracts {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hc : Contracts rt S0 tb cell off)
    (hS : S0 + 80 + 48 ≤ S) :
    ProverAsm.Statement.RawVec.GrowOneSpecFor ProverX64V3Clmul.Execute.SegWalk.lanesGrowOneSym 200 8 rt S := by
  obtain ⟨-, -, -, -, hmal, -, hre, -⟩ := hc
  exact ProverAsm.Runtime.X64.GrowOneCopies.lanes_spec hp
    (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) hS

/-- **`SegWalkCallees.event`** (`RawVec<Event>::grow_one`) from the allocator's `malloc` and `realloc` at
`S0`. -/
theorem eventGrowOne_of_contracts {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hc : Contracts rt S0 tb cell off)
    (hS : S0 + 80 + 48 ≤ S) :
    ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 rt S := by
  obtain ⟨-, -, -, -, hmal, -, hre, -⟩ := hc
  exact ProverAsm.Runtime.X64.GrowOneCopies.event_spec hp
    (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) hS

end Alloc

end

end ProverX64V3Clmul.Execute.SegRun.Worker.Site
