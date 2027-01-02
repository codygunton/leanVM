module

public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Contract.Prove.Body
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# What a cut keeps of its call, across a step

`BodyKept` says what a state in the middle of a call still has of the entry: the frame, the registers to restore, the runtime and the pool, the held blocks. Here is how it goes across a step of the body.
`KeptAt f` is `BodyKept` with RSP `f` below the entry's, for a function that pushes the six registers.

- `Home`: the entry. `Mine`: the bytes that the body itself may write.
- `BodyKept.walk`: the body's own writes, RSP going to another depth.
- `BodyKept.rtCall` (`Kit/Step.lean`): a call into the runtime (`RtPostRel`) that takes the blocks `old` and hands out `new`.
- `BodyKept.dispatch`: a call of a function that dispatches (`DispatchRt`).
- `BodyKept.rtPre`, `BodyKept.ready`: what such callees ask of the runtime and the pool.
- `BodyKept.quiet`: bytes that no code of the call writes are the entry's.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.TranscriptTier (LiveSwap)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The size of a body's local area**, which the body makes at a multiple of 64 (`andq $-64, %rsp; subq $bytes, %rsp`). The kit is for any size; a function gives its own as an instance. -/
class LocalArea where
  bytes : Nat
  mult : bytes % 64 = 0

/-- **`BodyKept` with RSP `f` below the entry's**, the six registers pushed below the return address. -/
abbrev KeptAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (f : Nat) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData)
    (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  BodyKept rt S σ T pool wp tb cell sc blocks W (rspOf m0 - BitVec.ofNat 64 f) (rbpSlots m0) m0 σ' lines own m

/-- **What the entry gives**: the runtime and the pool ready; the regions `rw` that the body writes and that are no blocks of the runtime's to take, and the caller's blocks `blocks` in their places; all of
these, the stack, the scratches, the pool's memory and `IN_TASK` apart. `W` has the bytes of `rw` and `blocks`. -/
structure Home [LocalArea] [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (rw W : List (BitVec 64 × Nat)) (m0 : MachineData) :
    Prop where
  rt : RtPre rt S σ m0
  room : LocalArea.bytes + 112 ≤ S
  align : (rspOf m0).toNat % 16 = 8
  ready : PoolReady σ T pool wp cell sc m0.dmem
  live : ∀ b ∈ blocks, b ∈ σ.live
  written : ∀ q, InRegions (rw ++ blocks) q ↔ InRegions W q
  rwMap : ∀ r ∈ rw, Mapped m0.dmem r.1 r.2
  regs : ∀ r ∈ rw ++ blocks, OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2
  apart : ∀ r ∈ rw, ∀ b ∈ blocks, Apart r.1 r.2 b.1 b.2
  scr : RegionsApart (sc.regions T) (rw ++ blocks)
  scrStack : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m0 S q
  shared : ∀ q, DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q → ¬ scratchRet m0 S q ∧ ¬ σ.own q ∧ ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q
  got : ∀ q, DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q → GotApart q 1
  wraps : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes
  threadRo : 2 ≤ T → ∀ q, ThreadRo q → ¬ scratchRet m0 S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q
  start : StartReady σ T sc.tbs m0.dmem
  task0 : WordAt m0.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  taskMap : (m0.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome
  taskOwn : ¬ σ.own (tb + addrOf inTaskDtpoffLabel)
  taskOff : ¬ scratchRet m0 S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ InRegions (sc.regions T ++ (rw ++ blocks)) (tb + addrOf inTaskDtpoffLabel)
  taskPool : ¬ PoolMem pool wp T m0.dmem (tb + addrOf inTaskDtpoffLabel) ∧ (2 ≤ T → ¬ LateMem σ T sc.tbs (tb + addrOf inTaskDtpoffLabel))

/-- **The bytes that the body writes itself**: its frame below the pushed registers, the regions `rw`, the held blocks. -/
def Mine (S : Nat) (rw : List (BitVec 64 × Nat)) (own : List (BitVec 64 × Nat)) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (scratch m0 S q ∧ ¬ InRange (rspOf m0 - 48#64) 48 q) ∨ InRegions rw q ∨ InRegions own q

/-- The bytes that the pool and its threads read or write at the entry. -/
def PoolByte [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData) (q : BitVec 64) : Prop :=
  DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q

end

public section

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {q : BitVec 64}

omit [Kraken.Labels] in
theorem line_region {i : Nat} (hi : i < T) (h : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : InRegions (sc.regions T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

omit [Kraken.Labels] in
theorem cell_region {i : Nat} (hi : i < T) (h : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : InRegions (sc.regions T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩

omit [Kraken.Labels] in
theorem mapped_in {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) : (d.get? q).isSome := by
  have := hm _ h
  rwa [eq_add_off] at this

omit [Kraken.Labels] in
/-- A byte of a live block is data memory and not the runtime's. -/
theorem live_byte {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) : (d.get? q).isSome ∧ ¬ σ.own q := by
  refine ⟨mapped_in (h.2.2 b hb).1 hq, ?_⟩
  have := h.1 b hb _ hq
  rwa [eq_add_off] at this

omit [Kraken.Labels] in
/-- Two live blocks with a common byte are one. -/
theorem live_eq {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hq : InRange b.1 b.2 q) (hq' : InRange b'.1 b'.2 q) : b = b' :=
  Classical.byContradiction fun hne ↦ live_not_both h hb hb' hne hq hq'

omit [Kraken.Labels] in
theorem inl_reg {l l' : List (BitVec 64 × Nat)} (h : InRegions l q) : InRegions (l ++ l') q := let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_left _ hr, hq⟩

omit [Kraken.Labels] in
theorem inr_reg {l l' : List (BitVec 64 × Nat)} (h : InRegions l' q) : InRegions (l ++ l') q := let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_right _ hr, hq⟩

namespace Home

theorem rsp (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.rt.1.1, h.rt.1.2.1⟩

/-- The address `n` below the entry's RSP. -/
theorem sub (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) {n : Nat} (hn : n ≤ S) : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := by
  have := h.rsp
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem stk (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) : scratch m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have h1 := h.rsp
  unfold scratch
  rw [inRange_iff (by rw [h.sub le_rfl]; omega), h.sub le_rfl]
  omega

theorem stkR (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) : scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have h1 := h.rsp
  unfold scratchRet
  rw [inRange_iff (by rw [h.sub le_rfl]; omega), h.sub le_rfl]
  omega

theorem pushes (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hS : 48 ≤ S) : InRange (rspOf m0 - 48#64) 48 q ↔ (rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have h1 := h.rsp
  have h2 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := h.sub hS
  rw [inRange_iff (by rw [h2]; omega), h2]
  omega

/-- **The stack is none of what the runtime may change.** -/
theorem stk_rt (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hq : scratchRet m0 S q) : (m0.dmem.get? q).isSome ∧ ¬ RtMem σ T sc.lines m0.dmem q := by
  have hm := mapped_in h.rt.1.2.2 hq
  refine ⟨hm, ?_⟩
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact h.rt.2.2.2.1 q hq ho
  · exact not_none_of_some hm hu
  · exact h.scrStack q (line_region hi hl) hq

theorem stk_blocks (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hq : scratchRet m0 S q) : ¬ InRegions (rw ++ blocks) q := by
  rintro ⟨r, hr, hin⟩
  have hw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    have := h.rsp
    rw [h.sub le_rfl]
    omega
  exact not_both_of_apart (h.regs r hr).1.2 (h.regs r hr).1.1 hw hin hq

theorem rw_rt (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hq : InRegions rw q) : (m0.dmem.get? q).isSome ∧ ¬ RtMem σ T sc.lines m0.dmem q := by
  obtain ⟨r, hr, hq⟩ := hq
  have hm := mapped_in (h.rwMap r hr) hq
  refine ⟨hm, ?_⟩
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · have := (h.regs _ (List.mem_append_left _ hr)).2.1 _ hq
    rw [off, eq_add_off] at this
    exact this ho
  · exact not_none_of_some hm hu
  · exact h.scr q (line_region hi hl) ⟨r, List.mem_append_left _ hr, hq⟩

theorem rw_blocks (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hq : InRegions rw q) : ¬ InRegions blocks q := by
  rintro ⟨r, hr, hin⟩
  obtain ⟨r', hr', hq⟩ := hq
  exact not_both_of_apart (h.apart r' hr' r hr) (h.regs _ (List.mem_append_left _ hr')).1.1 (h.regs r (List.mem_append_right _ hr)).1.1 hq hin

/-- **A byte of the pool or its threads** is off the stack, the runtime's memory, the `ProverState` and the caller's blocks. -/
theorem poolByte (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hq : PoolByte σ T pool wp cell sc m0 q) :
    ¬ scratchRet m0 S q ∧ ¬ RtMem σ T sc.lines m0.dmem q ∧ ¬ InRegions (rw ++ blocks) q := by
  have hT := h.ready.1.2.2.2.1
  have key : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q → (m0.dmem.get? q).isSome →
      ¬ scratchRet m0 S q ∧ ¬ RtMem σ T sc.lines m0.dmem q ∧ ¬ InRegions (rw ++ blocks) q := fun hq hm ↦ by
    obtain ⟨h1, h2, h3⟩ := h.shared q hq
    refine ⟨h1, ?_, fun ⟨r, hr, hin⟩ ↦ h3 ⟨r, List.mem_append_right _ hr, hin⟩⟩
    rintro (ho | hu | ⟨i, hi, hl⟩)
    · exact h2 ho
    · exact not_none_of_some hm hu
    · obtain ⟨r, hr, hin⟩ := line_region hi hl
      exact h3 ⟨r, List.mem_append_left _ hr, hin⟩
  rcases hq with hq | hq | ⟨i, hi, hq⟩
  · exact key (.inl hq) (PoolReady.reads_mapped h.ready (.inl hq))
  · refine key (.inr hq) ?_
    rcases hq with ⟨i, hi, ⟨h2, -, hw, hq⟩ | hq⟩ | ⟨h2, hq⟩
    · exact (live_byte h.rt.2.2.1 ((h.ready.1.2.2.2.2.2.2.1 h2).2.2.1 i hi hw).1 hq).1
    · exact ((hT i hi).2.2.2.2.2.1 q (.inl hq)).1
    · exact (h.start h2).1 q (.inl hq)
  · have hc := PoolReady.tlsByte h.ready hi (.inl hq)
    refine ⟨h.scrStack q (cell_region hi hq), ?_, h.scr q (cell_region hi hq)⟩
    rintro (ho | hu | ⟨j, hj, hl⟩)
    · exact hc.2 ho
    · exact not_none_of_some hc.1 hu
    · by_cases he : i = j
      · subst he
        exact ((hT i hi).2.2.2.1 q hq).2 hl
      · exact (hT i hi).2.2.1 j hj he q (.inl hq) (.inr hl)

theorem task_rt (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) : ¬ RtMem σ T sc.lines m0.dmem (tb + addrOf inTaskDtpoffLabel) := by
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact h.taskOwn ho
  · exact not_none_of_some h.taskMap hu
  · obtain ⟨r, hr, hin⟩ := line_region hi hl
    exact h.taskOff.2 ⟨r, List.mem_append_left _ hr, hin⟩

theorem task_blocks (h : Home rt S σ T pool wp tb cell sc blocks rw W m0) : ¬ InRegions (rw ++ blocks) (tb + addrOf inTaskDtpoffLabel) :=
  fun ⟨r, hr, hin⟩ ↦ h.taskOff.2 ⟨r, List.mem_append_right _ hr, hin⟩

end Home

end

/-! ## What a cut has of the bytes -/

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m m' : MachineData} {lines' lines'' : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {f f' : Nat} {q : BitVec 64}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc

/-- What the runtime may change now, it could change at the entry, or it is in one of the caller's blocks. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.back (h : Kept' f blocks W m0 σ' lines' own m) (hq : RtMem σ' T lines' m.dmem q) : RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := by
  have hD := h.run
  have hK := h.kept
  exact (rtMem_trans hD hK hq).imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hr, hin⟩

/-- **Where a held block is**: in memory that the runtime could change at the entry, or in one of the caller's blocks. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_src (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q := by
  have hD := h.run
  have hK := h.kept
  by_cases hl : b ∈ σ.live
  · rcases h.old b hb hl with hb' | hb'
    · exact .inr ⟨b, hb', hq⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb'
      exact .inl (.inr (.inr ⟨i, List.mem_range.mp hi, hq⟩))
  · exact (hD.2.2.2.2.2.1 b (h.own.live b hb) hl q hq).imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hr, hin⟩

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.la (h : Kept' f blocks W m0 σ' lines' own m) : LiveApart σ' m.dmem := h.run.1.2.1

/-- **The pool is ready for the next dispatch.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.ready (h : Kept' f blocks W m0 σ' lines' own m) : PoolReady σ' T pool wp cell { sc with lines := lines' } m.dmem := h.run.2.2.1

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.threads (h : Kept' f blocks W m0 σ' lines' own m) : SameThreads σ σ' := h.run.2.2.2.2.2.2.2

/-- **A byte of the pool or its threads now** is one of the entry's. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.pool_back (h : Kept' f blocks W m0 σ' lines' own m)
    (hq : PoolReads pool wp T cell sc.tbs sc.off m.dmem q ∨ IdMem T sc.tbs q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q) : PoolByte σ T pool wp cell sc m0 q := by
  have hD := h.run
  have hK := h.kept
  have id : IdMem T sc.tbs q → PoolByte σ T pool wp cell sc m0 q := fun ⟨i, _, hi, hin⟩ ↦ .inr (.inl (.inl ⟨i, hi, .inr hin⟩))
  rcases hq with (hq | hq) | hq | ⟨h2, hq⟩
  · rcases hq with hq | hq
    · rcases hD.2.2.2.1 q hq with hq | ⟨i, h0, hi, hin⟩
      · exact .inl (.inl hq)
      · exact .inr (.inl (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hin⟩⟩))
    · exact .inl (.inr hq)
  · exact .inr (.inr hq)
  · exact id hq
  · rcases lateMem_threads h.threads hq with hq | hq
    · exact .inr (.inl (.inr ⟨h2, hq⟩))
    · exact id hq

/-- A held block's byte is none of the pool's. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_pool (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) :
    ¬ PoolByte σ T pool wp cell sc m0 q := fun hp ↦ by
  obtain ⟨-, h2, h3⟩ := H.poolByte hp
  exact (h.own_src hb hq).elim h2 fun ⟨r, hr, hin⟩ ↦ h3 ⟨r, List.mem_append_right _ hr, hin⟩

/-- A held block's byte is off the stack. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_stk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) :
    ¬ scratchRet m0 S q := fun hs ↦
  (h.own_src hb hq).elim (H.stk_rt hs).2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hs ⟨r, List.mem_append_right _ hr, hin⟩

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_rw (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) :
    ¬ InRegions rw q := fun hs ↦ (h.own_src hb hq).elim (H.rw_rt hs).2 (H.rw_blocks hs)

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_task (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) :
    ¬ InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel) := fun hq ↦
  (h.own_src hb hq).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_append_right _ hr, hin⟩

/-- A held block's byte is in none of the scratches' lines now. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_line (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) {i : Nat} (hi : i < T) :
    ¬ InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun hl ↦ by
  have hp : 0 < (lines' i).2 := by
    have : 0 < (lineBlock (lines' i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    exact Nat.pos_of_mul_pos_left this
  have he := live_eq h.la (h.own.live b hb) ((h.ready.1.2.2.2.1 i hi).2.1 hp) hq hl
  exact h.offLines b hb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he.symm⟩)

/-- **A held block's byte is none of what the runtime may change now.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.own_rt (h : Kept' f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) (hq : InRange b.1 b.2 q) : ¬ RtMem σ' T lines' m.dmem q := by
  have hm := live_byte h.la (h.own.live b hb) hq
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact hm.2 ho
  · exact not_none_of_some hm.1 hu
  · exact h.own_line hb hq hi hl

/-- The bytes `Mine` are no byte of the pool, none of the runtime's now, data memory now, none of a GOT slot, none of a pushed register, of the return address or of `IN_TASK`. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.mine (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hS : 48 ≤ S) (hq : Mine S rw own m0 q) :
    ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ RtMem σ' T lines' m.dmem q ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ ((rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) ∧ q ≠ tb + addrOf inTaskDtpoffLabel := by
  have out : ¬ scratchRet m0 S q → ¬ ((rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) := fun hn hc ↦ hn (H.stkR.mpr (by omega))
  rcases hq with ⟨hq, hn⟩ | hq | ⟨b, hb, hq⟩
  · have hr : scratchRet m0 S q := H.stkR.mpr (by have := H.stk.mp hq; omega)
    refine ⟨fun hp ↦ (H.poolByte hp).1 hr, fun hx ↦ ?_, fun l hl i hi he ↦ H.rt.2.2.2.2.2 l hl i hi (he ▸ hr), fun hc ↦ ?_, fun he ↦ H.taskOff.1 (he ▸ hr)⟩
    · exact (h.back hx).elim (H.stk_rt hr).2 fun ⟨r, hr', hin⟩ ↦ H.stk_blocks hr ⟨r, List.mem_append_right _ hr', hin⟩
    · have := H.stk.mp hq
      exact hn ((H.pushes hS).mpr (by omega))
  · have hr := fun hs ↦ H.stk_blocks (q := q) hs (inl_reg hq)
    exact ⟨fun hp ↦ (H.poolByte hp).2.2 (inl_reg hq), fun hx ↦ (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq),
      fun l hl i hi he ↦ let ⟨r, hr, hin⟩ := hq; (H.regs r (List.mem_append_left _ hr)).2.2 l hl i hi (he ▸ hin), out hr, fun he ↦ H.task_blocks (he ▸ inl_reg hq)⟩
  · have hD := h.run
    exact ⟨h.own_pool H hb hq, h.own_rt hb hq, fun l hl i hi he ↦ hD.1.2.2.2.1 b (h.own.live b hb) l hl i hi (he ▸ hq), out (h.own_stk H hb hq), fun he ↦ h.own_task H hb (he ▸ hq)⟩

/-- **A callee's precondition on the runtime**, entered `f` below the entry's RSP with `Sr` bytes of stack. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.rtPre (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) : RtPre rt Sr σ' m := by
  have hD := h.run
  have hK := h.kept
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [h.rsp, H.sub (by omega)]
  have hsub : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - f - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  have hin : ∀ q, scratchRet m Sr q → scratchRet m0 S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
    exact H.stkR.mpr (by omega)
  have hn : ∀ q, scratchRet m0 S q → ¬ (RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q) := fun q hq hx ↦
    hx.elim (H.stk_rt hq).2 fun ⟨r, hr, hi⟩ ↦ H.stk_blocks hq ⟨r, List.mem_append_right _ hr, hi⟩
  refine ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hD.1.1, hD.1.2.1, fun q hq ho ↦ ?_, hD.1.2.2, fun l hl i hi hq ↦ H.rt.2.2.2.2.2 l hl i hi (hin _ hq)⟩
  · have hq := hin _ (show scratchRet m Sr (rspOf m - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) from NativeRustcX64.Sym.Cfg.inRange_base_add hi)
    exact hK _ (hn _ hq) (H.stk_rt hq).1
  · exact (h.back (.inl ho)).elim (H.stk_rt (hin q hq)).2 fun ⟨r, hr, hi⟩ ↦ H.stk_blocks (hin q hq) ⟨r, List.mem_append_right _ hr, hi⟩

/-- **The calling rule** at a call from the body, whose RSP is a multiple of 16. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.rule (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hf : f % 16 = 0) (hS : f ≤ S) : CallRule m := by
  refine ⟨?_, h.df⟩
  have := H.align
  have := H.rsp
  rw [h.rsp, H.sub hS]
  omega

omit [Kraken.Labels] in
/-- A word that keeps its bytes. -/
theorem word_keep {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hs : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v := h.of_agree hs

/-- The pushed registers and the return address keep their values where their bytes stay. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.kept_words (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hS : 48 ≤ S)
    (hs : ∀ q, (rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 → m'.dmem.get? q = m.dmem.get? q) :
    Saved (rbpSlots m0) m0 m'.dmem ∧ retOf {m' with regs := m0.regs} = retOf m0 := by
  have h1 := H.rsp
  refine ⟨fun r hr ↦ (h.saved r hr).of_agree fun i hi ↦ hs _ ?_, ?_⟩
  · have key : ∀ n : Nat, 8 ≤ n → n ≤ 48 → r.2 = rspOf m0 - BitVec.ofNat 64 n → (rspOf m0).toNat - 48 ≤ (r.2 + BitVec.ofNat 64 i).toNat ∧ (r.2 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8 :=
      fun n h8 hn he ↦ by
      have h2 := H.sub (n := n) (by omega)
      rw [he, toNat_add_ofNat _ _ (by omega), h2]
      omega
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key 48 (by omega) (by omega) rfl
    · exact key 40 (by omega) (by omega) rfl
    · exact key 32 (by omega) (by omega) rfl
    · exact key 24 (by omega) (by omega) rfl
    · exact key 16 (by omega) (by omega) rfl
    · exact key 8 (by omega) (by omega) rfl
  · rw [← h.ret]
    unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m'.dmem (rspOf m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ hs _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)]

/-- What the runtime could change at the entry is among what a dispatch may write. -/
theorem rtMem_disp (hq : RtMem σ T sc.lines m0.dmem q) : DispatchMem S σ pool wp T sc m0 q := by
  rcases hq with hq | hq | ⟨i, hi, hq⟩
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hq⟩))))

/-- **Held blocks are in their places**: from the runtime's state, for a list of live blocks each once, each with its source. -/
theorem ownOk_of (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hla : LiveApart σ' m.dmem) (hl : ∀ b ∈ own, b ∈ σ'.live) (hn : own.Nodup)
    (hs : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m0.dmem q ∨ InRegions blocks q) : OwnOk S m0 σ' own where
  live := hl
  apart := by
    refine List.Pairwise.imp_of_mem (fun {b b'} hb hb' hne ↦ ?_) hn
    exact pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 (hl b hb) (hl b' hb') hne
  stack b hb := by
    have hb' := hla.2.2 b (hl b hb)
    refine ⟨hb'.2.1, ?_⟩
    have h1 := H.rsp
    refine Fragment.apart_of_disjoint hb'.2.2.2.2.1 (by omega) hb'.2.1 (by unfold NoWrap; rw [H.sub le_rfl]; omega) fun q hq hs' ↦ ?_
    exact (hs b hb q hq).elim (H.stk_rt hs').2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hs' ⟨r, List.mem_append_right _ hr, hin⟩

/-- The bytes that the body writes are data memory. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.mine_map (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hq : Mine S rw own m0 q) :
    (m.dmem.get? q).isSome := by
  rcases hq with ⟨hq, -⟩ | hq | ⟨b, hb, hq⟩
  · have hs : scratchRet m0 S q := H.stkR.mpr (by have := H.stk.mp hq; omega)
    exact h.kept q (fun hx ↦ hx.elim (H.stk_rt hs).2 fun hx ↦ H.stk_blocks hs (inr_reg hx)) (H.stk_rt hs).1
  · exact h.kept q (fun hx ↦ hx.elim (H.rw_rt hq).2 (H.rw_blocks hq)) (H.rw_rt hq).1
  · exact (live_byte h.la (h.own.live b hb) hq).1

/-- **The body's own writes**, RSP then `f'` below the entry's. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hS : 48 ≤ S) (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f')
    (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem X) (hW : ∀ q, X q → Mine S rw own m0 q) :
    Kept' f' blocks W m0 σ' lines' own m' := by
  have hD := h.run
  have hK := h.kept
  have hM := fun q hq ↦ h.mine H hS (hW q hq)
  obtain ⟨hsv, hrt⟩ := h.kept_words H hS (m' := m') fun q hq ↦ hs q fun hw ↦ (hM q hw).2.2.2.1 hq
  refine ⟨hsp, hdf.trans h.df, hsv, hrt, ?_, h.inTask.of_agree fun i hi ↦ hs _ fun hw ↦ (hM _ hw).2.2.2.2 ?_, (fun q hq hn ↦ HoleKept.of_sameOutside hs (fun q hq ↦ h.mine_map H (hW q hq)) q hq (h.hole q hq hn)),
    ?_, fun q hq hm ↦ hk q (hK q hq hm), h.old, h.offLines, h.own⟩
  · exact hD.keep hk hs (fun q hw ↦ ⟨fun ho ↦ (hM q hw).2.1 (.inl ho), fun hp ↦ (hM q hw).1 (h.pool_back (.inl hp))⟩) (fun l hl i hi hw ↦ (hM _ hw).2.2.1 l hl i hi rfl)
      fun q hq hw ↦ (hM q hw).1 (h.pool_back (.inr (.inl hq)))
  · obtain rfl : i = 0 := by omega
    exact BitVec.add_zero _
  · refine fun q hq ↦ (hs q fun hw ↦ hq ?_).trans (h.mem q hq)
    rcases hW q hw with ⟨hw, -⟩ | hw | ⟨b, hb, hw⟩
    · exact .inl (.inl hw)
    · exact .inr (.inr ((H.written q).mp (inl_reg hw)))
    · exact (h.own_src hb hw).elim (fun hw ↦ .inl (rtMem_disp hw)) fun hw ↦ .inr (.inr ((H.written q).mp (inr_reg hw)))

end

end

end ProverAsm.Bus.X64.BodyKit

