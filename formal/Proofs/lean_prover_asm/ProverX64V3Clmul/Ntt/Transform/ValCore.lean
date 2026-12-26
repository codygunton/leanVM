module

public import ProverAsm.Contract.Commit.TransformAt
public import ProverX64V3Clmul.Ntt.Transform.Facts
public import ProverX64V3Clmul.Ntt.Transform.ValPlan
public import ProverX64V3Clmul.Ntt.Transform.LateMem
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Contract.Commit.BlockLog

/-!
# `transform`'s phase memory: what the dispatches so far did

Every cut of `transform` from `c66` on states memory against the entry's (`Call.Done`): the runtime and the pool
after the dispatches so far (`DispatchRt`, no block freed), the sink called on the blocks `bs` (memory their
effects up to the sink's `Same`, as `TransformPostAt` states it), but for what code that dispatches may write and
`transform`'s own writes (`Call.Wr`: the result, the window's words, the source), and the job's heap in place
(`JobHeap`).

`DoneAt.keep`, `DoneAt.heap_keep`: the facts and the job's heap (`HeapAt`) survive `transform`'s own writes, to
its stack and to `Wr`. `Pre.done_start`, `Pre.heap_start`: they hold at the entry, with no block handed over.
`DoneAt.post`: at the return, with the sink called on the plan's blocks, the
window holding the codeword (or, deferred, its state before the deep layers, `Call.final`) and the result's words
written (`Call.ResWords`), they are `TransformPostAt`.

`TransformPre`'s `transformWrites` clauses carry them: the written regions off the sink's bytes `J`, the job's heap
reading none of them (`HeapIgnores`), and the stack off every live block (`StackOffLive`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## Memories mixed -/

open Classical in
/-- **A memory with `d`'s bytes in `R` and `d'`'s elsewhere**, for `d'` keeping `d`'s mapped bytes. -/
theorem exists_mix {d d' : DataMem} (R : BitVec 64 → Prop)
    (hk : ∀ q, R q → (d.get? q).isSome → (d'.get? q).isSome) :
    ∃ dm : DataMem, ∀ q, dm.get? q = if R q then d.get? q else d'.get? q := by
  classical
  refine ⟨d'.filterMap fun k v ↦ if R k then d.get? k else some v, fun q ↦ ?_⟩
  show (d'.filterMap _)[q]? = _
  rw [Std.ExtHashMap.getElem?_filterMap', show d'.get? q = d'[q]? from rfl]
  by_cases hr : R q
  · simp only [hr, ↓reduceIte]
    cases h' : d'[q]? with
    | none =>
      cases h : d.get? q with
      | none => rfl
      | some v =>
        have := hk q hr (by rw [h]; rfl)
        rw [show d'.get? q = d'[q]? from rfl, h'] at this
        cases this
    | some v => simp
  · simp only [hr, ↓reduceIte]
    cases d'[q]? <;> simp

namespace Call

variable [Kraken.Labels] (c : Call)

/-- A byte `transform` itself writes (`TransformPostAt`'s `W`). -/
def Wr (p : BitVec 64) : Prop :=
  InRange (reg c.m0 .rdi) 48 p ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p ∨ InRange c.a.src 32 p

/-- The block size the plan hands the sink. -/
abbrev kL : Nat := c.a.blockLog c.T

/-- **What the dispatches so far did**, at `d`: the runtime at `σ'` with the scratches at `lines'` after code that
dispatches from the entry (no block freed), memory the sink's calls on the blocks `bs` up to its `Same`, but for
what code that dispatches may write (outside the blocks handed out and kept in the job's heap) and `transform`'s
writes `Wr`; a block handed out and kept outside the heap has no stated contents; the
entry's mapped memory kept. With no block handed out, `e` is the entry's memory itself: before the sink's first
call no `Same` renames it. -/
def DoneAt (bs : List Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  ∃ e, DispatchRt c.rt c.σ σ' c.pool c.wp c.cell c.T c.sc [] lines' c.m0 d ∧
    (c.j.Same e (sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane bs c.m0.dmem) ∧
      (bs = [] → e = c.m0.dmem)) ∧
    SameOutside e d.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ (NewLive c.σ σ' c.T c.sc.lines lines' p ∧ ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem p)) ∨ c.Wr p ∨ p = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
    KeptOff (RtMem c.σ c.T c.sc.lines c.m0.dmem) c.m0.dmem d.dmem

/-- `DoneAt` for some runtime and lines. -/
def Done (bs : List Nat) (d : MachineData) : Prop := ∃ σ' lines', c.DoneAt bs σ' lines' d

/-- The job's heap in place, the runtime at `σ'` and the scratches at `lines'`, its blocks holding no byte of the
pool's or the threads' memory (which the dispatches write). -/
def HeapAt (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  JobHeap σ' c.T c.sc.tbs c.sc.off lines' c.H d.dmem ∧
    ∀ b ∈ c.H d.dmem, ∀ q, InRange b.1 b.2 q → ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs d.dmem q

/-- The plan `transform` computes. -/
abbrev plan : ProverAsm.Model.Ntt.Plan := ProverAsm.Model.Ntt.Plan.new c.T c.a.N c.a.numNtts c.a.start

/-- **The window's rows at the return**: the layers before `deep_start` if the plan fuses rows (the deep pass
deferred), else the codeword. -/
def final (r l : Nat) : K :=
  if c.plan.fusesRows then beforeDeepAt c.a.N c.a.start c.plan.deepStart c.a.lane r l
  else codewordAt c.a.N c.a.start c.a.lane r l

/-- **The window holds the rows `f`**: word `l` of its row `r` is `f (firstRow + r) l`. -/
def WinAt (f : Nat → Nat → K) (d : DataMem) : Prop :=
  ∀ r < c.a.windowRows, ∀ l < c.a.numNtts,
    BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l))) (f (c.a.firstRow + r) l).toBytes

/-- **The result's words**: the plan's `log_d`, `num_ntts`, `start`, `deep_start`, some `max_g`, the defer flag. -/
def ResWords (d : DataMem) : Prop :=
  UsizeAt d (reg c.m0 .rdi) c.a.N ∧ UsizeAt d (off (reg c.m0 .rdi) 8) c.a.numNtts ∧
    UsizeAt d (off (reg c.m0 .rdi) 16) c.a.start ∧ UsizeAt d (off (reg c.m0 .rdi) 24) c.plan.deepStart ∧
    (∃ maxG, UsizeAt d (off (reg c.m0 .rdi) 32) maxG) ∧
    BytesAt d (off (reg c.m0 .rdi) 40) [if c.plan.fusesRows then 1 else 0]

/-- **A byte safe from the dispatches**: none of the runtime's at the entry, data memory then, in no worker's
scratch, none a dispatch reads, none of the threads' memory, no byte of a GOT slot, none of the sink's bytes. -/
structure Safe (q : BitVec 64) : Prop where
  own : ¬ c.σ.own q
  mapped : (c.m0.dmem.get? q).isSome
  scr : ¬ InRegions (c.sc.regions c.T) q
  reads : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q
  work : ¬ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i
  j : ¬ c.J q

end Call

/-- **A byte safe from the dispatches is none the runtime could change.** -/
theorem Call.Safe.not_rtMem [Kraken.Labels] {c : Call} {q : BitVec 64} (hq : c.Safe q) :
    ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact hq.own h1
  · exact absurd hq.mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
  · exact hq.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **A byte safe from the dispatches is none they write for the pool.** -/
theorem Call.Safe.pl [Kraken.Labels] {c : Call} {q : BitVec 64} (hq : c.Safe q) :
    ¬ PoolOrLate c.σ c.pool c.wp c.T c.sc.tbs c.m0.dmem q := fun h ↦ h.work.elim hq.reads hq.work

/-- **The memory of the pool and of its threads at the entry**: what a dispatch reads, and the threads' memory. -/
abbrev Call.Rd0 [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q

/-! ## The bytes `transform` writes are safe -/

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem inRange_off {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = off a i :=
  ⟨(q - a).toNat, h, (ProverAsm.Runtime.eq_add_off).symm⟩

/-- A byte of the stack at the entry is safe. -/
theorem Pre.safe_stack (h : Pre c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) : c.Safe q := by
  obtain ⟨-, -, hRt, -, -, hsJ, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hIn, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  refine ⟨hRt.2.2.2.1 _ hq, hRt.1.2.2 i hi, fun hr ↦ hIn.2.1 _ hr hq, fun hr ↦ (hSA.2.2.2.1 _ (.inl hr)).1 hq,
    fun hr ↦ (hSA.2.2.2.1 _ (.inr hr)).1 hq,
    fun l hl j hj he ↦ hRt.2.2.2.2.2 l hl j hj (he ▸ hq), hsJ _ hq⟩

/-- A byte `transform` writes is one of `transformWrites`. -/
theorem wr_tw {q : BitVec 64} (hq : c.Wr q) : InRegions (transformWrites c.m0 c.a c.sc) q := by
  rcases hq with hq | hq | hq
  · exact ⟨_, List.mem_cons_self, hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩

/-- A byte `transform` writes is safe. -/
theorem Pre.safe_wr (h : Pre c) {q : BitVec 64} (hq : c.Wr q) : c.Safe q := by
  obtain ⟨-, -, -, -, -, -, hwJ, -, -, -, ev, tb, -, -, hwin, -, -, -, -, -, -, -, -, h0, h8, h16, h24, -, -, -, -, -,
    -, -, -, -, hmapres, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  -- the region, its byte, and its byte's mapping
  obtain ⟨r, hr, hin, hmap⟩ : ∃ r ∈ rs, InRange r.1 r.2 q ∧ (c.m0.dmem.get? q).isSome := by
    rcases hq with hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact ⟨_, mem _ (List.mem_append_left _ List.mem_cons_self), hq, hmapres i hi⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact ⟨_, mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), hq,
        hwin.2.2.2.2.2.2.2 i hi⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      refine ⟨_, mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))), hq, ?_⟩
      rcases Nat.lt_or_ge i 8 with hi8 | hi8
      · exact usize_mapped h0 hi8
      rcases Nat.lt_or_ge i 16 with hi16 | hi16
      · exact usize_mapped_off h8 hi8 hi16
      rcases Nat.lt_or_ge i 24 with hi24 | hi24
      · exact usize_mapped_off h16 hi16 hi24
      · exact usize_mapped_off h24 hi24 (by omega)
  have hrs : InRegions rs q := ⟨r, hr, hin⟩
  obtain ⟨i, hi, rfl⟩ := inRange_off hin
  have hW := wr_tw hq
  have hE := hR.entry (mem_rw_tables hr)
  refine ⟨hE.2.1 i hi, hmap, fun hs ↦ hSP _ hs hrs,
    fun hd ↦ (hSA.2.2.2.1 _ (.inl hd)).2.2.2 ⟨_, List.mem_append_right _ hr, hin⟩,
    fun hd ↦ (hSA.2.2.2.1 _ (.inr hd)).2.2.2 ⟨_, List.mem_append_right _ hr, hin⟩,
    fun l hl j hj he ↦ hE.2.2 l hl j hj (he ▸ hin), hwJ _ hW⟩


omit [Kraken.Labels] in
theorem scratch_ret {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q := by
  unfold scratch scratchRet InRange at *
  omega

end

/-! ## The bytes the dispatches read, and the threads' memory -/

section
variable [Kraken.Labels] {c : Call}

/-- **A byte a dispatch reads** is data memory at the entry, off the stack, none of the runtime's, no GOT slot's, no
scratch's. -/
theorem Pre.reads_off (h : Pre c) {q : BitVec 64} (hq : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (c.sc.regions c.T) q := by
  obtain ⟨-, -, -, hPR, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨h1, h2, h3, h4⟩ := hSA.2.2.2.1 q (.inl hq)
  exact ⟨PoolReady.reads_mapped hPR (.inl hq), h1, h2, h3, fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩⟩

/-- **A byte a dispatch reads or the threads' own at the entry** (`WorkerMem`): off the stack, none of the runtime's, no GOT
slot's, no scratch's, data memory, none the runtime could change. -/
theorem Pre.wm_off (h : Pre c) {q : BitVec 64} (hq : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨
      WorkerMem c.σ c.wp c.T c.sc.tbs c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (c.sc.regions c.T) q ∧ ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  obtain ⟨-, -, hRt, hPR, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨h1, h2, h3, h4⟩ := hSA.2.2.2.1 q hq
  have hm : (c.m0.dmem.get? q).isSome := hq.elim (fun h ↦ PoolReady.reads_mapped hPR (.inl h)) fun h ↦
    workerMem_mapped hPR hRt.2.2.1 hSA.2.2.2.2.2 h
  have hr : ¬ InRegions (c.sc.regions c.T) q := fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hin⟩
  refine ⟨hm, h1, h2, h3, hr, ?_⟩
  rintro (h5 | h5 | ⟨i, hi, h5⟩)
  · exact h2 h5
  · exact absurd hm (by rw [Option.isNone_iff_eq_none.mp h5]; decide)
  · exact hr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h5⟩

end

/-! ## The facts at the entry and across `transform`'s writes -/

section
variable [Kraken.Labels] {c : Call}

/-- **At the entry** nothing is done: no dispatch, no sink call, the runtime at the entry's. -/
theorem Pre.doneAt_start (h : Pre c) : c.DoneAt [] c.σ c.sc.lines c.m0 := by
  obtain ⟨-, -, hRt, hPR, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAdm, -, -, -⟩ := h.pre
  obtain ⟨B, P, W, R, hU, -⟩ := hAdm
  exact ⟨c.m0.dmem,
    DispatchRt.of_agree ⟨hRt.2.1, hRt.2.2.1, hRt.2.2.2.2.1⟩ hPR ⟨rfl, rfl⟩ (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl) rfl
      (fun _ h ↦ .inl h),
    ⟨hU.refl _, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩

/-- **At the entry** nothing is done: no dispatch, no sink call. -/
theorem Pre.done_start (h : Pre c) : c.Done [] c.m0 := ⟨c.σ, c.sc.lines, h.doneAt_start⟩

/-- **At the entry the job's heap is in place.** -/
theorem Pre.heap_start (h : Pre c) : c.HeapAt c.σ c.sc.lines c.m0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHP, -⟩ := h.pre
  exact ⟨hHP.1, fun b hb ↦ h.heap_pool b hb⟩

/-- **The job's heap reads the same across `transform`'s own writes**: to its stack (off every live block) and to the
bytes it writes (which the heap ignores). -/
theorem Call.DoneAt.heap_eq (h : Pre c) {bs : List Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hd : c.DoneAt bs σ' lines' d) (hJH : c.HeapAt σ' lines' d)
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → scratch c.m0 c.S q ∨ c.Wr q) : c.H d.dmem = c.H d'.dmem := by
  obtain ⟨e, hD, -, -, -⟩ := hd
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHR, -, hHI, hSOL, -⟩ := h.pre
  have nrt : ∀ q, c.Safe q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q hq (h1 | h1 | ⟨i, hi, h1⟩)
    · exact hq.own h1
    · exact absurd hq.mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · exact hq.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  -- the job's heap: unchanged by the stack's bytes (off its blocks) and by `transform`'s (which it ignores)
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hRt.1.1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    unfold NoWrap
    omega
  have hstk : StackOffLive σ' (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) :=
    hSOL.of_dispatchRt hD (by omega) hnw
      (fun i hi ↦ ⟨nrt _ (h.safe_stack (ProverAsm.Commit.X64.inRange_add _ hi)),
        fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩)
  obtain ⟨dm, hdm⟩ := exists_mix (scratch c.m0 c.S) fun q _ ↦ hk q
  have h1 : c.H dm = c.H d.dmem := hHI _ _ fun p hp ↦ by
    rw [hdm]
    split
    · rfl
    · by_cases hx : X p
      · rcases hX p hx with h2 | h2
        · contradiction
        · exact absurd (wr_tw h2) hp
      · exact hs p hx
  have h2 : c.H dm = c.H d'.dmem := hHR _ _ fun p hp ↦ by
    rw [hdm]
    split
    · next hsc =>
      exfalso
      rcases hp with hJ | ⟨b, hb, hin⟩
      · exact (h.safe_stack (scratch_ret hsc)).j hJ
      · rw [h1] at hb
        have hl := (hJH.1 b hb).1
        exact not_both_of_apart (hstk b hl) (hD.1.2.1.2.2 b hl).2.1 hnw hin (scratch_ret hsc)
    · rfl
  exact h1.symm.trans h2

/-- **The facts survive `transform`'s own writes**: to its stack and to the bytes it writes (`Wr`). -/
theorem Call.DoneAt.keep (h : Pre c) {bs : List Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hd : c.DoneAt bs σ' lines' d) (hJH : c.HeapAt σ' lines' d)
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → scratch c.m0 c.S q ∨ c.Wr q) : c.DoneAt bs σ' lines' d' := by
  have hH := hd.heap_eq h hJH hk hs hX
  obtain ⟨e, hD, hSame, hSO, hK⟩ := hd
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := h.pre
  have hsafe : ∀ q, X q → c.Safe q := fun q hq ↦
    (hX q hq).elim (fun h1 ↦ h.safe_stack (scratch_ret h1)) h.safe_wr
  have nrt : ∀ q, c.Safe q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
    rintro q hq (h1 | h1 | ⟨i, hi, h1⟩)
    · exact hq.own h1
    · exact absurd hq.mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · exact hq.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  have nown : ∀ q, c.Safe q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hD.2.2.2.2.2.2.1 q ho with h1 | h1 | ⟨r, hr, hin⟩
    · exact hq.own h1
    · exact absurd hq.mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · have hr' : r ∈ c.sc.blocks c.T := by simpa using hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
      exact nrt q hq (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  have nreads : ∀ q, c.Safe q → ¬ PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q := by
    rintro q hq (hdr | ⟨i, hi, h1⟩)
    · exact (hD.reads hdr).elim hq.reads hq.work
    · exact hq.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩
  have nnl : ∀ q, c.Safe q → ¬ NewLive c.σ σ' c.T c.sc.lines lines' q := by
    rintro q hq ⟨b, hb, hold | ⟨i, hi, rfl⟩, -, hin⟩
    · rcases hD.2.2.2.2.2.1 b hb hold q hin with h1 | ⟨r, hr, -⟩
      · exact nrt q hq h1
      · exact absurd hr List.not_mem_nil
    · exact nrt q hq (.inr (.inr ⟨i, hi, hin⟩))
  have hD' := hD.keep hk (W := X) hs (fun q hq ↦ ⟨nown q (hsafe q hq), nreads q (hsafe q hq)⟩)
    (fun l hl i hi hx ↦ (hsafe _ hx).got l hl i hi rfl)
  refine ⟨e, hD', hSame, fun p hp ↦ ?_, fun p hr hp ↦ hk p (hK p hr hp)⟩
  by_cases hx : X p
  · refine absurd ?_ hp
    rcases hX p hx with h3 | h3
    · exact .inl ⟨.inl h3, fun h4 ↦ nnl p (hsafe p hx) h4.1⟩
    · exact .inr (.inl h3)
  · rw [hs p hx]
    refine hSO p fun h1 ↦ hp (h1.imp_left fun ⟨h2, h3⟩ ↦ ⟨h2, fun ⟨h4, b, hb, hin⟩ ↦ h3 ⟨h4, b, ?_, hin⟩⟩)
    rw [hH]
    exact hb

/-- **The job's heap survives `transform`'s own writes**: to its stack (off every live block) and to the bytes
it writes (which the heap ignores). -/
theorem Call.DoneAt.heap_keep (h : Pre c) {bs : List Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {d d' : MachineData} (hd : c.DoneAt bs σ' lines' d) (hJH : c.HeapAt σ' lines' d)
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → scratch c.m0 c.S q ∨ c.Wr q) : c.HeapAt σ' lines' d' := by
  have hH := hd.heap_eq h hJH hk hs hX
  -- the workers' array: none of `transform`'s writes, so the pool's memory is the same
  have harr : 2 ≤ c.T → ∀ q, InRange c.wp (workerBytes * c.T) q → d'.dmem.get? q = d.dmem.get? q := fun hT q hq ↦ by
    by_cases hx : X q
    · exact absurd (.inl ⟨hT, .inr (.inl hq)⟩) ((hX q hx).elim (fun h1 ↦ (h.safe_stack (scratch_ret h1)).reads)
        fun h1 ↦ (h.safe_wr h1).reads)
    · exact hs q hx
  refine ⟨fun b hb ↦ ?_, fun b hb q hq hpm ↦ ?_⟩
  · rw [← hH] at hb
    exact hJH.1 b hb
  · rw [← hH] at hb
    exact hJH.2 b hb q hq (hpm.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp)

end


/-! ## The return -/

@[expose] public section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The defer flag: the plan fuses rows exactly when `0 < deep_start < log_d`. -/
theorem Call.fuses_iff : c.plan.fusesRows = true ↔ 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N := by
  simp only [ProverAsm.Model.Ntt.Plan.fusesRows, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- A window's row from the plan's precondition on a window of half the domain: the plan fuses rows. -/
theorem Pre.fuses_of_half (h : Pre c) (hlt : c.a.windowRows < 2 ^ c.a.N) : c.plan.fusesRows = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, hs1, -, -, hrows, -⟩ := h.pre
  rcases hrows with he | ⟨-, hr⟩
  · omega
  have hr' := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff _ _ _ _).2 hr
  simp only [ProverAsm.Model.Ntt.Plan.rebuildsFromLanes, ProverAsm.Model.Ntt.Plan.readsLanes,
    ProverAsm.Model.Ntt.Plan.singleGatheredPass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr'
  obtain ⟨⟨⟨h1, -⟩, h3⟩, -, h4⟩ := hr'
  rw [Nat.min_eq_left h4] at h3
  show (decide (0 < _) && decide (_ < _)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  generalize (ProverAsm.Model.Ntt.Plan.new c.T c.a.N c.a.numNtts c.a.start).deepStart = ds at *
  generalize (ProverAsm.Model.Ntt.Plan.new c.T c.a.N c.a.numNtts c.a.start).start = st at *
  generalize (ProverAsm.Model.Ntt.Plan.new c.T c.a.N c.a.numNtts c.a.start).logD = N at *
  omega

/-- The window's words are off the stack and the result. -/
theorem Pre.win_apart (h : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ scratch c.m0 c.S q ∧ ¬ InRange (reg c.m0 .rdi) 48 q := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have hA := (List.pairwise_append.mp (List.pairwise_cons.mp hR.pw).2).1
  have h2 : [(reg c.m0 .rdi, 48), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))].Pairwise
      fun x y ↦ Apart x.1 x.2 y.1 y.2 :=
    hA.sublist (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))
  have hres := (hR.1.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ List.mem_cons_self)))).1
  have hwr := (hR.1.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).1
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hRt.1.1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    unfold NoWrap
    omega
  refine ⟨fun hs ↦ not_both_of_apart hwr.2 hwr.1 hnw hq (scratch_ret hs), fun hr ↦ ?_⟩
  have hap := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
  exact not_both_of_apart hap hres.1 hwr.1 hr hq

/-- **At the return**: the facts so far, the sink called on the plan's blocks `bs`, the window holding its final
rows, the result's words written, `IN_TASK` clear and memory since changed only in the frame and the result:
`TransformPostAt`. -/
theorem Call.DoneAt.post (h : Pre c) {bs : List Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {d m' : MachineData} (hd : c.DoneAt bs σ' lines' d) (hJH : c.HeapAt σ' lines' d)
    (hbs : Blocks c.a.firstRow c.a.windowRows c.kL bs) (hw : c.WinAt c.final d.dmem)
    (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = c.m0.regs.get64 r) (hdf : m'.df = false) (hk : Kept d.dmem m'.dmem)
    (hs : SameOutside d.dmem m'.dmem fun p ↦ scratch c.m0 c.S p ∨ InRange (reg c.m0 .rdi) 48 p)
    (hres : c.ResWords m'.dmem) (hit : WordAt m'.dmem (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) :
    ProverAsm.Contract.Commit.TransformPostAt c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 m' := by
  have hX : ∀ q, (scratch c.m0 c.S q ∨ InRange (reg c.m0 .rdi) 48 q) → scratch c.m0 c.S q ∨ c.Wr q :=
    fun q hq ↦ hq.imp_right fun h1 ↦ .inl h1
  have hJH' := hd.heap_keep h hJH hk hs hX
  obtain ⟨e, hD, hSame, hSO, hK⟩ := hd.keep h hJH hk hs hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -, -⟩ := h.pre
  obtain ⟨w0, w8, w16, w24, ⟨maxG, w32⟩, w40⟩ := hres
  refine ⟨σ', lines', c.plan.fusesRows, c.plan.deepStart, maxG, bs, e, hbs, hSame.1,
    ⟨hD, ⟨hsv, hK⟩, hdf, hSO.mono fun q hq ↦ hq.imp_right fun h ↦ h.elim wr_tw fun he ↦ ⟨_,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      by rw [he]; unfold InRange; simp⟩⟩, hit, hJH'.1,
    w0, w8, w16, w24, w32, ProverAsm.Model.Ntt.Plan.start_le_deepStart _ _ _ _,
    ProverAsm.Model.Ntt.Plan.deepStart_le _ _ _ _ hsN, w40, fun hf ↦ ?_, fun hlt ↦ h.fuses_of_half hlt,
    fun r hr l hl i hi ↦ ?_⟩
  · simp only [ProverAsm.Model.Ntt.Plan.fusesRows, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf
  · have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have hrow : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
    have hin : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
        (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ProverAsm.Commit.X64.inRange_add _ ?_
      rw [Nat.succ_mul] at hrow
      omega
    obtain ⟨n1, n2⟩ := h.win_apart hin
    rw [hs _ (by rintro (h1 | h1) <;> contradiction)]
    exact hw r hr l hl i hi

end

end

end ProverX64V3Clmul.Ntt.Transform
