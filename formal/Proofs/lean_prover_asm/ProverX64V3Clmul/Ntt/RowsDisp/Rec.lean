module

public import ProverX64V3Clmul.Ntt.RowsDisp.Wait
public import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: the runtime, the pool and memory since the base

`Call.Rec` is the record that the code of a dispatch keeps: the runtime at a state `σ`, the workers' scratches with the
lines `ls`, the pool between two dispatches, and memory against the base (`Call.RecW`). `O` is the job's output.

- `Rec.base`: the record at the base. `Rec.write`: across writes off the runtime, the scratches and the pool.
- `Rec.rtCall`: across a call of the runtime that gives it nothing.
- `Rec.ready`, `Rec.poolSite`: the pool is ready, and the site's first directive.
- `Core.step`: across a job, on the pool or in this thread.
- `Rec.dispatchRt`: the record is the statement's `DispatchRt`, with no block freed.

`TaskOk` is what the code around the job needs of `IN_TASK`'s byte, and `OutOk` where the job's output is.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_off)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The bytes that the runtime may change from the base on. -/
abbrev Call.Gone (c : Call) (q : BitVec 64) : Prop := RtMem c.σ c.T c.sc.lines c.m0.dmem q

/-- **The bytes that may differ from the base**: `IN_TASK`, the output, the call's stack, the runtime's, the workers'
scratches, and with two threads or more the pool's and its threads'. -/
def Call.RecW (c : Call) (O : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  q = c.it ∨ O q ∨ scratchRet c.m0 c.S q ∨ c.Gone q ∨ InRegions (c.sc.regions c.T) q ∨
    2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q)

/-- **`IN_TASK`'s byte** is off the stack, the runtime, the scratches and what a dispatch reads. -/
structure TaskOk (c : Call) : Prop where
  own : ¬ c.σ.own c.it
  stack : ¬ scratchRet c.m0 c.S c.it
  scr : ¬ InRegions (c.sc.regions c.T) c.it
  got : GotApart c.it 1
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem c.it
  some : (c.m0.dmem.get? c.it).isSome

/-- **The output** is data memory off the stack, the runtime, the scratches, what a dispatch reads, and `IN_TASK`. -/
structure OutOk (c : Call) (O : BitVec 64 → Prop) : Prop where
  own : ∀ q, O q → ¬ c.σ.own q
  stack : ∀ q, O q → ¬ scratchRet c.m0 c.S q
  scr : ∀ q, O q → ¬ InRegions (c.sc.regions c.T) q
  pool : ∀ q, O q → ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  task : ∀ q, O q → q ≠ c.it
  some : ∀ q, O q → (c.m0.dmem.get? q).isSome

/-- **The runtime, the pool's threads and memory** `d` since the base. -/
structure Call.Core (c : Call) (O : BitVec 64 → Prop) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  rt : RtAt c.rt σ d
  scratch : TlsScratch σ c.T c.sc.tbs c.sc.off ls d
  own : ∀ q, σ.own q → c.Gone q
  lines : ∀ i < c.T, ∀ q, InRange (lineBlock (ls i)).1 (lineBlock (ls i)).2 q → c.Gone q
  threads : SameThreads c.σ σ
  live : ∀ b ∈ c.σ.live, (∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) → b ∈ σ.live
  fresh : ∀ b ∈ σ.live, b ∉ c.σ.live → ∀ q, InRange b.1 b.2 q → c.Gone q
  kept : KeptOff c.Gone c.m0.dmem d
  hole : ∀ p, InHole p → Unm c.m0 p → (d.get? p).isNone
  mem : SameOutside c.m0.dmem d (c.RecW O)
  woken : 2 ≤ c.T → Woken c.T c.wp c.σ.thr c.m0.dmem d
  /-- Each started worker holds its number (`PoolReady` asks it at the next dispatch). -/
  ids : WorkerIdsSet c.T c.wp c.sc.tbs d
  new : NewLiveIn c.σ σ c.T c.sc.lines ls []

/-- **The record**: `Core`, with the pool between two dispatches. -/
structure Call.Rec (c : Call) (O : BitVec 64 → Prop) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop extends c.Core O σ ls d where
  words : 2 ≤ c.T → PoolWords c.pool c.wp c.T d

end

end

public section

section
variable [Host] {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ σ' : RtState} {ls ls' : Nat → BitVec 64 × Nat}
  {d d' : DataMem} {q : BitVec 64}

/-! ## The base's bytes -/

/-- **A byte of the pool or its threads** is off the stack, none of the runtime's, in no GOT slot, in no scratch. -/
theorem Pre.pool_off (hp : Pre X c) (h : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp.entry.shared.2.2.2.1 q h
  exact ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ => h4 ⟨r, List.mem_append_left _ hr, hx⟩⟩

omit [Host] in
/-- A worker's line is one of the scratches' regions. -/
theorem line_region {i : Nat} (hi : i < c.T) (hq : InRange (lineBlock (c.sc.lines i)).1 (lineBlock
    (c.sc.lines i)).2 q) :
    InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩

omit [Host] in
/-- A worker's cell is one of the scratches' regions. -/
theorem cell_region {i : Nat} (hi : i < c.T) (hq : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) :
    InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩

omit [Host] in
/-- A byte that is none of the runtime's, data memory and in no worker's scratch is not the runtime's to change. -/
theorem not_gone (h1 : ¬ c.σ.own q) (h2 : (c.m0.dmem.get? q).isSome) (h3 : ¬ InRegions (c.sc.regions c.T) q) :
    ¬ c.Gone q := by
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h2 hx
  · exact h3 (line_region hi hx)

omit [Host] in
/-- A byte that is not the runtime's to change is data memory. -/
theorem gone_some (h : ¬ c.Gone q) : (c.m0.dmem.get? q).isSome := by
  cases hm : c.m0.dmem.get? q with
  | none => exact absurd (.inr (.inl (by rw [hm]; rfl))) h
  | some v => rfl

/-- The call's stack is not the runtime's to change. -/
theorem Pre.stk_gone (hp : Pre X c) (hq : scratchRet c.m0 c.S q) : ¬ c.Gone q :=
  not_gone (hp.entry.rt.2.2.2.1 q hq) (hp.stk_some hq) fun hx => hp.entry.scr q hx hq

theorem OutOk.gone (hO : OutOk c O) (hq : O q) : ¬ c.Gone q := not_gone (hO.own q hq) (hO.some q hq) (hO.scr q hq)

theorem TaskOk.gone (hi : TaskOk c) : ¬ c.Gone c.it := not_gone hi.own hi.some hi.scr

/-- The bytes that a dispatch reads are data memory at the base. -/
theorem Pre.reads_some (hp : Pre X c) (hq : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome := PoolReady.reads_mapped hp.entry.ready (.inl hq)

omit [Host] in
/-- A dispatch reads the bytes that a ready pool fixes. -/
theorem fixed_reads [Kraken.Labels] (hq : PoolFixed c.T c.wp c.cell q) :
    DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := by
  rcases hq with (hq | hq | hq) | hq | ⟨hT, hq⟩
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))
  · exact .inl ⟨hT, .inr (.inl (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))))⟩

/-- **The bytes that a ready pool fixes** are not among those that may differ. -/
theorem Pre.fixed_off (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) (hq : PoolFixed c.T c.wp c.cell q) :
    ¬ c.RecW O q := by
  have hPR := hp.entry.ready
  have hr := fixed_reads (c := c) hq
  obtain ⟨h1, h2, -, h4⟩ := hp.pool_off (.inl hr)
  rintro (rfl | hx | hx | hx | hx | ⟨hT, hx⟩)
  · exact hi.pool (.inl hr)
  · exact hO.pool q hx (.inl hr)
  · exact h1 hx
  · exact not_gone h2 (hp.reads_some hr) h4 hx
  · exact h4 hx
  · have PP := hPR.1.2.1 hT
    have hA := ProverX64V3Clmul.Runtime.PoolAt.array PP.pool
    have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := hA.2
    rcases hx with hx | hx | ⟨i, h0, hi, hx⟩
    · rcases hq with hq | hq | ⟨-, hq⟩
      · exact (PP.statics q ⟨hT, .inl hx⟩).1 hq
      · exact (PP.statics q ⟨hT, .inl hx⟩).2 hq
      · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers
          (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2 hA.2
          (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))) hx
    · obtain ⟨-, l2, l3, l4⟩ := hPR.2.2.1 hT q hx
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact l3 hq
      · exact l4 hq
      · exact l2 (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega)))
    · have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
      rw [po_in (by decide) (by omega)] at hx
      have ha : InRange c.wp (workerBytes * c.T) q := by
        show InRange c.wp (24 * c.T) q
        rw [NativeRustcX64.Sym.inRange_iff hnw]
        omega
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).1 hq
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).2 hq
      · have hq : InRange c.wp 24 q := hq
        rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
        omega

/-- The `Pool`'s bytes may be written: none of the runtime's, in no GOT slot and no scratch, off the array. -/
theorem Pre.pool_quiet (hp : Pre X c) (hT : 2 ≤ c.T) (hq : InRange c.pool poolBytes q) :
    ¬ c.Gone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRange c.wp (workerBytes * c.T) q := by
  have PP := hp.entry.ready.1.2.1 hT
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inl hq⟩
  obtain ⟨-, a2, a3, a4⟩ := hp.pool_off (.inl hr)
  exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun hx =>
    ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
      (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq⟩

/-! ## The record -/

/-- **The record across writes** `W` off the runtime and the scratches: the pool's words apart. -/
theorem Call.Core.write (h : c.Core O σ ls d) (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → ¬ c.Gone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q) ∧ c.RecW O q) (hid : ∀ q, W q → ¬ IdMem c.T c.sc.tbs q) :
    c.Core O σ ls d' where
  rt := ProverX64V3Clmul.Runtime.RtAt.of_same h.rt hk hs (fun q hq ho => (hW q hq).1 (h.own q ho))
    fun l hl i hi hq => (hW _ hq).2.1 l hl i hi (BarFix.self _)
  scratch := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside h.scratch hk hs
    fun _ hi q hq hw => (hW q hw).2.2.1 (cell_region hi hq)
  own := h.own
  lines := h.lines
  threads := h.threads
  live := h.live
  fresh := h.fresh
  kept := fun q h1 h2 => hk q (h.kept q h1 h2)
  hole := fun p h1 h2 => by
    rw [hs p fun hw => (hW p hw).1 (.inr (.inl h2))]
    exact h.hole p h1 h2
  mem := fun q hq => (hs q fun hw => hq (hW q hw).2.2.2.2).trans (h.mem q hq)
  woken := fun hT => (h.woken hT).trans (Woken.of_kept fun q hq => hs q fun hw => (hW q hw).2.2.2.1 hT hq)
  ids := h.ids.of_same (fun hT q hq => hs q fun hw => (hW q hw).2.2.2.1 hT hq) fun q hq => hs q fun hw => hid q hw hq
  new := h.new

/-- A block of the entry that was no line is none of the lines now. -/
theorem Call.Core.old_ne (L : c.Core O σ ls d) (hp : Pre X c) {b : BitVec 64 × Nat}
    (hb : b ∈ c.σ.live) (hne : ∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) {i : Nat} (hi : i < c.T) :
    b ≠ lineBlock (ls i) := fun e => by
  have hla : LiveApart c.σ c.m0.dmem := hp.entry.rt.2.2.1
  have hbm := hla.2.2 b hb
  have hq : InRange b.1 b.2 b.1 := by simpa [InRange] using hbm.2.2.2.2.1
  rcases L.lines i hi b.1 (by rw [← e]; exact hq) with hx | hx | ⟨j, hj, hx⟩
  · refine hla.1 b hb 0 hbm.2.2.2.2.1 ?_
    rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]
    exact hx
  · exact ProverAsm.Runtime.not_none_of_some (BarFix.mapped hbm.1 hq) hx
  · have h0 : 0 < (c.sc.lines j).2 := by
      have hx : (b.1 - (lineBlock (c.sc.lines j)).1).toNat < lineBytes * (c.sc.lines j).2 := hx
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; omega
    have hl := ((hp.entry.ready.1.2.2.2.1 j hj).2.1 h0)
    exact Fragment.not_apart hbm.2.1 (hla.2.2 _ hl).2.1 hq hx (live_apart hla.2.1 b hb _ hl (hne j hj))

/-- What the runtime may change from a later state on, it may change from the base on. -/
theorem Call.Core.gone (h : c.Core O σ ls d) (hq : RtMem σ c.T ls d q) : c.Gone q := by
  rcases hq with hx | hx | ⟨i, hi, hx⟩
  · exact h.own q hx
  · exact Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (h.kept q hn (gone_some hn)) hx
  · exact h.lines i hi q hx

/-- **The record across a job**, on the pool or in this thread: what the job's end says of the runtime (`RtStep`), of
the new blocks, of the hole and of memory. -/
theorem Call.Core.step {m m' : MachineData} (h : c.Core O σ ls m.dmem) (hp : Pre X c)
    (hs : RtStep c.rt c.T c.sc.tbs c.sc.off σ ls σ' ls' m m') (hn : NewLiveIn σ σ' c.T ls ls' [])
    (hh : HoleKept m m') (hk : KeptOff (RtMem σ c.T ls m.dmem) m.dmem m'.dmem)
    (same : SameOutside m.dmem m'.dmem (c.RecW O)) (hw : 2 ≤ c.T → Woken c.T c.wp σ.thr m.dmem m'.dmem)
    (hids : WorkerIdsSet c.T c.wp c.sc.tbs m.dmem → WorkerIdsSet c.T c.wp c.sc.tbs m'.dmem) :
    c.Core O σ' ls' m'.dmem := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hs
  exact {
    rt := r1
    scratch := r2
    own := fun p hx => h.gone (r5 p hx)
    lines := fun i hi p hx => h.gone (r3 i hi p hx)
    threads := ⟨r7.1.trans h.threads.1, r7.2.trans h.threads.2⟩
    live := fun b hb hne => r4 b (h.live b hb hne) fun i hi => h.old_ne hp hb hne hi
    fresh := fun b hb hnb p hx => by
      by_cases hl : b ∈ σ.live
      · exact h.fresh b hl hnb p hx
      · exact h.gone (r6 b hb hl p hx)
    kept := fun p hg hm => hk p (fun hx => hg (h.gone hx)) (h.kept p hg hm)
    hole := fun p hp0 hu => hh p hp0 (h.hole p hp0 hu)
    mem := fun q hq => (same q hq).trans (h.mem q hq)
    woken := fun hT => by
      have hw' := hw hT
      rw [h.threads.2] at hw'
      exact (h.woken hT).trans hw'
    ids := hids h.ids
    new := fun b hb hnb => by
      refine hn b hb ?_
      by_cases hl : b ∈ σ.live
      · rcases h.new b hl hnb with hx | hx
        · exact absurd hx List.not_mem_nil
        · exact .inr hx
      · exact .inl hl }

namespace Call.Rec

/-- **The record at the base.** -/
theorem base (hp : Pre X c) : c.Rec O c.σ c.sc.lines c.m0.dmem where
  rt := ⟨hp.entry.rt.2.1, hp.entry.rt.2.2.1, hp.entry.rt.2.2.2.2.1⟩
  scratch := hp.entry.ready.1.2.2.2.1
  own := fun _ hq => .inl hq
  lines := fun i hi _ hq => .inr (.inr ⟨i, hi, hq⟩)
  threads := ⟨rfl, rfl⟩
  live := fun _ hb _ => hb
  fresh := fun _ hb hn => absurd hb hn
  kept := fun _ _ hm => hm
  hole := fun _ _ hu => Option.isNone_iff_eq_none.mpr (by
    unfold Unm at hu
    exact Option.isNone_iff_eq_none.mp hu)
  mem := fun _ _ => rfl
  woken := fun _ => Woken.of_kept fun _ _ => rfl
  ids := hp.entry.ready.2.2.2.2
  words := fun hT => (hp.entry.ready.1.2.1 hT).words
  new := fun b hb hn => hn.elim (fun hn => absurd hb hn) .inr

/-- **The pool is ready for the next dispatch.** -/
theorem ready (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) :
    PoolReady σ c.T c.pool c.wp c.cell { c.sc with lines := ls } d := by
  have hPR := hp.entry.ready
  refine PoolReady.carry hPR h.threads h.rt.2.1 h.rt.2.2 h.scratch
    (fun b hb ⟨q, hq, hm⟩ => h.live b hb fun i hi e => ?_)
    (fun i h0 hi => h.live _ ?_ fun j _ => threadBlock_ne_line _ _) h.words
    (fun q hq => h.mem q (hp.fixed_off hi hO hq)) h.woken fun _ => h.ids
  · rw [e] at hq
    exact (hp.pool_off (.inl (.inl hm))).2.2.2 (line_region hi hq)
  · exact ((hPR.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1

/-- **The record across writes** `W` off the runtime, the scratches and the pool. -/
theorem write (h : c.Rec O σ ls d) (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → ¬ c.Gone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q ∧ ¬ InRange c.pool poolBytes q) ∧ c.RecW O q)
    (hid : ∀ q, W q → ¬ IdMem c.T c.sc.tbs q) : c.Rec O σ ls d' where
  toCore := h.toCore.write hk hs (fun q hw =>
    have h' := hW q hw
    ⟨h'.1, h'.2.1, h'.2.2.1, fun hT => (h'.2.2.2.1 hT).1, h'.2.2.2.2⟩) hid
  words := fun hT => (h.words hT).keep fun q hq => hs q fun hw => ((hW q hw).2.2.2.1 hT).2 hq

/-- The code's own writes: the call's stack and `IN_TASK`. -/
theorem own_quiet (hp : Pre X c) (hi : TaskOk c) (hq : scratchRet c.m0 c.S q ∨ q = c.it) :
    ¬ c.Gone q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q ∧ ¬ InRange c.pool poolBytes q) ∧ c.RecW O q := by
  rcases hq with hq | rfl
  · refine ⟨hp.stk_gone hq, fun l hl i hi hx => hp.entry.rt.2.2.2.2.2 l hl i hi (by rwa [BarFix.one hx]),
      fun hx => hp.entry.scr q hx hq, fun hT => ⟨fun hx => ?_, fun hx => ?_⟩, .inr (.inr (.inl hq))⟩
    · exact (hp.pool_off (.inl (.inl ⟨hT, .inr (.inl hx)⟩))).1 hq
    · exact (hp.pool_off (.inl (.inl ⟨hT, .inl hx⟩))).1 hq
  · exact ⟨hi.gone, hi.got, hi.scr, fun hT => ⟨fun hx => hi.pool (.inl (.inl ⟨hT, .inr (.inl hx)⟩)),
      fun hx => hi.pool (.inl (.inl ⟨hT, .inl hx⟩))⟩, .inl rfl⟩

/-- The code's own writes are no worker's `WORKER_ID`. -/
theorem own_not_id (hp : Pre X c) (hi : TaskOk c) (hq : scratchRet c.m0 c.S q ∨ q = c.it) : ¬ IdMem c.T c.sc.tbs q :=
  fun ⟨i, _, hi', hx⟩ => by
    have hP : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := .inr (.inl ⟨i, hi', .inr hx⟩)
    rcases hq with hq | rfl
    · exact (hp.pool_off hP).1 hq
    · exact hi.pool hP

/-- **The record across the code's own writes.** -/
theorem code (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hk : Kept d d')
    (hs : SameOutside d d' fun q => scratchRet c.m0 c.S q ∨ q = c.it) : c.Rec O σ ls d' :=
  h.write hk hs (fun _ hq => own_quiet hp hi hq) fun _ hq => own_not_id hp hi hq

/-- **A byte of the pool or its threads** in this state's terms is one in the base's. -/
theorem bytes_back (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O)
    (hq : PoolBytes σ c.T c.pool c.wp c.cell c.sc.tbs d q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome := by
  have hPR := hp.entry.ready
  have hSA := hp.entry.shared
  have arr0 : 2 ≤ c.T → ∀ q, InRange c.wp workerBytes q → d.get? q = c.m0.dmem.get? q := fun hT q hq =>
    h.mem q (hp.fixed_off hi hO (.inr (.inr ⟨hT, hq⟩)))
  have start : 2 ≤ c.T → StartMem c.σ c.T c.sc.tbs q →
      PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome := fun hT hq =>
    ⟨.inr (.inr ⟨hT, hq⟩), (hSA.2.2.2.2.2 hT).1 q (.inl hq)⟩
  rcases hq with (hq | hq) | ⟨i, hi, ⟨hT, h0, hw, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · rcases PoolMem.back h.woken arr0 hq with hq' | ⟨i, h0, hi, hq'⟩
    · exact ⟨.inl (.inl hq'), hp.reads_some (.inl hq')⟩
    · exact start hq.1 (.inl ⟨i, h0, hi, .inl hq'⟩)
  · exact ⟨.inl (.inr hq), hp.reads_some (.inr hq)⟩
  · refine start hT (.inl ⟨i, h0, hi, .inl ?_⟩)
    rcases (h.woken hT).started (arr0 hT) hi hw with ⟨w0, e⟩ | ⟨-, e⟩
    · rwa [e, ((hPR.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 w0] at hq
    · rwa [e] at hq
  · exact ⟨.inr (.inl ⟨i, hi, .inr hq⟩), ((hPR.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hq)).1⟩
  · refine start hT ?_
    unfold StartMem at hq ⊢
    rwa [h.threads.2] at hq

/-- What a dispatch reads is off the call's stack and none of the runtime's. -/
theorem reads_off (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O)
    (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d q) : ¬ scratchRet c.m0 c.S q ∧ ¬ σ.own q := by
  rcases hq with hq | ⟨i, hi, hq⟩
  · obtain ⟨hb, hm⟩ := h.bytes_back hp hi hO (.inl hq)
    obtain ⟨a1, a2, -, a4⟩ := hp.pool_off hb
    exact ⟨a1, fun ho => not_gone a2 hm a4 (h.own q ho)⟩
  · exact ⟨fun hx => hp.entry.scr q (cell_region hi hq) hx, fun ho => ((h.scratch i hi).2.2.2.1 q hq).1 ho⟩

/-- **The record across a call of the runtime** that gives it nothing and keeps the live blocks, with `Sc` bytes of
stack below the frame. -/
theorem rtCall {m m2 : MachineData} {σ2 : RtState} {Sc : Nat} (h : c.Rec O σ ls m.dmem) (hp : Pre X c) (hi : TaskOk c)
    (hO : OutOk c O) (hSc : Sc + 608 ≤ c.S) (hsp : rspOf m = c.fbase)
    (hpost : RtPost c.rt Sc σ σ2 (fun _ => False) m m2) (hlive : σ2.live = σ.live) (hhk : HoleKept m m2) :
    c.Rec O σ2 ls m2.dmem := by
  have hstk : ∀ q, ProverAsm.Runtime.scratch m Sc q → scratchRet c.m0 c.S q := fun q hq =>
    (hp.callee_stk hSc hsp (BarFix.toRet hq)).1
  have none_gone : ∀ q, (m.dmem.get? q).isNone → c.Gone q := fun q hq =>
    Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (h.kept q hn (gone_some hn)) hq
  have reads : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off m.dmem q → (m.dmem.get? q).isSome →
      m2.dmem.get? q = m.dmem.get? q := fun q hq hm => hpost.frame q fun hx => by
    obtain ⟨h1, h2⟩ := h.reads_off hp hi hO hq
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact h1 (hstk q hx)
    · exact hx
    · exact ProverAsm.Runtime.not_none_of_some hm hx
  have hready := h.ready hp hi hO
  -- The workers' `WORKER_ID`s: mapped, none of the runtime's, off the stack.
  have ids : ∀ q, IdMem c.T c.sc.tbs q → m2.dmem.get? q = m.dmem.get? q := fun q ⟨i, _, hi', hx⟩ =>
    hpost.frame q fun hw => by
      have hP : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := .inr (.inl ⟨i, hi', .inr hx⟩)
      obtain ⟨a1, a2, -, a4⟩ := hp.pool_off hP
      rcases hw with hw | hw | hw | hw
      · exact not_gone a2 (PoolReady.tlsByte hp.entry.ready hi' (.inr (.inl hx))).1 a4 (h.own q hw)
      · exact a1 (hstk q hw)
      · exact hw
      · exact ProverAsm.Runtime.not_none_of_some (PoolReady.tlsByte hready hi' (.inr (.inl hx))).1 hw
  have hR2 : PoolReady σ2 c.T c.pool c.wp c.cell { c.sc with lines := ls } m2.dmem :=
    PoolReady.of_agree hready hpost.threads hpost.rtAt.2.1 (fun q h1 h2 => hpost.keep.getRt h1 h2) reads
      (fun b hb => by rw [hlive]; exact hb) (fun b hb => by rw [hlive] at hb; exact hb)
      (fun q hq => (hpost.owns q hq).imp_right fun hx => hx.elim id False.elim) ids
  have there : ∀ q, PoolMem c.pool c.wp c.T m.dmem q → (m.dmem.get? q).isSome := fun q hq =>
    PoolReady.reads_mapped hready (.inl (.inl hq))
  refine ⟨⟨hpost.rtAt, hR2.1.2.2.2.1, fun q hq => ?_, h.lines,
    ⟨hpost.threads.1.trans h.threads.1, hpost.threads.2.trans h.threads.2⟩,
    fun b hb hne => by rw [hlive]; exact h.live b hb hne, fun b hb => by rw [hlive] at hb; exact h.fresh b hb,
    fun q hg hm => hpost.keep.getRt (fun ho => hg (h.own q ho)) (h.kept q hg hm),
    fun p h1 h2 => hhk p h1 (h.hole p h1 h2), fun q hq => ?_, fun hT => (h.woken hT).trans (Woken.of_kept
      fun q hq => reads q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) (there q ⟨hT, .inr (.inl hq)⟩)), hR2.2.2.2.2,
    fun b hb => h.new b (by rw [hlive] at hb; exact hb)⟩,
    fun hT => (h.words hT).keep fun q hq => reads q (.inl (.inl ⟨hT, .inl hq⟩)) (there q ⟨hT, .inl hq⟩)⟩
  · rcases hpost.owns q hq with hx | hx | hx
    · exact h.own q hx
    · exact none_gone q hx
    · exact hx.elim
  · refine (hpost.frame q fun hx => hq ?_).trans (h.mem q hq)
    rcases hx with hx | hx | hx | hx
    · exact .inr (.inr (.inr (.inl (h.own q hx))))
    · exact .inr (.inr (.inl (hstk q hx)))
    · exact hx.elim
    · exact .inr (.inr (.inr (.inl (none_gone q hx))))

/-- **What has changed since the base**, as a dispatch asks it. -/
theorem since (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) (hT : 2 ≤ c.T) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ ls d where
  kept := fun q hn hm => h.kept q (fun hx => hn (.inl hx)) hm
  own := fun q hq => .inl (h.own q hq)
  lines := fun w hw q hq => .inl (h.lines w hw q hq)
  threads := h.threads
  workers := (h.words hT).2.2.2.1.2.trans (hp.entry.ready.1.2.1 hT).words.2.2.2.1.2.symm
  started := fun _ hj hw => (h.woken hT).started
    (fun q hq => h.mem q (hp.fixed_off hi hO (.inr (.inr ⟨hT, hq⟩)))) hj hw
  ids := fun _ => h.ids.congr_tbs fun i hi => ((hp.entry.ready.1.2.2.2.1 i hi).2.2.2.2.1).symm

/-- What the pool's threads may write is the pool's memory or `LateMem`. -/
theorem lateFree_mem (hp : Pre X c) (hT : 2 ≤ c.T) (h : LateFree c.σ c.wp c.T c.sc.tbs q) :
    PoolMem c.pool c.wp c.T c.m0.dmem q ∨ LateMem c.σ c.T c.sc.tbs q := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · exact .inr h
  refine .inl ⟨hT, .inr (.inl ?_)⟩
  have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 :=
    (ProverX64V3Clmul.Runtime.PoolAt.array (hp.entry.ready.1.2.1 hT).pool).2
  have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := h
  rw [po_in (by decide) (by omega)] at hx
  show InRange c.wp (24 * c.T) q
  rw [NativeRustcX64.Sym.inRange_iff hnw]
  omega

/-- **A byte off all that may differ** is as at the base. -/
theorem same (h : c.Rec O σ ls d) (hp : Pre X c) (h1 : ¬ c.σ.own q) (h2 : ¬ scratchRet c.m0 c.S q)
    (h3 : ¬ InRegions (c.sc.regions c.T) q) (h4 : (c.m0.dmem.get? q).isSome) (h5 : q ≠ c.it) (h6 : ¬ O q)
    (h7 : 2 ≤ c.T → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q) :
    d.get? q = c.m0.dmem.get? q := h.mem q fun hx => by
  rcases hx with hx | hx | hx | hx | hx | ⟨hT, hx | hx⟩
  · exact h5 hx
  · exact h6 hx
  · exact h2 hx
  · exact not_gone h1 h4 h3 hx
  · exact h3 hx
  · exact (h7 hT).1 ⟨hT, .inl hx⟩
  · exact (lateFree_mem hp hT hx).elim (h7 hT).1 (h7 hT).2

/-- **The site's first directive**, its registers given. -/
theorem poolSite {m : MachineData} (h : c.Rec O σ ls m.dmem) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O)
    (hro : ∀ q, O q → ¬ ThreadRo q ∧ ¬ InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q)
    (hT : 2 ≤ c.T) (hsp : rspOf m = c.fbase + 8#64) (hdf : m.df = false) (hn : (reg m X.nR).toNat = c.n) :
    PoolSite X c ls σ m where
  rsp := hsp
  df := hdf
  tasks := hn
  two := hT
  rt := h.rt
  live := h.live
  ready := h.ready hp hi hO
  since := h.since hp hi hO hT
  ro := fun q hq => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.entry.shared.2.2.2.2.1 hT q hq
    exact h.same hp a2 a1 a4 ((hp.entry.shared.2.2.2.2.2 hT).1 q (.inr hq))
      (fun e => hp.itRo hT (e ▸ hq)) (fun hx => (hro q hx).1 hq) fun _ => (hp.entry.ready.2.2.2.1 hT).2.2 q hq
  vt := fun q hq => by
    obtain ⟨a1, a2, a3, a4⟩ := hp.entry.vt q hq
    obtain ⟨b1, b2, b3⟩ := hp.vtOff hT q hq
    exact h.same hp a2 a3 (fun ⟨r, hr, hx⟩ => a4 ⟨r, List.mem_append_left _ hr, hx⟩) a1 b3
      (fun hx => (hro q hx).2 hq) fun _ => ⟨b1, b2⟩
  stk := fun q hq => h.kept q (hp.stk_gone hq) (hp.stk_some hq)

/-- **The record is `DispatchRt`**, with no block freed. -/
theorem dispatchRt (h : c.Rec O σ ls d) (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) {m : MachineData}
    (hm : m.dmem = d) : DispatchRt c.rt c.σ σ c.pool c.wp c.cell c.T c.sc [] ls c.m0 m := by
  subst hm
  refine ⟨h.rt, fun b hb hn _ => h.live b hb fun i hi e => hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩),
    h.ready hp hi hO, fun q hq => PoolMem.back h.woken
      (fun hT q hq => h.mem q (hp.fixed_off hi hO (.inr (.inr ⟨hT, hq⟩)))) hq,
    fun i hi q hq => .inl (h.lines i hi q hq), fun b hb hn q hq => .inl (h.fresh b hb hn q hq), fun q hq => ?_,
    h.threads⟩
  rcases h.own q hq with hx | hx | ⟨i, hi, hx⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hx⟩)

end Call.Rec

end

end

#guard_axioms Call.Rec.rtCall
#guard_axioms Call.Rec.poolSite
#guard_axioms Call.Rec.dispatchRt

end ProverX64V3Clmul.Ntt.RowsDisp
