module

public import ProverX64V3Clmul.Runtime.PoolSiteOf

/-!
# `OffLive` and `LinesOffPool` as invariants of the runtime

`PoolSiteOf` takes two facts of the state that the pool's readiness does not state: the thread's
fixed bytes (the statics, `IN_TASK`, `WORKER_ID`, the workers' `SCRATCH` cells) in no live heap block
(`OffLive`), and no worker's lines one of the pool's blocks (`LinesOffPool`). Both hold along a run:
the runtime's contracts hand out only blocks of bytes it owned, unmapped bytes or bytes of blocks
live before (`FromRt`), and the fixed bytes are mapped and none of the runtime's.

`OffLive`:
- `OffLive.of_new`: across a step whose new live blocks are `FromRt`, the fixed bytes mapped and not
  the runtime's before it (`fixed_of_ready` gives this where the pool is ready). `OffLive.of_sub`:
  across a step that only drops live blocks (`free`, the C library's calls that keep them).
- `OffLive.of_rtStep`: across a dispatch (`RtStep`: its new blocks are of `RtMem`).
- `OffLive.of_handed`, `OffLive.of_allocated`, `OffLive.of_regrown`: across an allocation
  (`Allocated`: `malloc`, `calloc`, `__rust_alloc{,_zeroed}`), `posix_memalign`'s success, and a
  `realloc` that moves the block.
- `OffLive.of_init`: across the pool's setup, given the dispatcher's own fixed bytes off the live
  blocks before it, the workers' cells the runtime's or unmapped before it (`WorkersFresh`), and every
  block new after it `FromRt` and apart from the workers' cells (`hnew`). `PoolInitSpec` does not
  state `hnew` (nor `TopologyInitSpec` its first half): their posts leave the blocks they hand out
  unconstrained beyond `PoolLive`. `hnew` is a named local premise, not a contract change (both
  contracts are statement-side): its producer is the machine proof of the pool's and the topology's
  setup, which shows where their blocks come from.

`LinesOffPool`:
- `LinesOffPool.of_apart`: from the lines holding no byte of the pool's memory.
- `LinesOffPool.of_init`: at the pool's setup (`PoolInitSpec`: the pool's memory was the runtime's or
  unmapped), the lines live before it.
- `LinesOffPool.of_rtStep`: across a dispatch, whose new lines are of `RtMem`, the workers' array
  kept; `LinesOffPool.of_agree`: across a step that keeps the lines and the workers' array.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **Bytes a block new to the live set may hold**, from the runtime at `σ` in memory `d`: the
runtime's, unmapped ones, or bytes of a block live in `σ`. -/
def FromRt (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  σ.own q ∨ (d.get? q).isNone ∨ ∃ b ∈ σ.live, InRange b.1 b.2 q

section
variable [Kraken.Labels] {σ σ' : RtState} {T : Nat} {it cell : BitVec 64} {tbs : Nat → BitVec 64}
  {off : Nat} {d : DataMem}

/-! ## `OffLive` -/

/-- **`OffLive` across a step whose new live blocks are `FromRt`**: the fixed bytes are mapped and
none of the runtime's before it, so no new block holds one. -/
theorem OffLive.of_new (h : OffLive σ T it cell tbs off)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) → (d.get? q).isSome ∧ ¬ σ.own q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → FromRt σ d q) :
    OffLive σ' T it cell tbs off := by
  intro q hq b hb hin
  by_cases hold : b ∈ σ.live
  · exact h q hq b hold hin
  · rcases hnew b hb hold q hin with ho | hn | ⟨b0, hb0, hin0⟩
    · exact (hfix q hq).2 ho
    · have hs := (hfix q hq).1
      rw [Option.isNone_iff_eq_none.mp hn] at hs
      cases hs
    · exact h q hq b0 hb0 hin0

omit [Kraken.Labels] in
/-- **A byte of `RtMem` is `FromRt`**: a scratch line of a byte or more is live (`TlsScratch`). -/
theorem fromRt_of_rtMem {lines : Nat → BitVec 64 × Nat}
    (htls : TlsScratch σ T tbs off lines d) {q : BitVec 64} (h : RtMem σ T lines d q) : FromRt σ d q := by
  rcases h with h | h | ⟨i, hi, hl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases Nat.eq_zero_or_pos (lines i).2 with h0 | hpos
    · unfold InRange at hl
      simp [lineBlock, h0] at hl
    · exact .inr (.inr ⟨_, (htls i hi).2.1 hpos, hl⟩)

/-- **`OffLive` across a step that adds no live block.** -/
theorem OffLive.of_sub (h : OffLive σ T it cell tbs off) (hsub : ∀ b ∈ σ'.live, b ∈ σ.live) :
    OffLive σ' T it cell tbs off :=
  fun q hq b hb ↦ h q hq b (hsub b hb)

/-- **`OffLive` across a dispatch** (`RtStep`, from `m`, the scratches holding `lines`). -/
theorem OffLive.of_rtStep {rt : Runtime} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : OffLive σ T it cell tbs off) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) →
        (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hs : RtStep rt T tbs off σ lines σ' lines' m m') : OffLive σ' T it cell tbs off :=
  h.of_new hfix fun b hb hn q hq ↦ fromRt_of_rtMem htls (hs.2.2.2.2.2 b hb hn q hq)

/-- **`OffLive` across a step that hands out one block** `(p, n)` (`Handed`, from the runtime's
memory, unmapped bytes or the bytes `G`, each in a block live before), the other live blocks live
before. -/
theorem OffLive.of_handed {S : Nat} {G : BitVec 64 → Prop} {m m' : MachineData} {p : BitVec 64}
    {n : Nat} (h : OffLive σ T it cell tbs off)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) →
        (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hG : ∀ q, G q → ∃ b ∈ σ.live, InRange b.1 b.2 q) (hd : Handed S σ σ' G m m' p n)
    (hlive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b = (p, n)) : OffLive σ' T it cell tbs off :=
  h.of_new hfix fun b hb hn q hq ↦ by
    rcases hlive b hb with h1 | rfl
    · exact absurd h1 hn
    · have hi : (q - p).toNat < n := hq
      have hx := (hd.2.2 _ hi).1
      rw [eq_add_off] at hx
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (hG q hx))

/-- **`OffLive` across an allocation** (`Allocated`: `malloc`, `calloc`, `__rust_alloc`,
`__rust_alloc_zeroed`). -/
theorem OffLive.of_allocated {rt : Runtime} {S : Nat} {m m' : MachineData} {p : BitVec 64} {n : Nat}
    {al : BitVec 64 → Prop} (h : OffLive σ T it cell tbs off)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) →
        (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (ha : Allocated rt S σ σ' m m' p n al) : OffLive σ' T it cell tbs off := by
  rcases ha.2.1 with ⟨-, hl⟩ | ⟨-, hd, -, hl⟩
  · exact h.of_sub fun b hb ↦ by rw [hl] at hb; exact hb
  · exact h.of_handed hfix (G := fun _ ↦ False) (fun _ hq ↦ False.elim hq) hd fun b hb ↦ by
      rw [hl, List.mem_cons] at hb
      exact hb.symm

/-- **`OffLive` across a moving `realloc`** of the live block `(p0, n0)` to `(q, n)` (`ReallocSpec`,
`RustReallocSpec`): the new block is handed out from the runtime's, unmapped bytes or the old
block's. -/
theorem OffLive.of_regrown {S : Nat} {m m' : MachineData} {p0 q : BitVec 64} {n0 n : Nat}
    (h : OffLive σ T it cell tbs off)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) →
        (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hp0 : (p0, n0) ∈ σ.live) (hd : Handed S σ σ' (InRange p0 n0) m m' q n)
    (hl : σ'.live = (q, n) :: σ.live.erase (p0, n0)) : OffLive σ' T it cell tbs off :=
  h.of_handed hfix (fun x hx ↦ ⟨_, hp0, hx⟩) hd fun b hb ↦ by
    rw [hl, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact .inr rfl
    · exact .inl (List.mem_of_mem_erase hb)

/-- **The fixed bytes are mapped and none of the runtime's** where the pool is ready, `IN_TASK`
at `it` clear and the runtime owning none of the bytes a dispatch reads nor `IN_TASK`: what
`OffLive.of_new` takes. -/
theorem fixed_of_ready {pool wp : BitVec 64} {sc : Scratches} (h : PoolReady σ T pool wp cell sc d)
    (hit : WordAt d it 1 0) (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange it 1 q → ¬ σ.own q) :
    ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) →
        (d.get? q).isSome ∧ ¬ σ.own q := by
  rintro q (hq | hq | hq | ⟨i, hi, hq⟩)
  · exact ⟨statM_of_ready h q hq, hrd q (.inl hq.dispatchReads)⟩
  · refine ⟨?_, hrd q (.inr hq)⟩
    have := hit.1 _ hq
    rwa [eq_add_off] at this
  · obtain ⟨w0, hw0, -⟩ := h.1.2.2.1
    refine ⟨?_, hrd q (.inl (.inr (.inr (.inr (.inl hq)))))⟩
    have := hw0.1 _ hq
    rwa [eq_add_off] at this
  · have hs := h.1.2.2.2.1 i hi
    refine ⟨?_, (hs.2.2.2 q hq).1⟩
    have := hs.1.2.2.2.2.2.2.2.2.1 _ hq
    rwa [eq_add_off] at this

/-- **`OffLive` at the pool's setup**, from `σ` in `d` to `σ'`, `T` threads: the dispatcher's own
fixed bytes (worker `0`'s cell among them) off the live blocks before it, mapped and none of the
runtime's; the workers' cells the runtime's or unmapped before it (`WorkersFresh`); the live blocks
before it apart and mapped (`LiveApart`); and every block new after it `FromRt` and apart from the
workers' cells (`hnew`: a named local premise, which `PoolInitSpec` does not state; its producer is
the machine proof of the pool's setup, and of the topology's for the blocks that setup hands out). -/
theorem OffLive.of_init (h1 : OffLive σ 1 it cell tbs off)
    (hfix : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < 1, InRange (scratchCell (tbs i) off) scratchCellBytes q) → (d.get? q).isSome ∧ ¬ σ.own q)
    (hla : LiveApart σ d)
    (hcw : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      σ.own q ∨ (d.get? q).isNone)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q →
      FromRt σ d q ∧ ∀ i, 0 < i → i < T → ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q) :
    OffLive σ' T it cell tbs off := by
  intro q hq b hb hin
  have hsplit : (Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      ∃ i < 1, InRange (scratchCell (tbs i) off) scratchCellBytes q) ∨
      ∃ i, 0 < i ∧ i < T ∧ InRange (scratchCell (tbs i) off) scratchCellBytes q := by
    rcases hq with h | h | h | ⟨i, hi, hc⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact .inl (.inr (.inr (.inr ⟨0, by decide, hc⟩)))
      · exact .inr ⟨i, hpos, hi, hc⟩
  by_cases hold : b ∈ σ.live
  · rcases hsplit with h0 | ⟨i, hi0, hi, hc⟩
    · exact h1 q h0 b hold hin
    · have hi' : (q - b.1).toNat < b.2 := hin
      rcases hcw i hi0 hi q hc with ho | hn
      · have := hla.1 b hold _ hi'
        rw [eq_add_off] at this
        exact this ho
      · have hm := (hla.2.2 b hold).1 _ hi'
        rw [eq_add_off, Option.isNone_iff_eq_none.mp hn] at hm
        cases hm
  · obtain ⟨hsrc, hcells⟩ := hnew b hb hold q hin
    rcases hsplit with h0 | ⟨i, hi0, hi, hc⟩
    · rcases hsrc with ho | hn | ⟨b0, hb0, hin0⟩
      · exact (hfix q h0).2 ho
      · have hs := (hfix q h0).1
        rw [Option.isNone_iff_eq_none.mp hn] at hs
        cases hs
      · exact h1 q h0 b0 hb0 hin0
    · exact hcells i hi0 hi hc

end

/-! ## `LinesOffPool` -/

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {p wp : BitVec 64} {lines : Nat → BitVec 64 × Nat}
  {d d' : DataMem}

omit [Kraken.Labels] in
/-- **No worker's lines are one of the pool's blocks** if no line holds a byte of the pool's memory:
with two threads or more, each block holds one (the `Pool` its first byte, the array its first, a started
worker's thread block its parker word). -/
theorem LinesOffPool.of_apart (hT : 2 ≤ T)
    (h : ∀ i < T, 0 < (lines i).2 → ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
      ¬ PoolMem p wp T d q) : LinesOffPool p wp T lines d := by
  intro i hi hpos
  have hn := h i hi hpos
  refine ⟨fun e ↦ hn p ?_ ⟨hT, .inl (inRange_self (by decide))⟩,
    fun e ↦ hn wp ?_ ⟨hT, .inr (.inl (inRange_self ?_))⟩,
    fun j hj ho e ↦ hn (parkerOf d wp j) ?_ ⟨hT, .inr (.inr ⟨j, hj, ho, inRange_self (by decide)⟩)⟩⟩
  · rw [e]
    exact inRange_self (show 0 < poolBytes by decide)
  · rw [e]
    exact inRange_self (show 0 < workerBytes * T from Nat.mul_pos (by decide) (by omega))
  · exact Nat.mul_pos (by decide) (by omega)
  · rw [e]
    exact inRange_parker (inRange_self (show 0 < 4 by decide))

omit [Kraken.Labels] in
/-- **`LinesOffPool` at the pool's setup** (`PoolInitSpec`), from `σ` in `d` to the memory `d'` it
leaves: the pool's memory was the runtime's or unmapped, every line of a byte or more a block live
before (the dispatcher's kept, the workers' new ones empty, `WorkersFresh`), and live blocks hold
none of the runtime's bytes and are mapped (`LiveApart`). -/
theorem LinesOffPool.of_init (hT : 2 ≤ T) (hla : LiveApart σ d)
    (hfresh : ∀ q, PoolMem p wp T d' q → σ.own q ∨ (d.get? q).isNone)
    (hlive : ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) : LinesOffPool p wp T lines d' :=
  LinesOffPool.of_apart hT fun i hi hpos q hq hpm ↦ by
    have hb := hlive i hi hpos
    have hi' : (q - (lineBlock (lines i)).1).toNat < (lineBlock (lines i)).2 := hq
    rcases hfresh q hpm with ho | hn
    · have := hla.1 _ hb _ hi'
      rw [eq_add_off] at this
      exact this ho
    · have hm := (hla.2.2 _ hb).1 _ hi'
      rw [eq_add_off, Option.isNone_iff_eq_none.mp hn] at hm
      cases hm

/-- **`LinesOffPool` across a dispatch** from `d` to `d'`, the pool ready in `d`: every byte of the new
lines `lines'` was `RtMem` (`RtStep`), and the pool's memory none of it (`poolOff_of_ready`); the
workers' array kept. -/
theorem LinesOffPool.of_rtStep {cell it : BitVec 64} {sc : Scratches} {lines' : Nat → BitVec 64 × Nat}
    (hT : 2 ≤ T) (hla : LiveApart σ d) (h : PoolReady σ T p wp cell sc d) (hlv : OffLive σ T it cell sc.tbs sc.off)
    (hlp : LinesOffPool p wp T sc.lines d)
    (hnew : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ T sc.lines d q)
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) : LinesOffPool p wp T lines' d' :=
  LinesOffPool.of_apart hT fun i hi _ q hq hpm ↦ by
    have hpm0 := (poolMem_congr harr q).mp hpm
    have hoff := poolOff_of_ready hla h hlv hlp q hpm0
    rcases hnew i hi q hq with ho | hn | ⟨k, hk, hl⟩
    · exact hoff.1 ho
    · have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hpm0
      rw [Option.isNone_iff_eq_none.mp hn] at hm
      cases hm
    · exact hoff.2.2 k hk (.inr hl)

omit [Kraken.Labels] in
/-- **`LinesOffPool` across a step that keeps the lines and the workers' array** (an allocation, a
call that does not dispatch). -/
theorem LinesOffPool.of_agree (h : LinesOffPool p wp T lines d)
    (harr : ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) : LinesOffPool p wp T lines d' := by
  intro i hi hpos
  obtain ⟨h1, h2, h3⟩ := h i hi hpos
  refine ⟨h1, h2, fun j hj ho ↦ ?_⟩
  rw [threadOf_congr hj harr]
  exact h3 j hj (once_congr hj (fun q hq ↦ (harr q hq).symm) ho)

end

end

end ProverX64V3Clmul.Runtime
