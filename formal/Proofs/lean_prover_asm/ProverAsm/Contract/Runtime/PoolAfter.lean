module

public import ProverAsm.Runtime.PoolFresh
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Contract.Runtime.PoolSetup

/-!
# A call that dispatches, the pool set up or not

Inside `Layout::build` a dispatch may find `POOL` not set up with two threads or more, and then sets it up itself if it
has two tasks (`PoolState`: `T` threads, `Tv` workers that exist). A contract of such a call states its memory by the
workers that exist: with `Tv` for `T` its clauses on the pool's memory and the scratches are those of a ready pool where
the pool is ready (`Tv = T`), and name the dispatcher's scratch and no pool memory where it is not (`Tv = 1`).

- `PoolSlotApart`: what such a call needs besides where the pool is not set up: the statics that the setup writes, apart
  from what the call and its caller use.
- `PoolAfter`: the pool after the call, `n` tasks at its one dispatch: the same one where it was ready; ready where the
  call dispatched on two threads or more; still not set up where it ran in place.
- `DispatchAfter`: the runtime and the pool (`DispatchRtAfter`) and memory after the call, `DispatchPostAt` for both
  states. Where the pool was ready it is `DispatchPostAt` (`DispatchRtAfter.of_ready`, `DispatchAfter.ready`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **The statics that `POOL`'s setup writes apart from a call's memory** (`PoolWrites` with two threads or more: `POOL`'s 16
bytes and std's `spawnStatics`): off its `S` bytes of stack and its return address, none of the
runtime's, of `TOPOLOGY`'s, of `GLOBAL_PANIC_COUNT`'s, of the dispatcher's `WORKER_ID` at `cell` and scratch, or among
the bytes `X` that the call reads or writes. The setup writes all 16; a dispatch on a ready pool reads the first 12 and
writes none. -/
def PoolSlotApart (σ : RtState) (S : Nat) (cell : BitVec 64) (sc : Scratches) (X : BitVec 64 → Prop)
    (m : MachineData) : Prop :=
  ∀ q, PoolWrites (sc.tbs 0) 2 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧
    ¬ InRange (addrOf topologyLabel) topoBytes q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
    ¬ InRange cell 8 q ∧ ¬ InRegions (sc.regions 1) q ∧ ¬ X q

/-- **The pool after a call with one dispatch of `n` tasks**, from `Tv` workers to `Tv'`: one a dispatch may find, the
dispatcher's block and `SCRATCH`'s offset the same; where the pool was ready, the same pool and workers' blocks; set up
where the call had two threads and two tasks or more; not set up still where it had fewer than two tasks. -/
def PoolAfter (σ' : RtState) (T Tv Tv' n : Nat) (pool wp pool' wp' cell : BitVec 64) (sc sc' : Scratches)
    (d' : DataMem) : Prop :=
  PoolState σ' T Tv' pool' wp' cell sc' d' ∧ sc'.tbs 0 = sc.tbs 0 ∧ sc'.off = sc.off ∧
    (Tv = T → Tv' = T ∧ pool' = pool ∧ wp' = wp ∧ sc'.tbs = sc.tbs) ∧ (2 ≤ T → 2 ≤ n → Tv' = T) ∧
    (Tv = 1 → n < 2 → Tv' = 1)

/-- **The runtime and the pool after a call with one dispatch of `n` tasks**, the pool set up or not at the entry
(`DispatchRt`), the blocks `tk` freed on the way: the runtime at `σ'` (`RtAt`), every live block but the scratches' old
lines and `tk` still live, the pool (`PoolAfter`), no pool memory that was not the pool's before or in a worker's
record or, where the call set the pool up, the runtime's, unmapped or in `tk`, as the new workers' cells, words and
records; the scratches' lines, the new live blocks
and what the runtime owns as after a dispatch; the threads the same unless the call set the pool up. -/
def DispatchRtAfter (rt : Runtime) (σ σ' : RtState) (T Tv Tv' n : Nat) (pool wp pool' wp' cell : BitVec 64)
    (sc sc' : Scratches) (tk : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  PoolAfter σ' T Tv Tv' n pool wp pool' wp' cell sc sc' m'.dmem ∧ RtAt rt σ' m'.dmem ∧
    (∀ b ∈ σ.live, b ∉ sc.blocks Tv → b ∉ tk → b ∈ σ'.live) ∧
    (∀ q, PoolMem pool' wp' Tv' m'.dmem q →
      (PoolMem pool wp Tv m.dmem q ∨ ∃ i, 0 < i ∧ i < Tv ∧ InRange (σ.thr i) threadBytes q) ∨
        (Tv ≠ T ∧ (σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions tk q))) ∧
    (∀ i < Tv', Tv ≤ i → ∀ q, InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q ∨ ThreadWord sc'.tbs i q ∨
        InRange (σ'.thr i) threadBytes q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions tk q) ∧
    (∀ i < Tv', ∀ p, InRange (lineBlock (sc'.lines i)).1 (lineBlock (sc'.lines i)).2 p →
      RtMem σ Tv sc.lines m.dmem p ∨ InRegions tk p) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ Tv sc.lines m.dmem p ∨ InRegions tk p) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (tk ++ sc.blocks Tv) p) ∧ (Tv' = Tv → SameThreads σ σ')

/-- **What such a call may write besides its arguments**: what code that dispatches may write (`DispatchMem`), but the
blocks handed out and kept where the pool was not set up in the call (`DispatchPostAt`'s `NewLive`); where it was,
those too, the pool being among them, and the statics that the setup writes (`PoolWrites`). -/
def DispatchAfterMem (S : Nat) (σ σ' : RtState) (Tv Tv' : Nat) (pool wp : BitVec 64) (sc sc' : Scratches)
    (m : MachineData) (p : BitVec 64) : Prop :=
  (DispatchMem S σ pool wp Tv sc m p ∧ (Tv' = Tv → ¬ NewLive σ σ' Tv sc.lines sc'.lines p)) ∨
    (Tv' ≠ Tv ∧ PoolWrites (sc.tbs 0) 2 p)

/-- **The return of a call with one dispatch of `n` tasks**, the pool set up or not at the entry (`DispatchPostAt`),
its memory stated against `d`: the runtime and the pool (`DispatchRtAfter`), the registers (`Saved`), the direction
flag clear, no block freed, and memory `d` up to `DispatchAfterMem` and `W`. -/
def DispatchAfter (rt : Runtime) (S : Nat) (σ σ' : RtState) (T Tv Tv' n : Nat) (pool wp pool' wp' cell : BitVec 64)
    (sc sc' : Scratches) (W : BitVec 64 → Prop) (d : DataMem) (m m' : MachineData) : Prop :=
  DispatchRtAfter rt σ σ' T Tv Tv' n pool wp pool' wp' cell sc sc' [] m m' ∧ Saved m m' ∧ m'.df = false ∧
    SameOutside d m'.dmem (fun p ↦ DispatchAfterMem S σ σ' Tv Tv' pool wp sc sc' m p ∨ W p)

end

public section

variable [Kraken.Labels] {σ σ' : RtState} {T Tv Tv' n : Nat} {pool wp pool' wp' cell : BitVec 64}
  {sc sc' : Scratches} {d d' : DataMem}

/-! ## What both states of the pool give -/

namespace PoolState

/-- A ready pool is one a call may find. -/
theorem of_ready (h : PoolReady σ T pool wp cell sc d) : PoolState σ T T pool wp cell sc d := .inl ⟨rfl, h⟩

/-- **Every thread has its worker: the pool is ready.** -/
theorem ready (h : PoolState σ T Tv pool wp cell sc d) (hT : Tv = T) : PoolReady σ T pool wp cell sc d := by
  rcases h with ⟨-, h⟩ | ⟨h1, h2, -⟩
  · exact h
  · omega

/-- **Fewer workers than threads: the pool is not set up**, and the dispatcher is the one worker. -/
theorem fresh (h : PoolState σ T Tv pool wp cell sc d) (hT : Tv ≠ T) :
    Tv = 1 ∧ 2 ≤ T ∧ T < 2 ^ 64 ∧ PoolFresh σ cell sc d := by
  rcases h with ⟨h1, -⟩ | ⟨h1, h2, h3, -, h4⟩
  · exact absurd h1 hT
  · exact ⟨h1, h2, h3, h4⟩

/-- **The facts both states give**, by the workers that exist: `TOPOLOGY`'s threads, the pool with two workers or more,
the dispatcher's `WORKER_ID`, the scratches, `POOL`'s first 12 bytes data memory, no thread panicked. -/
theorem facts (h : PoolState σ T Tv pool wp cell sc d) :
    TopologyAt T d ∧ (2 ≤ Tv → PoolPre pool wp Tv (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ d) ∧
      (∃ w0, WordAt d cell 8 w0 ∧ w0 < Tv) ∧ TlsScratch σ Tv sc.tbs sc.off sc.lines d ∧
      Mapped d (addrOf poolLabel) poolStaticBytes ∧ NoPanic d ∧ CellsGot Tv sc.tbs sc.off := by
  rcases h with ⟨rfl, ⟨ht, hp, hw, htls, -, -, -, hm, hn⟩, hg⟩ | ⟨rfl, -, -, ht, -, hn, hm, -, -, -, -, hw, htls, hg⟩
  · have h0 : 0 < Tv := by
      obtain ⟨_, _, -, -, -, -, h1⟩ := id ht
      exact h1
    exact ⟨ht, hp, ⟨0, hw, h0⟩, htls, hm, hn, hg.1⟩
  · exact ⟨ht, fun h2 ↦ absurd h2 (by decide), ⟨0, hw, Nat.one_pos⟩, htls,
      fun i hi ↦ hm i (Nat.lt_of_lt_of_le hi (by decide)), hn, hg⟩

/-- **The bytes a dispatch reads are data memory** in both states. -/
theorem reads_mapped (h : PoolState σ T Tv pool wp cell sc d) {q : BitVec 64}
    (hq : PoolReads pool wp Tv cell sc.tbs sc.off d q) : (d.get? q).isSome := by
  obtain ⟨htopo, hp, ⟨w0, hw0, -⟩, htls, hpm, hnp, -⟩ := h.facts
  have hm : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → InRange a n q → (d.get? q).isSome := fun hm hin ↦ by
    have := hm _ hin
    rwa [eq_add_off] at this
  rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
  · exact (hp h.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q h
  · exact hm (ProverX64V3Clmul.Runtime.TopologyAt.mapped htopo) h
  · exact hm hpm h
  · exact hm hw0.1 h
  · exact hm hnp.1 h
  · exact hm (htls i hi).1.2.2.2.2.2.2.2.2.1 h

end PoolState

/-- **`T` threads of a ready pool fit a word**: with two or more, their workers' array does not wrap around. -/
theorem PoolPre.threads_lt {it : BitVec 64} (h : PoolPre pool wp T it cell σ d) : T < 2 ^ 64 := by
  have hn := h.pool.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap workerBytes at hn
  omega

/-! ## A pool ready at the entry: `DispatchPostAt` -/

variable {rt : Runtime} {S : Nat} {W : BitVec 64 → Prop} {m m' : MachineData}

/-- **The runtime and the pool after a dispatch on a ready pool**, `DispatchRt`'s, are `DispatchRtAfter`'s. -/
theorem DispatchRtAfter.of_ready {lines' : Nat → BitVec 64 × Nat} {tk : List (BitVec 64 × Nat)}
    (h : DispatchRt rt σ σ' pool wp cell T sc tk lines' m m') :
    DispatchRtAfter rt σ σ' T T T n pool wp pool wp cell sc { sc with lines := lines' } tk m m' := by
  obtain ⟨hrt, hlive, hready, hpm, hline, hnew, hown, hthr⟩ := h
  exact ⟨⟨.of_ready hready, rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun h _ ↦ h⟩, hrt, hlive,
    fun q hq ↦ .inl (hpm q hq), fun i hi hi' ↦ absurd hi (by omega), hline, hnew, hown, fun _ ↦ hthr⟩

/-- **A pool ready at the entry**: the runtime and the pool after the call are `DispatchRt`'s, on the same pool. -/
theorem DispatchRtAfter.ready {tk : List (BitVec 64 × Nat)}
    (h : DispatchRtAfter rt σ σ' T T Tv' n pool wp pool' wp' cell sc sc' tk m m') :
    Tv' = T ∧ pool' = pool ∧ wp' = wp ∧ sc' = { sc with lines := sc'.lines } ∧
      DispatchRt rt σ σ' pool wp cell T sc tk sc'.lines m m' := by
  obtain ⟨⟨hst, -, hoff, hsame, -, -⟩, hrt, hlive, hpm, -, hline, hnew, hown, hthr⟩ := h
  obtain ⟨rfl, rfl, rfl, htbs⟩ := hsame rfl
  have he : sc' = { sc with lines := sc'.lines } := by
    obtain ⟨tbs, off, lines⟩ := sc'
    simp only at hoff htbs
    subst hoff htbs
    rfl
  refine ⟨rfl, rfl, rfl, he, hrt, hlive, ?_, fun q hq ↦ (hpm q hq).resolve_right fun h ↦ h.1 rfl, hline, hnew, hown, hthr rfl⟩
  rw [← he]
  exact hst.ready rfl

/-- **A pool ready at the entry**: the return is `DispatchPostAt`'s, on the same pool. -/
theorem DispatchAfter.ready (h : DispatchAfter rt S σ σ' T T Tv' n pool wp pool' wp' cell sc sc' W d m m') :
    Tv' = T ∧ pool' = pool ∧ wp' = wp ∧ sc' = { sc with lines := sc'.lines } ∧
      DispatchPostAt rt S σ σ' pool wp cell T sc W d sc'.lines m m' := by
  obtain ⟨hr, hsv, hdf, hso⟩ := h
  obtain ⟨rfl, h2, h3, h4, hrt⟩ := hr.ready
  refine ⟨rfl, h2, h3, h4, hrt, hsv, hdf, fun p hp ↦ hso p fun hx ↦ hp ?_⟩
  rcases hx with (hx | hx) | hx
  · exact .inl ⟨hx.1, hx.2 rfl⟩
  · exact absurd rfl hx.1
  · exact .inr hx

end

#guard_axioms PoolState.facts
#guard_axioms PoolState.reads_mapped
#guard_axioms PoolPre.threads_lt
#guard_axioms DispatchRtAfter.of_ready
#guard_axioms DispatchRtAfter.ready
#guard_axioms DispatchAfter.ready

end ProverAsm.Runtime
