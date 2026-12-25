module

public import ProverX64V3Clmul.Runtime.PoolSiteSlots

/-!
# The threads' stacks in no live heap block

A claim's code (the segment worker through the shim, `Execute/SegRun/Worker/Site.lean`'s `StackPre.shim`)
needs its stack off every live heap block at the claim's entry: `StackOffLive σ (rspOf mj - Sj) (Sj + 8)`,
the `hsl` that `JobPre` does not give. This module carries "every thread's stack in no live block, mapped and
none of the runtime's" along a run as an invariant about the ACTUAL runtime state (`StacksOff`, built on
`OffLiveOn`, `PoolSiteSlots`), and turns it into `StackOffLive` at a point of that run (`hsl_of_offLiveOn`).

**It does not produce `hsl` at the trampoline's contract.** `JobSpecIn` (and `JobSpec`, `JobSpecInLive`)
quantifies every runtime state `σ` that meets `JobPre`, and `DrainSpecRaceFree` consumes the job's proof for
every such `σ`: a proof of the job's contract must handle a `σ` with a live block on the claim's stack, and
nothing `drain`'s caller knows about the actual `σ` reaches it. The invariant here serves code that runs at
a known state of the run (a call that is not a pool claim, the inline worker); for the pool's claims, the
trampoline's contract itself would have to state it.

- `OffLiveOn.of_stackOffLive`, `stackOffLive_of_offLiveOn`: `StackOffLive` and `OffLiveOn` of the range
  agree for a range that does not wrap around and holds a byte, the live blocks apart (`LiveApart`).
- The steps: `OffLiveOn` reads only the live set, so the stack's own pushes and every write that keeps the
  runtime's state keep it; the runtime's steps are `OffLiveOn.of_new` (any step whose new blocks are
  `FromRt`), `of_sub`, `of_rtStep`, `of_handed`, `of_allocated`, `of_regrown`. Each takes the stack's bytes
  mapped and none of the runtime's at the step. `StacksOff` carries that too, across every step, any
  thread's: mapped memory stays mapped (`Kept`) and the runtime gains only what it owned, unmapped bytes or
  the step's `G` (`RtPost`'s ownership clause, `RtStep`'s with the old scratch lines as `G`), none of the
  stack's (`StacksOff.of_step`, `of_rtPost`, `of_rtStep`).
- The dispatcher's stack: `drain` runs on the caller's stack, whose `StackOffLive` the caller holds
  (`segments::run`'s `Sofar.stackLive`); `OffLiveOn.of_stackOffLive` turns it into the invariant, which the
  dispatch's steps keep.
- The workers' stacks: `OffLiveOn.of_init_stacks`, at the pool's setup, from the dispatcher's stack across
  the setup (its new blocks `FromRt`: `OffLive.of_init`'s named premise `hnew`, its first half) and the
  workers' stack extents `W` off the live blocks after it (`hws`). **`hws` is a named local premise**: no
  contract names a worker thread's stack (`PoolInitSpec`'s `WorkersFresh` names only the `SCRATCH` cells).
  Its producer is the machine proof of the pool's setup (the threads' stacks are `pthread_create`'s mapped
  areas, never heap blocks); no statement is changed.
- `hsl_of_offLiveOn`: at a point `mj` of the run with `Sj` bytes of stack, the stack within the bytes the
  invariant covers, `StackOffLive` of that stack.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {σ σ' : RtState} {P Q : BitVec 64 → Prop} {d : DataMem}

omit [Kraken.Labels] in
/-- `OffLiveOn` of fewer bytes. -/
theorem OffLiveOn.mono (h : OffLiveOn σ P) (hPQ : ∀ q, Q q → P q) : OffLiveOn σ Q :=
  fun q hq ↦ h q (hPQ q hq)

omit [Kraken.Labels] in
/-- `OffLiveOn` of the bytes of either. -/
theorem OffLiveOn.union (hP : OffLiveOn σ P) (hQ : OffLiveOn σ Q) : OffLiveOn σ (fun q ↦ P q ∨ Q q) := by
  rintro q (hq | hq)
  exacts [hP q hq, hQ q hq]

omit [Kraken.Labels] in
/-- **A range off the live blocks has none of its bytes in one.** -/
theorem OffLiveOn.of_stackOffLive {a : BitVec 64} {n : Nat} (hla : LiveApart σ d) (hnw : NoWrap a n)
    (h : StackOffLive σ a n) : OffLiveOn σ (InRange a n) :=
  fun _ hq b hb hqb ↦ not_both_of_apart (h b hb) (hla.2.2 b hb).2.1 hnw hqb hq

omit [Kraken.Labels] in
/-- **A range none of whose bytes is in a live block is off the live blocks**, for a range of a byte or
more that does not wrap around (each live block holds its first byte and does not wrap around). -/
theorem stackOffLive_of_offLiveOn {a : BitVec 64} {n : Nat} (hla : LiveApart σ d) (hnw : NoWrap a n)
    (hn : 0 < n) (h : OffLiveOn σ (InRange a n)) : StackOffLive σ a n := by
  intro b hb
  have hbnw : NoWrap b.1 b.2 := (hla.2.2 b hb).2.1
  have hbpos : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
  unfold Apart
  by_cases h1 : b.1.toNat + b.2 ≤ a.toNat
  · exact .inl h1
  by_cases h2 : a.toNat + n ≤ b.1.toNat
  · exact .inr h2
  exfalso
  by_cases hle : a.toNat ≤ b.1.toNat
  · exact h b.1 ((inRange_iff hnw).mpr ⟨hle, by omega⟩) b hb (inRange_self hbpos)
  · exact h a (inRange_self hn) b hb ((inRange_iff hbnw).mpr ⟨by omega, by omega⟩)

omit [Kraken.Labels] in
/-- The `S` bytes below RSP and the return address do not wrap around. -/
theorem stack_noWrap {m : MachineData} {S : Nat} (hs : StackOk m S) :
    NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
  have h1 : S ≤ (rspOf m).toNat := hs.1
  have h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hs.2.1
  have hS : S < 2 ^ 64 := Nat.lt_of_le_of_lt h1 (rspOf m).isLt
  have e0 : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
  have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e0]; exact h1), e0]
  unfold NoWrap
  rw [e]
  generalize (rspOf m).toNat = r at h1 h2 ⊢
  generalize (2 : Nat) ^ 64 = N at h2 ⊢
  omega

omit [Kraken.Labels] in
/-- **A stack off the live blocks**, at a point `mj` of a run with `Sj` bytes of stack below RSP, from the
invariant `OffLiveOn σ P` on the actual runtime state `σ`, on bytes `P` that hold that stack (the
dispatcher's or a worker's extent). Not a producer of `StackPre.shim`'s `hsl` at the trampoline's contract,
which quantifies every `σ` meeting `JobPre` (see the module's docstring). -/
theorem hsl_of_offLiveOn {mj : MachineData} {Sj : Nat} (hla : LiveApart σ mj.dmem) (hs : StackOk mj Sj)
    (h : OffLiveOn σ P) (hin : ∀ q, InRange (rspOf mj - BitVec.ofNat 64 Sj) (Sj + 8) q → P q) :
    StackOffLive σ (rspOf mj - BitVec.ofNat 64 Sj) (Sj + 8) :=
  stackOffLive_of_offLiveOn hla (stack_noWrap hs) (by omega) (h.mono hin)

omit [Kraken.Labels] in
/-- **The threads' stacks off the live blocks after the pool's setup**, from `σ` in `d` to `σ'`: the
dispatcher's stack bytes `D` off the live blocks before it, mapped and none of the runtime's; every block new
after it `FromRt` (`OffLive.of_init`'s named premise `hnew`, its first half); and the workers' stack extents
`W` off the live blocks after it (`hws`: a named local premise, produced by the machine proof of the pool's
setup, which creates the worker threads and their stacks). -/
theorem OffLiveOn.of_init_stacks {D W : BitVec 64 → Prop} (hD : OffLiveOn σ D)
    (hfix : ∀ q, D q → (d.get? q).isSome ∧ ¬ σ.own q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → FromRt σ d q)
    (hws : OffLiveOn σ' W) : OffLiveOn σ' (fun q ↦ D q ∨ W q) :=
  (hD.of_new hfix hnew).union hws

/-! ## The stacks mapped and none of the runtime's, along the run -/

/-- **The stack bytes `P` held apart from the runtime**, at the runtime state `σ` and memory `d`: in no live
block (`OffLiveOn`), mapped and none of the runtime's. -/
def StacksOff (σ : RtState) (d : DataMem) (P : BitVec 64 → Prop) : Prop :=
  OffLiveOn σ P ∧ ∀ q, P q → (d.get? q).isSome ∧ ¬ σ.own q

omit [Kraken.Labels] in
/-- **`StacksOff` across any step** from `σ`, `d` to `σ'`, `d'`, of any thread: the bytes in no live block
after it (an `OffLiveOn` step lemma), mapped memory kept, and the runtime owning after it only what it owned,
unmapped bytes or the step's `G`, which holds none of the stack's bytes. -/
theorem StacksOff.of_step {d' : DataMem} (h : StacksOff σ d P) (hlv : OffLiveOn σ' P) (hk : Kept d d')
    {G : BitVec 64 → Prop} (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ G q)
    (hG : ∀ q, P q → ¬ G q) : StacksOff σ' d' P := by
  refine ⟨hlv, fun q hq ↦ ⟨hk q (h.2 q hq).1, fun ho ↦ ?_⟩⟩
  rcases hown q ho with h1 | h1 | h1
  · exact (h.2 q hq).2 h1
  · have hs := (h.2 q hq).1
    rw [Option.isNone_iff_eq_none.mp h1] at hs
    cases hs
  · exact hG q hq h1

/-- **`StacksOff` across a runtime call** (`RtPost`, the caller giving `G`, none of the stack's bytes), the
bytes in no live block after it (`OffLiveOn.of_allocated`, `of_handed`, `of_regrown`, `of_sub`). -/
theorem StacksOff.of_rtPost {rt : Runtime} {S : Nat} {G : BitVec 64 → Prop} {m m' : MachineData}
    (h : StacksOff σ m.dmem P) (hlv : OffLiveOn σ' P) (hp : RtPost rt S σ σ' G m m')
    (hk : Kept m.dmem m'.dmem) (hG : ∀ q, P q → ¬ G q) : StacksOff σ' m'.dmem P :=
  h.of_step hlv hk hp.2.2.2.2.1 hG

/-- **`StacksOff` across a dispatch** (`RtStep`, from `m`, the scratches holding `lines`): its new blocks are
`FromRt`, and the runtime gains only what it owned, unmapped bytes or old scratch lines, which are live
blocks and so hold none of the stack's bytes. -/
theorem StacksOff.of_rtStep {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : StacksOff σ m.dmem P)
    (htls : TlsScratch σ T tbs off lines m.dmem) (hs : RtStep rt T tbs off σ lines σ' lines' m m')
    (hk : Kept m.dmem m'.dmem) : StacksOff σ' m'.dmem P :=
  h.of_step (h.1.of_rtStep htls h.2 hs) hk
    (G := fun q ↦ ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) hs.2.2.2.2.1
    fun q hq hg ↦ by
      obtain ⟨i, hi, hl⟩ := hg
      exact not_line_of_offLive htls (h.1 q hq) hi hl

end

end

end ProverX64V3Clmul.Runtime
