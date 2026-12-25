module

public import ProverAsm.Commit.X64.Keep.MerkleLater
public import ProverAsm.Commit.X64.Keep.SinkSets

/-!
# The Merkle sink's `SinkCodeStepsIn`, from its segments

A window (`SinkWin`) of the Merkle sink's job: the sink, the builder's addresses, the model's machine with the flags at
`a`, and `wt` blocks of `2^b` rows from task `first0`. Its realization has: the representation `sinkRep`; the block of
task `first0 + i` cut in 66 segments (`mSegs`); the sets `merkleRd` and `merkleWr`; the atomic words `merkleL` and the
`OnceLock`'s words `merkleO`; and the boundaries `SinkWin.At`:

- at every boundary, the claim and block, the builder's address in the closure's environment, the call's stack off
  `Arena`, the call's precondition at the memory there (`CallAtM`), memory representing the model, and the claim holding
  no later task;
- at boundary `0`, the entry, the block's task not held and the block ready (`BlockReady`), and what the call needs of
  the entry `m0` itself (`Entry`); at `1` to `66`, a machine
  predicate `Case`.

`SinkWin.realize` proves every clause of `SinkCodeStepsIn` from `SinkWin.Ok` (the window's layout and arithmetic),
`Segs` (the segments `1` to `65`, their boundaries kept by the other claims' steps, the return, and `excl`), and two
named premises:

- `Seg0`: the first segment, from the entry to right after the claim's `xchgb`;
- `StackOffArena`: a sink call's stack is off `Arena`. `SinkCodeSteps.start` does not say it today
  (`sinkCodeSteps_stack_conflict`, `Keep/SinkConflict.lean`): the premise stands for the clause that a pending change of
  the statement adds to `start`. In a run it holds: the stack is mapped before the runtime hands out `Arena`'s bytes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
  ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

/-- **A window of the Merkle sink's job**: `transform`'s arguments `aT` on `T` workers, the sink with `S` bytes of
stack, the job's bytes `J`, the builder at `p` with nodes at `np`, slices at `units` and counters at `uptr`, the model's
machine `cx` with the flags at `a`, and the window's `wt` blocks from task `first0`, of rows `blk`. -/
structure SinkWin where
  rt : Runtime
  S : Nat
  T : Nat
  sink : Sink
  J : BitVec 64 → Prop
  cx : Ctx
  p : BitVec 64
  np : BitVec 64
  units : BitVec 64
  uptr : Nat → BitVec 64
  N : Nat
  cut : Nat
  lh : LeafHasher
  tabs : List (BitVec 64 × List UInt8)
  Arena : BitVec 64 → Prop
  Free : BitVec 64 → Prop
  a : BitVec 64
  eff : Nat → List K → DataMem → DataMem
  aT : TransformArgs
  first0 : Nat
  wt : Nat
  blk : Nat → List K

namespace SinkWin

/-- The model's states: memory, and each claim's place of each task. -/
abbrev St := DataMem × (Claim → MLoc)

/-- The window's heap: the flags' block once allocated. -/
abbrev H (W : SinkWin) : DataMem → List (BitVec 64 × Nat) := merkleHeap W.p

/-- The Merkle sink's job. -/
abbrev job (W : SinkWin) : SinkJob :=
  merkleJob W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free W.eff
    (MerklePre W.cx W.p W.np W.uptr W.N W.cut W.Arena W.Free W.wt W.blk)

/-- The rows of the block from row `f`. -/
abbrev blkR (W : SinkWin) : Nat → List K := blockRows W.aT.N W.aT.start W.aT.numNtts W.cx.sh.b W.aT.lane

/-- Block `i`'s first row. -/
abbrev row (W : SinkWin) (i : Nat) : Nat := W.aT.firstRow + i * 2 ^ W.cx.sh.b

/-- The job's bytes that a call may write: the `OnceLock`'s words, and the builder's nodes and counters. -/
abbrev Wj (W : SinkWin) (q : BitVec 64) : Prop := HdrW W.p q ∨ InBuilder W.np W.uptr W.N W.cut q

/-- The model's step of a claim on a task. -/
noncomputable abbrev step (W : SinkWin) : Claim → Nat → DataMem × MLoc → DataMem × MLoc :=
  cstep W.cx W.p W.np W.uptr W.N W.cut W.Arena (fun _ ↦ W.a)

/-- Memory represents the model's state. -/
abbrev Rep (W : SinkWin) : DataMem → St → Prop :=
  sinkRep W.cx W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free W.first0 W.wt W.J W.H

/-- What the call for block `i` of claim `c` reads from boundary `b`. -/
abbrev Rd [Kraken.Labels] (W : SinkWin) (c : Claim) (i : Nat) (m0 : MachineData) (b : Nat) (s : St) :
    BitVec 64 → Prop :=
  merkleRd W.S W.p W.np W.units W.N W.cut W.tabs (W.blkR (W.row i)).length m0 b (s.2 c (W.first0 + i))

/-- What the call for block `i` of claim `c` writes from boundary `b`. -/
abbrev Wr (W : SinkWin) (c : Claim) (i : Nat) (m0 : MachineData) (b : Nat) (s : St) : BitVec 64 → Prop :=
  merkleWr W.S W.p W.np W.N W.cut m0 b (s.2 c (W.first0 + i))

/-- The model's state after the segment `b` of block `i`'s steps. -/
noncomputable abbrev next (W : SinkWin) (c : Claim) (i b : Nat) (s : St) : St :=
  runSteps (((mSegs W.step W.first0 c i).getD b []).map (liftStep c)) s

/-- **The window's layout and arithmetic**: the builder's memory laid out apart, all of it the job's bytes, which are
off `Arena`; the model's flags in `Arena`; the leaves' and the window's sizes; the closure's environment holds the
builder's address. -/
structure Ok (W : SinkWin) : Prop where
  layout : Layout W.p W.np W.uptr W.N W.cut W.Arena W.Free
  free : ∀ q, InBuilder W.np W.uptr W.N W.cut q → ¬ W.Free q
  own : ∀ q, InRange W.p mbBytes q ∨ MerkleOwn W.p W.np W.units W.uptr W.N W.cut W.tabs q → W.J q
  hdrW : ∀ q, HdrW W.p q → W.J q
  hdr : ∀ q, Hdr W.p q → W.J q
  read : ∀ q, MerkleRead W.p W.units W.N W.tabs q → W.J q
  arena : ∀ q, W.J q → ¬ W.Arena q
  place : NoWrap W.a W.cx.G0 ∧ ∀ i < W.cx.G0, W.Arena (W.a + BitVec.ofNat 64 i)
  leaves : W.N = 2 ^ W.cx.sh.h
  first : W.aT.firstRow = W.first0 * 2 ^ W.cx.sh.b
  window : W.aT.windowRows / 2 ^ W.cx.sh.b = W.wt
  pos : 0 < W.wt
  dvd : W.wt ∣ W.first0
  env : ∀ M s, W.Rep M s → word M W.sink.data = W.p

/-- A builder's byte is the job's. -/
theorem Ok.builder {W : SinkWin} (h : W.Ok) {q : BitVec 64} (hq : InBuilder W.np W.uptr W.N W.cut q) : W.J q :=
  h.own q (.inr (.inr (.inr (.inr (.inl hq)))))

/-- What a call may write is the job's. -/
theorem Ok.writes {W : SinkWin} (h : W.Ok) {q : BitVec 64} (hq : W.Wj q) : W.J q := hq.elim (h.hdrW q) h.builder

/-- The heap reads the builder's header alone. -/
theorem heap_hdr (W : SinkWin) (d d' : DataMem) (h : ∀ q, Hdr W.p q → d'.get? q = d.get? q) : W.H d' = W.H d := by
  have e : ∀ o n, o + n ≤ mbBytes → wordOf d' (W.p + BitVec.ofNat 64 o) n = wordOf d (W.p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ h _ ⟨o + i, by omega, add_ofNat_add _ _ _⟩
  simp only [H, merkleHeap, flagsPtr, flagsLen]
  rw [e mbOnce 4 (by decide), e mbFlagsPtr 8 (by decide), e mbFlagsLen 8 (by decide)]

section
variable [Kraken.Labels]

/-- The call's precondition for block `i` at memory `M`, the runtime at `σ₀`. -/
abbrev CallAt (W : SinkWin) (i : Nat) (m0 : MachineData) (σ₀ : RtState) (M : DataMem) : Prop :=
  CallAtM W.rt W.S W.sink W.job W.J W.H (W.row i) (W.blkR (W.row i)) m0 σ₀ M

/-- **What holds at every boundary** of the call for block `i` of claim `c`, entered at `m0`. -/
def Common (W : SinkWin) (c : Claim) (i : Nat) (m0 : MachineData) (st : MachineState) (s : St) : Prop :=
  (ClaimOf W.T W.wt c ∧ c.start ≤ i ∧ i < c.stop) ∧ word m0.dmem (reg m0 .rdi) = W.p ∧
    (∀ q, scratchRet m0 W.S q → ¬ W.Arena q) ∧ (∃ σ₀, W.CallAt i m0 σ₀ st.data.dmem) ∧ W.Rep st.data.dmem s ∧
    ∀ t, W.first0 + i < t → s.2 c t = none

/-- The bytes of memory that no other claim's step changes while a call waits at its entry, and that the call reads back
later: its stack and return address, the builder's header but its `OnceLock`, and `memcpy`'s GOT slot. -/
def EntryB (W : SinkWin) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 W.S q ∨ HdrRead W.p q ∨ InRange (gotAddr "memcpy") 8 q

/-- **The boundary `0`**: the machine at the sink's entry, the block's task not held and the block ready; at the entry
`m0` itself the call's precondition held and memory represented a state of the model, and `EntryB` is as there. -/
def Entry (W : SinkWin) (c : Claim) (i : Nat) (m0 : MachineData) (st : MachineState) (s : St) : Prop :=
  st = ⟨{ m0 with dmem := st.data.dmem }, W.sink.entry⟩ ∧ s.2 c (W.first0 + i) = none ∧
    BlockReady W.job W.cx.sh.b (W.row i) (W.blkR (W.row i)) s.1 ∧
    (∃ σ s₀, W.CallAt i m0 σ m0.dmem ∧ W.Rep m0.dmem s₀) ∧ Kept m0.dmem st.data.dmem ∧
    ∀ q, W.EntryB m0 q → st.data.dmem.get? q = m0.dmem.get? q

/-- **The boundary `b`** of the call for block `i` of claim `c`: at `0` the entry, after it `Case`. -/
def At (W : SinkWin) (Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop) (c : Claim) (i : Nat)
    (m0 : MachineData) (b : Nat) (st : MachineState) (s : St) : Prop :=
  W.Common c i m0 st s ∧ if b = 0 then W.Entry c i m0 st s else Case c i m0 b st s

/-- **The segment from boundary `b`**, the runtime at `σ₀` there: within the sets it reaches a stop, or a state one
atomic access before the next boundary, or the next boundary, with the runtime and memory as `RtLink` allows. -/
def SegOk (exe : Executable) (W : SinkWin) (Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop)
    (c : Claim) (i : Nat) (m0 : MachineData) (b : Nat) (st : MachineState) (s : St)
    (X : MachineState → Prop) : Prop :=
  Eventually (SegStepIn exe W.rt (W.Rd c i m0 b s) (W.Wr c i m0 b s))
    (fun st₁ ↦ AtStop st₁ ∨
      (b + 1 < 66 ∧ AtomicAt exe (merkleL W.p W.uptr W.N st₁.data.dmem) st₁ ∧
        step1 exe st₁ fun st₂ ↦ W.At Case c i m0 (b + 1) st₂ (W.next c i b s) ∧ X st₂) ∨
      (W.At Case c i m0 (b + 1) st₁ (W.next c i b s) ∧ X st₁)) st

/-- **The first segment** (a named premise): from the sink's entry to right after the claim's `xchgb`. -/
def Seg0 (exe : Executable) (W : SinkWin) (Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop) : Prop :=
  ∀ c i m0 st s σ₀, W.At Case c i m0 0 st s → W.CallAt i m0 σ₀ st.data.dmem →
    W.SegOk exe Case c i m0 0 st s fun st₂ ↦ ∃ σ₁, RtLink W.rt W.S W.J W.H m0 σ₀ σ₁ st.data.dmem st₂.data.dmem

/-- **A sink call's stack is off `Arena`** (a named premise: see the module doc). -/
def StackOffArena (W : SinkWin) : Prop :=
  ∀ i σ m0, SinkCallAt W.rt W.S W.sink W.J W.H σ (W.row i) (W.blkR (W.row i)) m0 → RtFresh W.job σ m0.dmem →
    ∀ q, scratchRet m0 W.S q → ¬ W.Arena q

/-- **The segments after the claim**, the boundaries `1` to `66` at `Case`: each segment writes only the call's stack
and the builder's nodes and counters (`seg`); another claim's step keeps a boundary (`stable`); at the last one the call
has returned (`done`); and two concurrent calls' sets meet no write of a job's byte but in the `OnceLock` (`excl`). -/
structure Segs (exe : Executable) (W : SinkWin) (Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop) :
    Prop where
  seg : ∀ c i m0 b st s, 1 ≤ b → b < 66 → W.At Case c i m0 b st s →
    W.SegOk exe Case c i m0 b st s fun st₂ ↦ Kept st.data.dmem st₂.data.dmem ∧
      SameOutside st.data.dmem st₂.data.dmem fun q ↦ scratchRet m0 W.S q ∨ InBuilder W.np W.uptr W.N W.cut q
  stable : ∀ c i m0 b st s s' M', 1 ≤ b → b ≤ 66 → W.At Case c i m0 b st s →
    W.Common c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' →
    OtherStep W.T W.wt (Ctx.mStepsL W.step W.first0) c s s' → Kept st.data.dmem M' →
    (∀ q, scratchRet m0 W.S q ∨ InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q →
      M'.get? q = st.data.dmem.get? q) →
    Case c i m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c i m0 st s, W.At Case c i m0 66 st s → CallRet W.rt W.H m0 st
  excl : ∀ c c' i i' m0 m0' b b' st st' s q, Concurrent c c' → b ≤ 66 → b' ≤ 66 → W.At Case c i m0 b st s →
    W.At Case c' i' m0' b' st' s → W.Wr c i m0 b s q → JobByte W.J W.H s.1 q → ¬ InWords (merkleO W.p) q →
    ¬ W.Rd c' i' m0' b' s q ∧ ¬ W.Wr c' i' m0' b' s q

end

/-! ## A segment that writes only the stack and the builder's nodes and counters -/

section
variable [Host] {W : SinkWin}

/-- **Such a segment is a `RtLink` that keeps the runtime's state**: no byte it writes is the runtime's, a GOT slot's or
the header's, so the heap is the same. -/
theorem Ok.link (h : W.Ok) {i : Nat} {m0 : MachineData} {σ₀ : RtState} {M M' : DataMem} (hc : W.CallAt i m0 σ₀ M)
    (hk : Kept M M')
    (hout : SameOutside M M' fun q ↦ scratchRet m0 W.S q ∨ InBuilder W.np W.uptr W.N W.cut q) :
    RtLink W.rt W.S W.J W.H m0 σ₀ σ₀ M M' := by
  obtain ⟨hcall, -⟩ := hc
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, hJo, hHl, hoff, -, -, hrJ, -, -⟩ := id hcall
  have hout : ∀ q, ¬ scratchRet m0 W.S q → ¬ InBuilder W.np W.uptr W.N W.cut q → M'.get? q = M.get? q :=
    fun q h1 h2 ↦ hout q fun h ↦ h.elim h1 h2
  have hrow : ∀ q, InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q → M'.get? q = M.get? q := fun q hq ↦ by
    obtain ⟨i', hi, rfl⟩ : ∃ i' < 8 * (W.blkR (W.row i)).length, q = reg m0 .rdx + BitVec.ofNat 64 i' :=
      ⟨_, hq, eq_add_of_inRange hq⟩
    exact hout _ (Absorb.off_not_scratch hrt hoff hq) fun hb ↦ hrJ i' hi (h.builder hb)
  have hown : ∀ q, σ₀.own q → M'.get? q = M.get? q := fun q hq ↦
    hout q (fun hs ↦ hrt.2.2.2.1 q hs hq) fun hb ↦ (hJo q (h.builder hb)).1 hq
  have hgot : GotSlots σ₀ M' := by
    refine gotSlots_same hrt.2.2.2.2.1 fun l hl i hi ↦ hout _ (hrt.2.2.2.2.2 l hl i hi) fun hb ↦ ?_
    exact (hJo _ (h.builder hb)).2 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  have hHeq : W.H M' = W.H M := W.heap_hdr M M' fun q hq ↦
    hout q (fun hs ↦ hsJ q hs (h.hdr q hq)) fun hb ↦ by
      obtain ⟨i, hi, rfl⟩ := hq; exact (h.layout.hdr i hi).1 hb
  have hc' := SinkCallAt.own (M' := M') hcall hk hrow hown hgot hHeq
  exact
    { rtAt := ⟨hc'.1.2.1, hc'.1.2.2.1, hc'.1.2.2.2.2.1⟩
      live := hc'.2.2.2.2.2.2.2.2.2.1
      kept := hk
      keeps := fun _ hb ↦ hb
      own := fun _ hq ↦ .inl hq
      born := fun _ hb hb' ↦ absurd hb hb'
      old := fun b hb ↦ .inl (by rwa [hHeq] at hb)
      mono := fun b hb ↦ by rwa [hHeq]
      same := fun q hq ↦ hout q (fun hs ↦ hq (.inr (.inl hs))) fun hb ↦ hq (.inl (h.builder hb)) }

omit [Host] in
/-- **Another claim's step keeps a block ready** that is none of its own. -/
theorem Ok.ready_other (h : W.Ok) {c : Claim} {i : Nat} (hc : ClaimOf W.T W.wt c) (h1 : c.start ≤ i) (h2 : i < c.stop)
    {s s' : St} (hQ : MQ W.cx W.p W.np W.units W.uptr W.N W.cut W.lh W.tabs W.Arena W.Free W.first0 W.wt s)
    (ho : OtherStep W.T W.wt (Ctx.mStepsL W.step W.first0) c s s')
    (hr : BlockReady W.job W.cx.sh.b (W.row i) (W.blkR (W.row i)) s.1) :
    BlockReady W.job W.cx.sh.b (W.row i) (W.blkR (W.row i)) s'.1 := by
  rcases ho with rfl | ⟨c', hc', hcc, f, hf, rfl⟩
  · exact hr
  obtain ⟨t, ht, rfl⟩ := mStepsL_mem hf
  obtain ⟨i', hi1, hi2, rfl⟩ := mem_claimBlocks ht
  have hlen : (W.blkR (W.row i)).length = 2 ^ W.cx.sh.b * W.aT.numNtts := by simp [blockRows]
  have hi : i + 1 ≤ W.wt := Nat.lt_of_lt_of_le h2 hc.2.1
  have hne : i ≠ i' := by have := hcc.2; omega
  have h' := ready_step_of_ne h.layout h.place h.leaves (eff := W.eff) (blk := W.blk) h.first h.pos h.dvd
    (c := ⟨i, i + 1, c.worker⟩) hi hc'.2.1 ht (fun k hk1 hk2 ↦ by dsimp only at hk1 hk2; omega) hQ
    fun k hk1 hk2 ↦ by
      obtain rfl : k = i := by dsimp only at hk1 hk2; omega
      exact ⟨hr.1, by have := hr.2.1; rwa [hlen] at this, hr.2.2⟩
  obtain ⟨r1, r2, r3⟩ := h' i (Nat.le_refl _) (Nat.lt_succ_self _)
  exact ⟨r1, by rw [hlen]; exact r2, r3⟩

variable {Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop} {exe : Executable}

/-- **A boundary moves with memory** across another claim's step, the call's precondition holding there. -/
theorem Ok.at_move (h : W.Ok) (hS : W.Segs exe Case) {c : Claim} {i : Nat} {m0 : MachineData} {b : Nat}
    (hb : b ≤ 66) {st : MachineState} {s s' : St} {M' : DataMem} {σ₁ : RtState} (hA : W.At Case c i m0 b st s)
    (ho : OtherStep W.T W.wt (Ctx.mStepsL W.step W.first0) c s s') (hR : W.Rep M' s') (hk : Kept st.data.dmem M')
    (hs : ∀ q, scratchRet m0 W.S q ∨ InRange (reg m0 .rdx) (8 * (W.blkR (W.row i)).length) q →
      M'.get? q = st.data.dmem.get? q) (hc : W.CallAt i m0 σ₁ M') :
    W.At Case c i m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc := otherStep_loc ho
  obtain ⟨hC, hB⟩ := id hA
  obtain ⟨⟨h1, h2, h3⟩, hp, hstk, hcall0, hR0, hl⟩ := hC
  have hC' : W.Common c i m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' :=
    ⟨⟨h1, h2, h3⟩, hp, hstk, ⟨σ₁, hc⟩, hR, by rw [hloc]; exact hl⟩
  refine ⟨hC', ?_⟩
  by_cases hb0 : b = 0
  · rw [ite_eq_left hb0] at hB ⊢
    obtain ⟨he, hn, hr, h0, hk0, hB⟩ := hB
    refine ⟨by rw [he], by rw [hloc]; exact hn, h.ready_other h1 h2 h3 hR0.1 ho hr, h0,
      fun q hq ↦ hk q (hk0 q hq), fun q hq ↦ Eq.trans ?_ (hB q hq)⟩
    rcases hq with hq | ⟨j, hj, hO, rfl⟩ | hq
    · exact hs q (.inl hq)
    · exact hdr_otherStep h.layout h.place.2 h.hdr hR0 hR ho hj hO
    · obtain ⟨σ₀, hc0⟩ := hcall0
      exact got_of_rtAt ⟨hc0.1.1.2.1, hc0.1.1.2.2.1, hc0.1.1.2.2.2.2.1⟩
        ⟨hc.1.1.2.1, hc.1.1.2.2.1, hc.1.1.2.2.2.2.1⟩ hq
  · rw [ite_eq_right hb0]
    exact hS.stable c i m0 b st s s' M' (by omega) hb hA hC' ho hk hs

/-- The segment `b` with the runtime's `RtLink`. -/
theorem Ok.seg_link (h : W.Ok) (hS : W.Segs Host.exe Case) (h0 : W.Seg0 Host.exe Case) {c : Claim} {i : Nat}
    {m0 : MachineData} {b : Nat} (hb : b < 66) {st : MachineState} {s : St} {σ₀ : RtState}
    (hA : W.At Case c i m0 b st s) (hc : W.CallAt i m0 σ₀ st.data.dmem) :
    W.SegOk Host.exe Case c i m0 b st s fun st₂ ↦
      ∃ σ₁, RtLink W.rt W.S W.J W.H m0 σ₀ σ₁ st.data.dmem st₂.data.dmem := by
  by_cases hb0 : b = 0
  · subst hb0; exact h0 c i m0 st s σ₀ hA hc
  · refine (hS.seg c i m0 b st s (by omega) hb hA).monoR fun st₁ hst ↦ ?_
    rcases hst with hst | ⟨h1, h2, h3⟩ | ⟨h1, hk, hs⟩
    · exact .inl hst
    · exact .inr (.inl ⟨h1, h2, step1_mono h3 fun _ ⟨h1, hk, hs⟩ ↦ ⟨h1, σ₀, h.link hc hk hs⟩⟩)
    · exact .inr (.inr ⟨h1, σ₀, h.link hc hk hs⟩)

end

/-! ## The realization -/

section
variable [Host] {W : SinkWin} {Case : Claim → Nat → MachineData → Nat → MachineState → St → Prop}

/-- **The Merkle sink's `SinkCodeStepsIn`** on a window, from its layout, its segments, and the two named premises. -/
theorem realize (h : W.Ok) (hS : W.Segs Host.exe Case) (h0 : W.Seg0 Host.exe Case) (hoff : W.StackOffArena) :
    SinkCodeStepsIn Host.exe W.rt W.S W.sink W.job W.J W.H W.T W.wt W.aT.firstRow W.cx.sh.b W.blkR
      (merkleL W.p W.uptr W.N) (merkleO W.p) (InRange W.a W.cx.G0) W.Wj (Ctx.mStepsL W.step W.first0)
      (mBsteps W.step W.first0) MerkleInst.l0
      (W.job.Ready W.aT.firstRow W.aT.windowRows W.cx.sh.b W.blkR) (MerkleSame W.p W.Arena W.Free) W.Rep
      (mBl W.first0) (fun c i _ m0 b s ↦ W.Rd c i m0 b s) (fun c i _ m0 b s ↦ W.Wr c i m0 b s) (mSegs W.step W.first0)
      (fun c i _ m0 b st s ↦ b ≤ 66 ∧ W.At Case c i m0 b st s) where
  init d hd := sinkRep_init (s := (d, MerkleInst.l0)) (mq_of_window h.layout h.first h.window h.pos h.dvd hd)
  reads M M' s hR hk hs := sinkRep_reads h.hdr W.heap_hdr hR hk hs
  final M s hR := sinkRep_final hR
  split := mSplit W.step W.first0
  bl0 := mBl0 W.first0
  flat := mFlat W.step W.first0
  start c i σ m0 s hc h1 h2 hcall hf hR hbl hI hpre hnd hfit := by
    refine ⟨Nat.zero_le _,
      ⟨⟨hc, h1, h2⟩, ?_, hoff i σ m0 hcall hf, ⟨σ, hcall, hf⟩, hR, fun t ht ↦ hbl t (by omega)⟩, ?_⟩
    · rw [hcall.2.1]; exact h.env _ s hR
    · rw [ite_eq_left rfl]
      exact ⟨rfl, hbl _ (Nat.le_refl _), ⟨hnd, hfit, hpre⟩, ⟨σ, s, ⟨hcall, hf⟩, hR⟩, fun _ hq ↦ hq, fun _ _ ↦ rfl⟩
  rep c i σ m0 b st s hA := hA.2.1.2.2.2.2.1
  seg c i σ m0 b st s hb hA := by
    have hb' : b < 66 := by rwa [mSegs, blockSegs_length] at hb
    obtain ⟨σ₀, hc⟩ := hA.2.1.2.2.2.1
    refine (h.seg_link hS h0 hb' hA.2 hc).monoR fun st₁ hst ↦ ?_
    rcases hst with hst | ⟨h1, h2, h3⟩ | ⟨h1, -⟩
    · exact .inl hst
    · exact .inr (.inl ⟨by rwa [mSegs, blockSegs_length], h2, step1_mono h3 fun _ h1 ↦ ⟨hb', h1.1⟩⟩)
    · exact .inr (.inr ⟨hb', h1⟩)
  wrIn c i σ m0 b s q hq := (merkleWr_in (uptr := W.uptr) hq).imp (fun hq ↦ .inl (h.writes hq)) .inl
  excl c c' i i' σ σ' m0 m0' b b' st st' s q hcc hA hA' :=
    hS.excl c c' i i' m0 m0' b b' st st' s q hcc hA.1 hA'.1 hA.2 hA'.2
  atomicOnly c i σ m0 b st s q hA hq := by
    obtain ⟨-, ⟨-, -, -, hc, hR, -⟩, -⟩ := hA
    exact merkle_atomicOnly h.layout h.free h.own h.arena
      (fun q hq ↦ hq.elim (h.hdr q) fun hq ↦ hq.elim h.builder (h.read q))
      (fun d ho ↦ by simp only [H, merkleHeap]; rw [ite_eq_left (show wordOf d _ 4 = 0 from ho)]; exact .head _)
      W.heap_hdr hc hR hq
  keep c i σ m0 b st s s' q _ ho := merkleSets_loc ho
  stable c i σ m0 b st s s' M' hA ho hR hk hs hrt := by
    obtain ⟨σ₀, hc⟩ := hA.2.1.2.2.2.1
    obtain ⟨σ₁, hr1, hr2, hr3, hr4, hr5⟩ := hrt σ₀ ⟨hc.1.1.2.1, hc.1.1.2.2.1, hc.1.1.2.2.2.2.1⟩ hc.1.2.2.2.2.2.2.2.2.2.1
    exact ⟨hA.1, h.at_move hS hA.1 hA.2 ho hR hk hs
      ⟨SinkCallAt.drift (M' := M') hc.1 hk (fun q hq ↦ hs q (.inr hq)) hr1 hr2 hr3 hr5, hr4⟩⟩
  done c i σ m0 st s hA := by
    rw [mSegs, blockSegs_length] at hA
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS.done c i m0 st s hA.2
    exact ⟨h1, h2, h3, h4, fun t ht ↦ hA.2.1.2.2.2.2.2 t (by omega), h5⟩
  rdIn c i σ m0 b s q hq := merkleRd_in h.own hq
  wrIn' c i σ m0 b s q hq := merkleWr_in hq
  setsAt c i σ σ' m0 m0' h1 h2 b s q := merkleSets_at h1 h2
  placed c f hf s := by
    obtain ⟨t, -, rfl⟩ := mStepsL_mem hf
    exact merkle_placed h.layout h.place (fun _ hq ↦ h.writes hq) c t s
  segRt c i σ m0 b st s σ₀ _ _ _ hb hA hc := by
    have hb' : b < 66 := by rwa [mSegs, blockSegs_length] at hb
    refine (h.seg_link hS h0 hb' hA.2 hc).monoR fun st₁ hst ↦ ?_
    rcases hst with hst | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl hst
    · exact .inr (.inl ⟨by rwa [mSegs, blockSegs_length], h2, step1_mono h3 fun _ h1 ↦ ⟨⟨hb', h1.1⟩, h1.2⟩⟩)
    · exact .inr (.inr ⟨⟨hb', h1⟩, h2⟩)
  stableAt c i σ m0 b st s s' M' σ₁ hA ho hR hk hs hc := ⟨hA.1, h.at_move hS hA.1 hA.2 ho hR hk hs hc⟩
  later := merkle_later h.layout h.place h.leaves h.first h.window h.pos h.dvd rfl rfl

/-- **The Merkle sink's steps realized with the trampoline's frames**, its synchronizing words aligned where the
builder's boxes and header are at multiples of `8`. -/
theorem realizedIn (h : W.Ok) (hS : W.Segs Host.exe Case) (h0 : W.Seg0 Host.exe Case) (hoff : W.StackOffArena) :
    SinkStepsRealizedIn Host.exe W.rt W.S W.sink W.job W.J W.H W.T W.wt W.aT.firstRow W.cx.sh.b W.blkR
      (merkleL W.p W.uptr W.N) (merkleO W.p) (InRange W.a W.cx.G0) W.Wj (Ctx.mStepsL W.step W.first0) MerkleInst.l0
      (W.job.Ready W.aT.firstRow W.aT.windowRows W.cx.sh.b W.blkR) (MerkleSame W.p W.Arena W.Free) :=
  ⟨_, _, _, _, _, _, _, realize h hS h0 hoff⟩

end

end SinkWin

end

#guard_axioms SinkWin.Ok.link
#guard_axioms SinkWin.Ok.ready_other
#guard_axioms SinkWin.realize
#guard_axioms SinkWin.realizedIn

end ProverAsm.Commit.X64.Keep
