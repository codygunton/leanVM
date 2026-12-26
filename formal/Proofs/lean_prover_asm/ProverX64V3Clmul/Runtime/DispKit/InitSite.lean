module

public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverX64V3Clmul.Runtime.PoolSiteInv

/-!
# Inline pool dispatches: the head's facts before the setups, from the run's state (x86-64)

The dispatches that may find `POOL` or `TOPOLOGY` not set up take the head's facts `HeadInvU`
(`InitInv`) or `HeadInvT` (`TopoInit`). This module derives them from a state that the function's
steps can carry from its entry:

- `SetupLayout`: the static layout, facts about addresses alone, as `TlsLayout`
  (`Runtime/PoolSiteOf`) but for the statics' whole `24` and `16` bytes, which the setups write, and
  their apartness from each other. A hypothesis here; owner: the linked host (F2), as `TlsLayout`'s.
- `SetupAt`: the state. `POOL` not set up, `TOPOLOGY`'s bytes data memory, no thread panicked,
  `IN_TASK` clear, `WORKER_ID` holding `0`, the dispatcher's scratch, and these bytes neither the
  runtime's nor in a live heap block. Producer at a function's entry: `ProveStateUninit` and
  `EnvApart` give all but the live blocks' part, which the entry's image premise gives (`EntryImg`:
  no live block holds a byte of the image or of the dispatcher's thread-local cells).
- `SetupAt.keep`: `SetupAt` across a step that keeps those bytes the program's: none the runtime's, none in a
  new live block.
- `SetupAt.step`: `SetupAt` across a call or a walk that keeps those bytes.
- `HeadInvU.of_setup`, `HeadInvT.of_setup`: the head's facts, given the frame's numbers, the
  function's stack apart from those bytes and the live blocks, and the job's vtable.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubBytes Statics FromRt gotApart_one not_line_of_offLive)
open ProverX64V3Clmul.Trace (add_ofNat_zero)

@[expose] public section

variable [Kraken.Labels]

/-- The bytes of the statics the setups write or read, whole (`TOPOLOGY`'s `24`, `POOL`'s `16`,
`GLOBAL_PANIC_COUNT`'s `8`), `IN_TASK` at `it` and `WORKER_ID` at `cell`. -/
def FixBytes (it cell : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) topoSize q ∨ InRange (addrOf poolLabel) 16 q ∨
    InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨ InRange cell 8 q

/-- `FixBytes` and the dispatcher's `SCRATCH` cell at `sc`. -/
def SetupBytes (it cell sc : BitVec 64) (q : BitVec 64) : Prop :=
  FixBytes it cell q ∨ InRange sc scratchCellBytes q

/-- **The static layout before the setups**, `IN_TASK` at `it`, `WORKER_ID` at `cell`, the
dispatcher's `SCRATCH` cell at `sc`: the statics do not wrap around, are no GOT slot's and are apart
from each other and from the three thread-local words. Facts about addresses alone. -/
structure SetupLayout (it cell sc : BitVec 64) : Prop where
  topoNw : NoWrap (addrOf topologyLabel) topoSize
  poolNw : NoWrap (addrOf poolLabel) 16
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  got : ∀ q, FixBytes it cell q → GotApart q 1
  topoOff : ∀ q, InRange (addrOf topologyLabel) topoSize q → q ≠ it ∧ ¬ InRange cell 8 q ∧
    ¬ InRange (addrOf poolLabel) 16 q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
    ¬ InRange sc scratchCellBytes q
  poolOff : ∀ q, InRange (addrOf poolLabel) 16 q → q ≠ it ∧ ¬ InRange cell 8 q ∧
    ¬ InRange sc scratchCellBytes q
  itPanic : ¬ InRange (addrOf globalPanicCountLabel) 8 it
  itCell : ¬ InRange cell 8 it
  itSc : ¬ InRange sc scratchCellBytes it

/-- **The run's state before `POOL`'s setup**, the runtime at `σ`, the dispatcher's block of
thread-local storage at `tbs 0` with its `WORKER_ID` at `cell` and `SCRATCH` at `off` holding `line`. `TOPOLOGY` may be set up or
not: its `24` bytes are data memory. -/
structure SetupAt (σ : RtState) (it cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  uninit : PoolUninit d
  noPanic : NoPanic d
  poolMap : Mapped d (addrOf poolLabel) 16
  topoMap : Mapped d (addrOf topologyLabel) topoSize
  inTask : WordAt d it 1 0
  cellW : WordAt d cell 8 0
  cell0 : cell = tbs 0 + addrOf workerIdDtpoffLabel
  tls : TlsScratch σ 1 tbs off (fun _ ↦ line) d
  own : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ¬ σ.own q
  offLive : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

end

public section

variable [Kraken.Labels] {σ σ' : RtState} {it cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {line : BitVec 64 × Nat} {d d' : DataMem}

/-- Bytes each apart from the GOT slots make a range apart from them. -/
theorem gotApart_of_bytes {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → GotApart q 1) :
    GotApart a n := fun l hl i hi hr ↦
  h _ hr l hl i hi (ProverAsm.Runtime.inRange_self (by decide))

/-- The bytes a dispatch's thread reads are among `FixBytes`. -/
theorem fixBytes_of_pub {q : BitVec 64} (h : PubBytes it cell q) : FixBytes it cell q := by
  rcases h with (h | h | h) | h | h
  · exact .inl (Nat.lt_of_lt_of_le h (by decide))
  · exact .inr (.inl (Nat.lt_of_lt_of_le h (by decide)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (ProverX64V3Clmul.Runtime.eq_of_inRange_one h))))
  · exact .inr (.inr (.inr (.inr h)))

/-- `IN_TASK` is no static's byte. -/
theorem SetupLayout.itStatics {sc : BitVec 64} (h : SetupLayout it cell sc) : ¬ Statics it := by
  rintro (hq | hq | hq)
  · exact (h.topoOff it (Nat.lt_of_lt_of_le hq (by decide))).1 rfl
  · exact (h.poolOff it (Nat.lt_of_lt_of_le hq (by decide))).1 rfl
  · exact h.itPanic hq

namespace SetupAt

/-- Those bytes are data memory. -/
theorem mapped (h : SetupAt σ it cell tbs off line d) {q : BitVec 64}
    (hq : SetupBytes it cell (scratchCell (tbs 0) off) q) : (d.get? q).isSome := by
  obtain ⟨-, hnp, hpm, htm, hit, hcw, -, htls, -, -⟩ := h
  obtain ⟨hsa, -⟩ := htls 0 (by decide)
  rcases hq with (hq | hq | hq | rfl | hq) | hq
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact htm j hj
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hpm j hj
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hnp.1 j hj
  · have := hit.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hcw.1 j hj
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hsa.2.2.2.2.2.2.2.2.1 j hj

/-- **The state across a step** that keeps those bytes (`hag`) and the mapped ones, to a runtime `σ'`
that keeps the dispatcher's block and its line live, owns none of those bytes and has none in a new live block. -/
theorem keep (h : SetupAt σ it cell tbs off line d) (ht : σ'.tls 0 = σ.tls 0) (hk : Kept d d')
    (hag : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → d'.get? q = d.get? q)
    (hline : 0 < line.2 → lineBlock line ∈ σ.live → lineBlock line ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q →
      ¬ InRange b.1 b.2 q)
    (hown : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ¬ σ'.own q) :
    SetupAt σ' it cell tbs off line d' := by
  obtain ⟨hs, hnp, hpm, htm, hit, hcw, hc0, htls, -, hlv⟩ := h
  obtain ⟨hsa, hll, -, hcl, ht0, hwd, -⟩ := htls 0 (by decide)
  have hso : SameOutside d d' (fun q ↦ d'.get? q ≠ d.get? q) := fun q hq ↦ Classical.not_not.mp hq
  -- `WORKER_ID` in the dispatcher's block is the cell.
  have hwc : ∀ q, ThreadWord tbs 0 q → InRange cell 8 q := fun q hq ↦ by
    rw [hc0]
    exact hq.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0)
  have hlv' : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q :=
    fun q hq b hb hin ↦ by
      by_cases hold : b ∈ σ.live
      · exact hlv q hq b hold hin
      · exact hnew b hb hold q hq hin
  refine ⟨WordAt.of_agree hs fun i hi ↦ hag _ (.inl (.inr (.inl ?_))),
    WordAt.of_agree hnp fun i hi ↦ hag _ (.inl (.inr (.inr (.inl (inRange_of_lt _ hi))))),
    fun i hi ↦ hk _ (hpm i hi), fun i hi ↦ hk _ (htm i hi),
    hit.of_agree fun i hi ↦ hag _ (.inl (.inr (.inr (.inr (.inl ?_))))),
    hcw.of_agree fun i hi ↦ hag _ (.inl (.inr (.inr (.inr (.inr (inRange_of_lt _ hi)))))), hc0,
    fun i hi ↦ ?_, hown, hlv'⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  · obtain rfl : i = 0 := by omega
    exact add_ofNat_zero it
  · obtain rfl : i = 0 := by omega
    exact ⟨hsa.of_sameOutside hk hso fun j hj _ e ↦ e (hag _ (.inr (inRange_of_lt _ hj))),
      fun hp ↦ hline hp (hll hp), fun j hj hne ↦ absurd (by omega) hne,
      fun q hq ↦ ⟨hown q (.inr hq), (hcl q hq).2⟩, ht.trans ht0,
      fun q hq ↦ ⟨hk q (hwd q hq).1, hown q (.inl (.inr (.inr (.inr (.inr (hwc q hq)))))), (hwd q hq).2.2⟩,
      fun q hq ↦ hlv' q (hq.symm.imp_left fun h ↦ .inr (.inr (.inr (.inr (hwc q h)))))⟩

/-- **The state across a step** (`keep`) to a runtime whose new live blocks are of the runtime's,
unmapped or live blocks' bytes (`FromRt`), and that owns only such bytes: a call into the runtime
(`RtPost` with `Handed`), a walk's writes elsewhere. -/
theorem step (h : SetupAt σ it cell tbs off line d) (ht : σ'.tls 0 = σ.tls 0) (hk : Kept d d')
    (hag : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → d'.get? q = d.get? q)
    (hline : lineBlock line ∈ σ.live → lineBlock line ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → FromRt σ d q)
    (hown : ∀ q, σ'.own q → FromRt σ d q) : SetupAt σ' it cell tbs off line d' := by
  have hno : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ¬ FromRt σ d q := fun q hq hf ↦ by
    rcases hf with hf | hf | ⟨b, hb, hf⟩
    · exact h.own q hq hf
    · exact not_isNone_of_isSome (h.mapped hq) hf
    · exact h.offLive q hq b hb hf
  exact h.keep ht hk hag (fun _ ↦ hline) (fun b hb hn q hq hin ↦ hno q hq (hnew b hb hn q hin))
    fun q hq hx ↦ hno q hq (hown q hx)

/-- A byte in no live block is in no byte of the dispatcher's line. -/
theorem not_line (h : SetupAt σ it cell tbs off line d) {q : BitVec 64}
    (hq : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : ¬ InRange (lineBlock line).1 (lineBlock line).2 q :=
  not_line_of_offLive h.tls hq (i := 0) (by decide)

/-- The dispatcher's line is live if it has a byte. -/
theorem line_live (h : SetupAt σ it cell tbs off line d) {q : BitVec 64}
    (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : lineBlock line ∈ σ.live := by
  by_contra hn
  exact h.not_line (fun b hb hin ↦ hn (by
    rcases Nat.eq_zero_or_pos line.2 with h0 | hpos
    · unfold InRange at hq
      simp [lineBlock, h0] at hq
    · exact (h.tls 0 (by decide)).2.1 hpos)) hq

/-- The bytes a dispatch shares before the setup are data memory, none of the runtime's and no GOT
slot's. -/
theorem shared {rt : Runtime} {c : DispCtx} (h : SetupAt σ c.X.it c.X.cell c.X.tbs c.X.off line d)
    (hL : SetupLayout c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off)) (hrt : RtAt rt σ d)
    {q : BitVec 64} (hq : SharedU c line q) : ¬ σ.own q ∧ GotApart q 1 ∧ (d.get? q).isSome := by
  rcases hq with hq | hq
  · have hl := h.line_live hq
    refine ⟨?_, gotApart_one (hrt.2.2.2.1 _ hl) hq, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact hrt.2.1.1 _ hl j hj
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact (hrt.2.1.2.2 _ hl).1 j hj
  · have hf := fixBytes_of_pub hq
    refine ⟨h.own q (.inl hf), hL.got q hf, ?_⟩
    rcases hf with hq | hq | hq | rfl | hq
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact h.topoMap j hj
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact h.poolMap j hj
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact h.noPanic.1 j hj
    · have := h.inTask.1 0 (by decide)
      rwa [add_ofNat_zero] at this
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact h.cellW.1 j hj

end SetupAt

variable {K : DispSite} {c : DispCtx} {m : MachineData}

/-- **What a dispatch site adds to the run's state**: the frame's numbers; the function's stack data
memory, none of the runtime's, no GOT slot's, apart from `SetupBytes` and the live blocks; the job's
vtable's `call` slot the trampoline, apart from the stack, `SetupBytes`, the live blocks and the
runtime's memory. -/
structure SetupSite (K : DispSite) (c : DispCtx) (σ : RtState) (m : MachineData) : Prop where
  fr : FrameOk K c
  stkMapped : ∀ q, K.Stk c q → (m.dmem.get? q).isSome
  stkOwn : ∀ q, K.Stk c q → ¬ σ.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk c (gotAddr l + BitVec.ofNat 64 i)
  stkOff : ∀ q, K.Stk c q → ¬ SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q ∧
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  vt : VtableSlotAt m.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp)
  vtOff : ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ¬ SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off)
      (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    (∀ b ∈ σ.live, ¬ InRange b.1 b.2 (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)) ∧
    ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- A byte apart from `SetupBytes` and the live blocks is none a dispatch shares. -/
theorem SetupAt.not_shared (h : SetupAt σ c.X.it c.X.cell c.X.tbs c.X.off line d) {q : BitVec 64}
    (h1 : ¬ SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q)
    (h2 : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : ¬ SharedU c line q := by
  rintro (hq | hq)
  · exact h.not_line h2 hq
  · exact h1 (.inl (fixBytes_of_pub hq))

/-- **The head's facts before `POOL`'s setup**, `TOPOLOGY` initialized: from the site and the run's
state. -/
theorem HeadInvU.of_setup (hS : SetupSite K c σ m)
    (hL : SetupLayout c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off))
    (hA : SetupAt σ c.X.it c.X.cell c.X.tbs c.X.off line m.dmem) (hrt : RtAt c.rt σ m.dmem)
    (htopo : TopologyAt c.X.T m.dmem) (hw0 : c.X.w0 = 0) : HeadInvU K c σ line m := by
  have hPoolFix : ∀ q, InRange (addrOf poolLabel) 16 q →
      SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q := fun _ hq ↦ .inl (.inr (.inl hq))
  have hitF : FixBytes c.X.it c.X.cell c.X.it := .inr (.inr (.inr (.inl rfl)))
  have hT : c.X.w0 < c.X.T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := id htopo
    omega
  exact {
    fr := hS.fr
    stkMapped := hS.stkMapped
    stackX := fun q hq ↦ hA.not_shared (hS.stkOff q hq).1 (hS.stkOff q hq).2
    stkOwn := hS.stkOwn
    stkGot := hS.stkGot
    rt := hrt
    pub := {
      topo := htopo
      inTask := hA.inTask
      cellW := by rw [hw0]; exact hA.cellW
      w0 := hT
      topoNw := noWrap_le hL.topoNw (by decide)
      poolNw := noWrap_le hL.poolNw (by decide)
      panicNw := hL.panicNw
      itStatics := hL.itStatics
      itCell := hL.itCell
      itOwn := hA.own _ (.inl hitF)
      itGot := hL.got _ hitF }
    tls := hA.tls
    scr := fun q hq ↦ ⟨fun hs ↦ (hS.stkOff q hs).1 (.inr hq), fun e ↦ hL.itSc (e ▸ hq)⟩
    own := fun q hq ↦ ⟨(hA.shared hL hrt hq).1, fun _ ↦ (hA.shared hL hrt hq).2.1⟩
    mapped := fun q hq ↦ (hA.shared hL hrt hq).2.2
    lineApart := fun q hq hp ↦ hA.offLive q (.inl (fixBytes_of_pub hp)) _ (hA.line_live hq) hq
    vt := ⟨hS.vt, fun i hi ↦ ⟨(hS.vtOff i hi).1, hA.not_shared (hS.vtOff i hi).2.1 (hS.vtOff i hi).2.2.1,
      (hS.vtOff i hi).2.2.2⟩⟩
    uninit := hA.uninit
    noPanic := hA.noPanic
    poolMap := hA.poolMap
    poolNw := hL.poolNw
    poolGot := gotApart_of_bytes fun q hq ↦ hL.got q (.inr (.inl hq))
    poolOwn := fun q hq ↦ hA.own q (hPoolFix q hq)
    poolOff := fun q hq ↦ ⟨fun hs ↦ (hS.stkOff q hs).1 (hPoolFix q hq), (hL.poolOff q hq).1,
      (hL.poolOff q hq).2.1, fun ht ↦ (hL.topoOff q (Nat.lt_of_lt_of_le ht (by decide))).2.2.1 hq,
      hA.not_line (hA.offLive q (hPoolFix q hq)), (hL.poolOff q hq).2.2,
      fun i hi e ↦ (hS.vtOff i hi).2.1 (e ▸ hPoolFix q hq)⟩ }

/-- **The head's facts with neither static set up**: from the site and the run's state, `TOPOLOGY`'s
`Once` word not `0`, and the other bytes `G` its initializer may write (`KEYS`, `RandomState`'s
thread-local) apart from what the head reads. -/
theorem HeadInvT.of_setup {G : BitVec 64 → Prop} (hS : SetupSite K c σ m)
    (hL : SetupLayout c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off))
    (hA : SetupAt σ c.X.it c.X.cell c.X.tbs c.X.off line m.dmem) (hrt : RtAt c.rt σ m.dmem)
    (htopo : TopologyUninit m.dmem) (hw0 : c.X.w0 = 0)
    (hG : ∀ q, G q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧ ¬ InRange c.X.cell 8 q ∧
      ¬ InRange (addrOf poolLabel) 16 q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
      ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
      ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :
    HeadInvT K c σ line G m := by
  have hPoolFix : ∀ q, InRange (addrOf poolLabel) 16 q →
      SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q := fun _ hq ↦ .inl (.inr (.inl hq))
  have hTopoFix : ∀ q, InRange (addrOf topologyLabel) topoSize q →
      SetupBytes c.X.it c.X.cell (scratchCell (c.X.tbs 0) c.X.off) q := fun _ hq ↦ .inl (.inl hq)
  have hitF : FixBytes c.X.it c.X.cell c.X.it := .inr (.inr (.inr (.inl rfl)))
  exact {
    fr := hS.fr
    stkMapped := hS.stkMapped
    stackX := fun q hq ↦ hA.not_shared (hS.stkOff q hq).1 (hS.stkOff q hq).2
    stkOwn := hS.stkOwn
    stkGot := hS.stkGot
    rt := hrt
    inTask := hA.inTask
    cellW := hA.cellW
    w0 := hw0
    poolNw := hL.poolNw
    panicNw := hL.panicNw
    itStatics := hL.itStatics
    itCell := hL.itCell
    tls := hA.tls
    scr := fun q hq ↦ ⟨fun hs ↦ (hS.stkOff q hs).1 (.inr hq), fun e ↦ hL.itSc (e ▸ hq)⟩
    own := fun q hq ↦ ⟨(hA.shared hL hrt hq).1, fun _ ↦ (hA.shared hL hrt hq).2.1⟩
    itGot := hL.got _ hitF
    mapped := fun q hq ↦ (hA.shared hL hrt hq).2.2
    lineApart := fun q hq hp ↦ hA.offLive q (.inl (fixBytes_of_pub hp)) _ (hA.line_live hq) hq
    vt := ⟨hS.vt, fun i hi ↦ ⟨(hS.vtOff i hi).1, hA.not_shared (hS.vtOff i hi).2.1 (hS.vtOff i hi).2.2.1,
      (hS.vtOff i hi).2.2.2⟩⟩
    uninit := hA.uninit
    noPanic := hA.noPanic
    poolMap := hA.poolMap
    poolGot := gotApart_of_bytes fun q hq ↦ hL.got q (.inr (.inl hq))
    poolOwn := fun q hq ↦ hA.own q (hPoolFix q hq)
    poolOff := fun q hq ↦ ⟨fun hs ↦ (hS.stkOff q hs).1 (hPoolFix q hq), (hL.poolOff q hq).1,
      (hL.poolOff q hq).2.1, fun ht ↦ (hL.topoOff q (Nat.lt_of_lt_of_le ht (by decide))).2.2.1 hq,
      hA.not_line (hA.offLive q (hPoolFix q hq)), (hL.poolOff q hq).2.2,
      fun i hi e ↦ (hS.vtOff i hi).2.1 (e ▸ hPoolFix q hq)⟩
    topo := htopo
    topoMap := hA.topoMap
    topoNw := hL.topoNw
    topoGot := gotApart_of_bytes fun q hq ↦ hL.got q (.inl hq)
    topoOff := fun q hq ↦ hq.elim (fun hq ↦ ⟨fun hs ↦ (hS.stkOff q hs).1 (hTopoFix q hq),
      (hL.topoOff q hq).1, (hL.topoOff q hq).2.1, (hL.topoOff q hq).2.2.1, (hL.topoOff q hq).2.2.2.1,
      (hL.topoOff q hq).2.2.2.2, fun i hi e ↦ (hS.vtOff i hi).2.1 (e ▸ hTopoFix q hq)⟩) (hG q) }

end

#guard_axioms SetupAt.step
#guard_axioms HeadInvU.of_setup
#guard_axioms HeadInvT.of_setup

end ProverX64V3Clmul.DispKit
