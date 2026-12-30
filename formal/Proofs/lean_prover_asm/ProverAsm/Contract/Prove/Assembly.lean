module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Commit.X64.Ood.Entry.Chain
import ProverAsm.Heavy

/-!
# `cpu::prove_execution` from its entry to `layout::build`

`front_run` goes from the entry to directive 118, for a pool that is set up at the state `m₀`, where the held set
starts, and for one that is not (`WarmBaseAt`). The later stages are in files of their own; `ToOod.lean` puts them
together:

| directives | stage | what is used |
| --- | --- | --- |
| 0 to 69 | the head | `prove_head`, `At69.layoutPre` |
| 69 to 118 | `layout_of`, the stack's size | `front_cut`, from `layout_cut_alloc` and `layoutOf_placed_alloc` |
| 118 to 2656 | `layout::build` | `WarmStart.stage`, `WarmStartAt.stage` (`BuildEnds.lean`) |
| 2656 to 3748 | the trace's drop to `ood_sample` | `EndAt.at2656`, `commit_chain` |

**The state `m₀`.** `ProveExecutionHeldPre` asks that the set is still held at `prove_execution`'s entry. A dispatch
changes the pool's memory, so `m₀` must be after the last one. `ToOod.lean` takes `prove_execution`'s entry as `m₀`, so
it covers a run in which `execute_with` dispatched.

**The ends are conditional.** A run may also end at a stop entry inside its call of `layout_of` (`LayoutStopIn`).
`front_cut_alloc` and `front_run_alloc` say that this stop is at the entry of a failed allocation
(`AllocAbort`, a predicate on addresses of labels). Nothing here gives `Returns`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel GPowTablesAt)
open ProverAsm.Commit.X64.Ood.Entry (OodStart OodEntry LendOff LateIn OodStop startLoc commit_chain)
open ProverAsm.Contract.Transcript (announced announcedBytes sizesOf)
open ProverAsm.Commit.X64.Keep (ImageSource commitCode jobStack commitStack)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Shim (EntryHyp frameSize)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr prove_head headPre_of)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)
open ProverAsm.Layout.X64.Frag (PowLens)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

@[expose] public section

/-! ## The states at the stages' ends -/

section
variable {cold : Option Nat}
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m m' : MachineData}

/-- **What a warm call has at directive 118**, where `layout::build` starts, for Prove's entry `m`: the pool and
`TABLES` ready, the dispatcher in no task, the hole unmapped, the image's bytes as at the entry; and the `IN_TASK` byte
is none of the runtime's, in no heap block, off the stack and the frame, and in no thread's `SCRATCH`. -/
structure WarmAtStart (cold : Option Nat) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec
    64) (sc : Scratches)
    (m1 : MachineData) : Prop where
  ready : PoolAtStart cold σ T pool wp cell sc m1.dmem
  tables : GPowTablesAt σ m1.dmem
  inTask : ProverAsm.Runtime.WordAt m1.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped m1.dmem
  image : HeldTo m S σ T sc m1
  cellOff : ProverAsm.Commit.X64.Keep.OffHeap σ (tb + addrOf inTaskDtpoffLabel) ∧
    ¬ scratch m1 S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ Fragment.InFrag m1 2888 (tb + addrOf inTaskDtpoffLabel)
  cellScr : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)

/-- **`WarmAtStart` for a pool that is ready.** -/
abbrev WarmAt (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m1 : MachineData) : Prop :=
  WarmAtStart none m S σ T pool wp cell tb sc m1

/-- `WarmAt` has the same clauses as the structure of this name had. -/
theorem warmAt_iff (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m1 : MachineData) :
    WarmAt m S σ T pool wp cell tb sc m1 ↔
      (PoolReady σ T pool wp cell sc m1.dmem) ∧
      (GPowTablesAt σ m1.dmem) ∧
      (ProverAsm.Runtime.WordAt m1.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∧
      (HoleUnmapped m1.dmem) ∧
      (HeldTo m S σ T sc m1) ∧
      (ProverAsm.Commit.X64.Keep.OffHeap σ (tb + addrOf inTaskDtpoffLabel) ∧
    ¬ scratch m1 S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ Fragment.InFrag m1 2888 (tb + addrOf inTaskDtpoffLabel)) ∧
      (∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)) :=
  ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6⟩⟩

/-- The caller's bytes that the code reads again after the build, at `prove_execution`'s entry `mx`: the program's IV
and the public input. -/
def lateObjs (mx : MachineData) : List (BitVec 64 × Nat) :=
  [(ProverAsm.Statement.Commit.off (reg mx .rsi) 184, 32), (reg mx .r8, 48)]

/-- **What the late reads ask of the caller** (`cpu::prove`), beside `ProveExecutionPre` and `LayoutPre`: the bytes are
data memory, off the GOT slots, in no live heap block, and apart from the program's length word, the result and the
moved run. -/
def LateCaller (σ : RtState) (mx : MachineData) : Prop :=
  ∀ r ∈ lateObjs mx, Mapped mx.dmem r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
    (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ InRange (ProverAsm.Statement.Commit.off (reg mx .rsi) 16) 8 q ∧
      ¬ InRange (reg mx .rdi) 296 q ∧ ¬ InRange (reg mx .rdx) 296 q

/-- **The state at 118**: `d` is the state at 69 and `m1` the state here, `mx` the entry of `prove_execution` with the
runtime at `σ`, and the runtime here at `σ1`. The set `H` is held, no byte of the frame is in it, and it has the pool's
memory. `reads`: the run has no unconstrained read. `late`: the bytes `lateObjs` are as at `mx`,
    and no code until 2656 may write them. -/
structure At118At (cold : Option Nat) (rt : Runtime) (H : HoldSet) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (mx d : MachineData) (σ1 : RtState) (m1 : MachineData) : Prop where
  head : At69 mx d
  reads : wordOf mx.dmem (ProverAsm.Statement.Commit.off (reg mx .rdx) 48) 8 = 0
  layout : LayoutOfFragOkAt rt S σ σ1 d m1
  warm : WarmAtStart cold m S σ1 T pool wp cell tb sc m1
  held : ProverAsm.Runtime.Held H σ1 m1.dmem
  flat : ∀ q, WarmFlat tb T sc q → H.F q
  poolIn : ∀ q, PoolMem pool wp T m1.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ1.thr i) threadBytes q) → H.F q
  frameOff : ∀ q, Fragment.InFrag m1 2888 q → ¬ H.F q
  late : ∀ q, InRegions (lateObjs mx) q → m1.dmem.get? q = mx.dmem.get? q ∧
    ProverAsm.Commit.X64.Keep.OffHeap σ1 q ∧ ¬ scratch m1 S q ∧ ¬ Fragment.InFrag m1 2888 q ∧ ¬ H.F q

/-- **The state at 118**: `d` is the state at 69 and `m1` the state here, `mx` the entry of `prove_execution` with the
runtime at `σ`, and the runtime here at `σ1`. The set `H` is held, no byte of the frame is in it, and it has the pool's
memory. `late`: the bytes `lateObjs` are as at `mx`, and no code until 2656 may write them. -/
structure At118 (rt : Runtime) (H : HoldSet) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (mx d : MachineData) (σ1 : RtState) (m1 : MachineData) : Prop where
  head : At69 mx d
  layout : LayoutOfFragOkAt rt S σ σ1 d m1
  warm : WarmAt m S σ1 T pool wp cell tb sc m1
  held : ProverAsm.Runtime.Held H σ1 m1.dmem
  flat : ∀ q, WarmFlat tb T sc q → H.F q
  poolIn : ∀ q, PoolMem pool wp T m1.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ1.thr i) threadBytes q) → H.F q
  frameOff : ∀ q, Fragment.InFrag m1 2888 q → ¬ H.F q
  late : ∀ q, InRegions (lateObjs mx) q → m1.dmem.get? q = mx.dmem.get? q ∧
    ProverAsm.Commit.X64.Keep.OffHeap σ1 q ∧ ¬ scratch m1 S q ∧ ¬ Fragment.InFrag m1 2888 q ∧ ¬ H.F q

/-- `At118At` says more than `At118`: the run has no unconstrained read. -/
theorem At118At.at118 {H : HoldSet} {mx d m1 : MachineData} {σ1 : RtState}
    (h : At118At none rt H m S σ T pool wp cell tb sc mx d σ1 m1) :
    At118 rt H m S σ T pool wp cell tb sc mx d σ1 m1 :=
  ⟨h.head, h.layout, h.warm, h.held, h.flat, h.poolIn, h.frameOff, h.late⟩

/-- `BuildPostRtTabs` for `prove_execution`, with its state `σ'` and the scratches' new lines `lines'` named
    (`BuildPostRtTabs.toEnd`,
`BuildEndAt.post`). -/
def BuildEndAt (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (lines' : Nat → BitVec 64 × Nat) (a : BuildArgs) (m m' : MachineData) : Prop :=
  let loc := proveBuildLoc
  ∃ chunk, 0 < chunk ∧ rspOf m' = rspOf m ∧ m'.df = false ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    DispatchRt rt σ σ' pool wp cell T sc a.taken lines' m m' ∧
    KeptOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions a.taken p) m.dmem m'.dmem ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨
      InRegions (loc.frame m) p ∨ InRegions a.taken p) ∧
    (∀ b ∈ witnessBlocks m'.dmem (loc.witness m), Fresh S σ σ' m m' b.1 b.2) ∧
    TraceAt m'.dmem (loc.trace m) a.trace a.bytecodeCount a.counts ∧
    (∀ b ∈ traceBlocks m'.dmem (loc.trace m), b ∈ σ'.live) ∧
    Regions σ' m' S ((loc.trace m, 224) :: traceBlocks m'.dmem (loc.trace m)) ∧
    (∀ w, ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w →
      ProverAsm.Statement.WitnessAt (fun _ ↦ True) m'.dmem (loc.witness m) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList)) (fun d p ↦ LayoutAt d p a.layout)
        a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size)
        LeanVM.Protocol.Verifier.keccakDepth a.trace.keccak.size) ∧
    (∀ b ∈ witnessBlocks m'.dmem (loc.witness m), ∀ i < T, b ≠ lineBlock (lines' i)) ∧
    traceBlocks m'.dmem (loc.trace m) = traceBlocks m.dmem (off (loc.exec m) 56) ∧
    (∀ i < 208, m'.dmem.get? (off (loc.witness m) (72 + i)) = m.dmem.get? (off (loc.layout m) i)) ∧
    TablesApart S T wp { sc with lines := lines' } (traceBlocks m'.dmem (loc.trace m)) m'

/-- **The state at 2656**, where `commit_chain` starts, with its premises on the state but for the image's: the
commitment's and `ood_sample`'s preconditions but for what the transcript's start gives, the trace that the code is
about to drop, what it reads until 3267, the message not at address 0; the message's
sizes (`CommitSizes`), of which `CommitPre` has only a part; and where the buffers of `TABLES` are. -/
structure Built2656 (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (iv pi : Digest256) (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  commit : CommitPre rt S σ T pool wp cell sc startLoc msg m
  start : OodStart S σ T pool wp cell sc msg m
  trace : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n
  regions : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536))
  lend : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m
  late : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m
  msgNe : proveCommitLoc.msg m ≠ 0
  sizes : CommitSizes msg m
  tables : TablesApart S T wp sc (traceBlocks m.dmem (frameAt m 536)) m

/-- **The end of `ood_sample`** (3748), as `commit_chain` gives it, from the state `m2` at 2656 with the runtime at `σ`,
where the message `msg` lies, for the program's IV `iv` and the public input `pi`. `m2`'s frame has the sizes that the
transcript announces. `m3` is the state at 3267, where the commitment of `msg` starts: `Still` has what the trace's drop
leaves of `m2`. `OodStop` has the commitment's `ProverData` at `2192(%rsp)`, with its blocks live. -/
def OodDoneAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (iv pi : Digest256) (msg : List K) (m2 m' : MachineData) : Prop :=
  ∃ σ3 m3 pv,
    let sponge := announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m2)
    let proof := announcedBytes (sizesOf m2)
    let bs := traceBlocks m2.dmem (frameAt m2 536)
    (ProverAsm.Commit.X64.Ood.Entry.Still S σ m2 bs σ3 m3 ∧
      ∀ q, InRegions (pv.block 1) q → ProverAsm.Commit.X64.Ood.Entry.Lent σ m2 bs q) ∧
    rspOf m3 = rspOf m2 ∧ proveCommitLoc.msg m3 = proveCommitLoc.msg m2 ∧
    CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3 ∧
    OodEntry S σ3 T pool wp cell sc msg sponge proof pv 8 m3 ∧
    OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m'

/-- **The end of `ood_sample`** (3748), as `commit_chain` gives it, for the program's IV `iv` and the public input `pi`:
`m2` is the state at 2656, whose frame has the sizes that the transcript announces, and `m3` the state at 3267, where
the commitment starts. `OodStop` has the commitment's `ProverData` at `2192(%rsp)`, with its blocks live. The hole is
left alone from 2656 (`HoleKept`) to 3267, and `OodStop` says it from there. -/
def AtOod (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (iv pi : Digest256)
    (m' : MachineData) : Prop :=
  ∃ lines msg m2 σ3 m3 pv,
    let sc := { sc with lines := lines }
    let sponge := announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m2)
    let proof := announcedBytes (sizesOf m2)
    CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3 ∧
    OodEntry S σ3 T pool wp cell sc msg sponge proof pv 8 m3 ∧
    HoleKept m2 m3 ∧ OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m'

/-- `OodDoneAt` says more than `AtOod`: it names the message and the state at 2656. -/
theorem OodDoneAt.atOod {msg : List K} {iv pi : Digest256} {m2 : MachineData}
    (h : OodDoneAt rt S σ T pool wp cell sc iv pi msg m2 m') : AtOod rt S T pool wp cell sc iv pi m' :=
  let ⟨σ3, m3, pv, ⟨hs, _⟩, _, _, hc, ho, hq⟩ := h
  ⟨sc.lines, msg, m2, σ3, m3, pv, hc, ho, hs.hole, hq⟩

/-- **The hole is left alone from 2656 to 3748.** -/
theorem OodDoneAt.hole {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
    {iv pi : Digest256} {msg : List K} {m2 m' : MachineData}
    (h : OodDoneAt rt S σ T pool wp cell sc iv pi msg m2 m') : HoleKept m2 m' := by
  obtain ⟨σ3, m3, pv, ⟨h1, -⟩, -, -, -, -, σ', lines, buf, cap, m, -, -, -, σe, lines', -, -, -, -, h2, -⟩ := h
  exact h1.hole.trans h2

/-- **`HeldTo` at the build's end.** -/
theorem HeldTo.buildEnd {σ0 : RtState} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {m0 m1 : MachineData} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
    (h : CallImage proveImageAll σ0 tb off n unit R buf cap m) (hR : HeldTo m S σ T sc m0)
    (hP : PoolReady σ T pool wp cell sc m0.dmem) (ht : ∀ b ∈ a.taken, b ∈ σ.live)
    (hB : BuildEndAt rt S σ σ' T pool wp cell tb sc lines' a m0 m1) : HeldTo m S σ' T { sc with lines := lines' } m1 :=
    by
  obtain ⟨chunk, -, hr, -, -, -, hrt, -, -, -, hs, -⟩ := hB
  refine hR.build h hP ht (W := fun q ↦ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
    InRegions (proveBuildLoc.frame m0) q) (fun q hq hx ↦ ?_) hrt
    (hs.mono fun q hx ↦ ?_) hr
  · obtain ⟨r, hr, hin⟩ := id hq
    rcases hx with hx | ⟨s, hs, hx⟩
    · exact h.held.cellsOff r (List.mem_append_left _ hr) _
        (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hin hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      refine (hR.stack _ hq).2 ?_
      simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact inFrag_slot (o := 0) (n := 472) (by decide) hi
      · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
    · exact .inr (.inl hx)

end

section
variable {cold : Option Nat}
variable [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}

/-! ## The front: the entry to 118 -/

variable {σ₀ : RtState} {m₀ : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}

/-- **`HeldTo` before the first dispatch**, from the warm set held at `prove_execution`'s entry `mx` and here. -/
theorem WarmBaseAt.heldTo (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) {σx σ1 : RtState}
    {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) : HeldTo m₀ S σ1 T sc m1 :=
  .of_at hx h rfl (fun _ hq ↦ ⟨.inr (.inl (.inl hq)), hole_isSome W.hole (fixedByte_isSome W.image hq)⟩)
    (fun b hb _ hq ↦ (warmFlat_off W.image W.poolReady (.inl hq)).2.2 b (mem_warm.mp hb).1) hs W.cells

/-- **`WarmAt`** before the first dispatch. -/
theorem WarmBaseAt.at (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) {σx σ1 : RtState} {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem) (hla1 : LiveApart σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) :
    WarmAtStart cold m₀ S σ1 T pool wp cell tb sc m1 := by
  have hit : WarmFlat tb T sc (tb + addrOf inTaskDtpoffLabel) := .inr (.inr (.inl (inRange_self (by decide))))
  have hF : (warmHold σ₀ tb T pool wp sc m₀.dmem).F (tb + addrOf inTaskDtpoffLabel) := .inr (.inl hit)
  obtain ⟨h1, -, h3⟩ := warmFlat_off W.image W.poolReady hit
  have hn := hole_isSome W.hole h1
  exact {
    ready := poolReady_held hla W.poolReady (warmHold_held W.image hla W.poolReady W.hole) h hla1
    tables := gPowTables_held hT W.image W.poolReady rfl hla h
    inTask := W.inTask.of_agree fun _ hi ↦
      h.same _ (.inr (.inl (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))))
    hole := fun q hq ↦ by
      rw [h.same q (.inl hq)]
      exact h.hole q (.inl hq) hq
    image := W.heldTo hx h hs
    cellOff := ⟨⟨h.own _ hF hn, fun e he hin ↦ by
        by_cases hL : e ∈ (warmHold σ₀ tb T pool wp sc m₀.dmem).L
        · exact h3 e (mem_warm.mp hL).1 hin
        · exact h.not_live he hL hF hin⟩,
      fun hq ↦ hx.stack _ hF (hs _ (.inl hq)), fun hq ↦ hx.stack _ hF (hs _ (.inr hq))⟩
    cellScr := fun i hi hin ↦ by
      by_cases h0 : 0 < i
      · exact W.threads i h0 hi hin
      · obtain rfl : i = 0 := by omega
        rw [W.tbs, W.offEq] at hin
        unfold scratchCell at hin
        rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from W.image.loader.scratch] at hin
        exact W.image.held.cellsApart (scratchDtpoffLabel, scratchCellBytes) (by decide +kernel) (inTaskDtpoffLabel, 1)
          (by decide +kernel) (by decide +kernel) _ hin (inRange_self (by decide)) }

variable {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
  {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {σ : RtState} {mx : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The error exits before the build**: the return of a run with unconstrained reads; or directive 112, on the path
that returns `WitnessOutOfRange`, with `H` held. -/
def FrontErr (H : HoldSet) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block))
    (rt : Runtime) (S k : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (mx : MachineData) (st : MachineState) : Prop :=
  (e.unconstrainedReads ≠ [] ∧ st.pc = retOf mx ∧ rspOf st.data = rspOf mx + 8#64 ∧ HoleKept mx st.data ∧
    ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ mx st.data) ∨
  (st.pc = Host.addrOf (k + 112) ∧ ∃ d, At69 mx d ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data)

/-- **`front_cut_to` for any step relation** `tr` with the stretch's two walks and its one call. -/
theorem front_cut_leg {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {d : MachineData} (hW : WalksAt tr (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code k Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hlay : CallsIn tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (k + 104)) Stp)
     (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hu : e.unconstrainedReads = [])
    (hA : At69 mx d) (hw : PowLens d)
    (hlo : ∀ r, ProverX64V3Clmul.DispKit.CallOrStop Stp (Kraken.label! layoutOfLabel) (LayoutEntry rt S k d r) (LayoutBack rt S d r)) :
    Eventually tr (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧
        LayoutOfFragHeldErr (warmHold σ₀ tb T pool wp sc m₀.dmem) rt (S + 8) σ d st.data) ∨ Stp st)
      ⟨d, Host.addrOf (k + 69)⟩ := by

  obtain ⟨hpre, hH, hO, -⟩ := h
  obtain ⟨a, B, hh, hun, -⟩ := headPre_of hX hpre
  -- the bytes read again after the build are held too
  have hcall : ∀ r ∈ lateObjs mx, ∃ r' ∈ [(reg mx .rsi, 216), (reg mx .r8, 48)], ∀ q, InRange r.1 r.2 q →
      InRange r'.1 r'.2 q := fun r hr ↦ by
    simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨_, List.mem_cons_self, fun q hq ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      dsimp only at hi ⊢
      rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun q hq ↦ hq⟩
  have hobj : ∀ q, InRegions (lateObjs mx) q → ¬ σ.own q ∧ ¬ scratchRet mx (S + hF.P + 8) q ∧
      ¬ (warmHold σ₀ tb T pool wp sc m₀.dmem).F q := fun q ⟨r, hr, hq⟩ ↦ by
    obtain ⟨r', hr', hx⟩ := hcall r hr
    obtain ⟨i, hi, rfl⟩ := range_offset (hx q hq)
    have hc := hpre.1.2.2.2.2.2.2.2.2.2.2.2 r' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
      rcases hr' with rfl | rfl <;> simp)
    refine ⟨(hc.2.2 i hi).1, (hc.2.2 i hi).2, fun hf ↦ ?_⟩
    refine hO.range (b := r') ?_ _ hf (inRange_offset hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
    rcases hr' with rfl | rfl <;> simp
  have hmap : ∀ q, InRegions (lateObjs mx) q → (mx.dmem.get? q).isSome := fun q ⟨r, hr, hq⟩ ↦
    BarFix.mapped (hM r hr).1 hq
  have hhole : HoleUnmapped mx.dmem := fun q hq ↦ by
    rw [hH.same q (.inl hq)]
    exact hH.hole q (.inl hq) hq
  have hH' := hH.add (E := InRegions (lateObjs mx)) (fun q hq ↦ hole_isSome hhole (hmap q hq)) hmap
    (fun q hq ↦ (hobj q hq).1) (fun q ⟨r, hr, hq⟩ ↦ ((hM r hr).2.2 q hq).1) (fun q hq ↦ (hobj q hq).2.1)
    fun l hl i hi ⟨r, hr, hq⟩ ↦ (hM r hr).2.1 l hl i hi hq
  refine Eventually.monoR (layout_cut_leg hp hW hW' hlay (Nat.le_refl _) hlo hw hh hA (hA.layoutPre hh hL) hH'
    (W.holdsLayout.add hH.same) (W.holdsFormat.add hH.same) fun o ho q hq hf ↦ ?_) fun st hs ↦ ?_
  · simp only [cutObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rcases ho with rfl | rfl | rfl <;> dsimp only at hi hf
    · have hin : InRange (reg mx .rdi) 296 (Statement.Commit.off (reg mx .rdi) i) := inRange_offset (by omega)
      rcases hf with hf | ⟨r, hr, hx⟩
      · exact hO.range (b := (reg mx .rdi, 296)) (by simp) _ hf hin
      · exact ((hM r hr).2.2 _ hx).2.2.1 hin
    · rcases hf with hf | ⟨r, hr, hx⟩
      · rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
        exact hO.range (b := (reg mx .rsi, 216)) (by simp) _ hf (inRange_offset (by omega))
      · exact ((hM r hr).2.2 _ hx).2.1 (inRange_offset hi)
    · have hin : InRange (reg mx .rdx) 296 (Statement.Commit.off (reg mx .rdx) 24 + BitVec.ofNat 64 i) := by
        rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega)
      rcases hf with hf | ⟨r, hr, hx⟩
      · exact hO.range (b := (reg mx .rdx, 296)) (by simp) _ hf hin
      · exact ((hM r hr).2.2 _ hx).2.2.2 hin
  · rcases hs with ⟨hpc, σ1, hok, hH1'⟩ | ⟨hpc, he⟩ | hs
    · obtain ⟨bs, hrt, hr⟩ := id hok
      have hH1 := hH1'.drop hH.toHeld
      have hs : ∀ q, scratch st.data (S + 8) q ∨ Fragment.InFrag st.data 2888 q → scratchRet mx (S + hF.P + 8) q :=
        fun q hq ↦ hA.stack hh hrt.1 (Nat.le_refl _) hq
      exact .inl ⟨hpc, σ1, {
        head := hA
        reads := by rw [hh.at_.urLen, hun, hu]; rfl
        layout := hok
        warm := W.at hT hla hH hH1 hrt.2.1.2.1 hs
        held := hH1
        flat := fun q hq ↦ .inr (.inl hq)
        poolIn := fun q hq ↦ warm_pool W.poolReady hH1 hq
        frameOff := fun q hq hf ↦ hH.stack q hf (hs q (.inr hq))
        late := fun q hq ↦ ⟨hH1'.same q (.inr hq), ⟨hH1'.own q (.inr hq) (hole_isSome hhole (hmap q hq)),
          fun e he hin ↦ by
            by_cases hL : e ∈ (warmHold σ₀ tb T pool wp sc m₀.dmem).L
            · obtain ⟨r, hr, hx⟩ := hq
              exact ((hM r hr).2.2 q hx).1 e (hH.hid e hL).1 hin
            · exact hH1'.not_live he hL (.inr hq) hin⟩,
          fun hx ↦ (hobj q hq).2.1 (hs q (.inl hx)), fun hx ↦ (hobj q hq).2.1 (hs q (.inr hx)), (hobj q hq).2.2⟩ }⟩
    · obtain ⟨σ', he, hh'⟩ := he
      exact .inr (.inl ⟨hpc, σ', he, hh'.drop hH.toHeld⟩)
    · exact .inr (.inr hs)

/-- **`front_cut` for any set `Stp` of stops of `layout_of`** at the call of this stretch (`hlo`). -/
theorem front_cut_to {Stp : MachineState → Prop} (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hu : e.unconstrainedReads = []) {d : MachineData}
    (hA : At69 mx d) (hw : PowLens d)
    (hlo : ∀ r, ProverX64V3Clmul.DispKit.CallOrStop Stp (Kraken.label! layoutOfLabel) (LayoutEntry rt S k d r) (LayoutBack rt S d r)) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧
        LayoutOfFragHeldErr (warmHold σ₀ tb T pool wp sc m₀.dmem) rt (S + 8) σ d st.data) ∨ Stp st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  front_cut_leg (walks_exe hp) (walks_exe hp) callsIn_exe W hT hla hp hX h hL hM hu hA hw hlo

/-- **`layout_of` at the call of this stretch**, with a stop that a run from `d` at 69 reaches: a failed allocation in this call (`LayoutStopAlloc`). -/
theorem layoutAlloc_ends {S Sr k : Nat} {rt : Runtime} {szs : NativeRustc.ElfWitness.Sizes} {secs : List (NativeRustc.ElfWitness.FlatSec Instr ConstExpr)} {sp sq sv : NativeRustc.ElfWitness.FlatSec Instr ConstExpr} (hlo : LayoutCall rt S Sr szs secs sp sq sv) (d : MachineData) (r : RtState) :
    ProverX64V3Clmul.DispKit.CallOrStop (fun st ↦ LayoutStopAlloc rt S k d st ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st) (Kraken.label! layoutOfLabel) (LayoutEntry rt S k d r) (LayoutBack rt S d r) :=
  callOrStop_cause (fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) (fun m hm ↦ ((layoutOf_placed_alloc hlo) r _ _ _ m hm.1).mono fun _ hs ↦ hs.imp_right .inl) fun _ hs hc ↦ ⟨r, hs, hc⟩

/-- **`front_cut` with the narrow end**: a stop is at the entry of a failed allocation, inside this call of `layout_of`. -/
theorem front_cut_alloc (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {Sl : Nat}
    (hX : HeadRepr XR) (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hu : e.unconstrainedReads = []) {d : MachineData}
    (hA : At69 mx d) (hw : PowLens d) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧
        LayoutOfFragHeldErr (warmHold σ₀ tb T pool wp sc m₀.dmem) rt (S + 8) σ d st.data) ∨ LayoutStopAlloc rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ := by
  refine (ProverX64V3Clmul.DispKit.eventually_tied (G := LayoutStopAlloc rt S k d) ((front_cut_to
    (Stp := fun st ↦ LayoutStopAlloc rt S k d st ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st) W hT hla hp hX h hL hM hu hA hw
    (layoutAlloc_ends hlo d)).mono fun _ hs ↦ or_assoc.mpr hs)).mono fun _ hs ↦ or_assoc.mp hs

/-- **From directive 69 to 118 of a warm call**: the state `d` at 69 with the warm set held, through `layout_of`, to
`At118At`; or to 112, the return of `WitnessOutOfRange`; or to a stop inside this call of `layout_of`. The premises are
those of `front_run` without the head's: `hu` and `hA` are what `prove_head` gives at 69. -/
theorem front_cut (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {Sl : Nat}
    (hX : HeadRepr XR) (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hu : e.unconstrainedReads = []) {d : MachineData}
    (hA : At69 mx d) (hw : PowLens d) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧
        LayoutOfFragHeldErr (warmHold σ₀ tb T pool wp sc m₀.dmem) rt (S + 8) σ d st.data) ∨ LayoutStopIn rt S k d st)
      ⟨d, Host.addrOf (k + 69)⟩ :=
  (front_cut_alloc W hT hla hp hX hlo h hL hM hu hA hw).mono fun _ hs ↦ hs.imp_right (.imp_right LayoutStopAlloc.cause)

/-- **`front_run` with the narrow end**: a stop is at the entry of a failed allocation, inside this call of `layout_of`. -/
theorem front_run_alloc (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hw : ∀ d, At69 mx d → PowLens d) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ d σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ∃ d, Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩ ∧ At69 mx d ∧ LayoutStopAlloc rt S k d st)
      ⟨mx, Host.addrOf k⟩ := by
  refine Eventually.bind (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim)
    (prove_head hp hp2 hdk hSf hfree C hX h.1)) fun st ⟨hs, hr⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases hs with ⟨hu, hpc, hA⟩ | hs
  swap
  · exact .done _ (.inr (.inl (.inl hs)))
  obtain rfl : pc = _ := hpc
  exact (front_cut_alloc W hT hla hp hX hlo h hL hM hu hA (hw d hA)).mono fun st hs ↦
    hs.imp (fun ⟨hpc, σ1, h1⟩ ↦ ⟨hpc, d, σ1, h1⟩) (Or.imp (fun ⟨hpc, he⟩ ↦ .inr ⟨hpc, d, hA, he⟩) fun hs ↦
        ⟨d, hr, hA, hs⟩)

/-- **From the entry of `prove_execution` to directive 118**, with the warm set held at the entry. `hL` and
`hM` are what the stages ask of the caller beside the function's precondition; `hw`: the program's and the memory's
lengths are powers of two. A stop is inside a call of `layout_of` that a possible run makes from a state `d` at 69. -/
theorem front_run (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hw : ∀ d, At69 mx d → PowLens d) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ d σ1,
        At118At cold rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ∃ d, Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩ ∧ At69 mx d ∧ LayoutStopIn rt S k d st)
      ⟨mx, Host.addrOf k⟩ :=
  (front_run_alloc W hT hla hp hp2 hdk hSf hfree hX hlo h hL hM hw).mono fun _ hs ↦ hs.imp_right
      (.imp_right fun ⟨d, h1, h2, h⟩ ↦ ⟨d, h1, h2, h.cause⟩)

end

end

#guard_axioms OodDoneAt.atOod
#guard_axioms warmAt_iff
#guard_axioms At118At.at118
#guard_axioms HeldTo.buildEnd
#guard_axioms front_cut
#guard_axioms front_cut_to
#guard_axioms layoutAlloc_ends
#guard_axioms front_cut_alloc
#guard_axioms front_run_alloc
#guard_axioms front_run

end ProverAsm.Contract.Prove.EntryImage
