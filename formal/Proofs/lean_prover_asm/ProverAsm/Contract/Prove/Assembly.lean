module

public import ProverAsm.Contract.Prove.LayoutWarm
public import ProverAsm.Contract.Prove.HoldStages
public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Commit.X64.Ood.Entry.Chain
public import ProverX64V3Clmul.Shim.ProveExec.Link
public import ProverX64V3Clmul.Shim.ProveExec.Seg
import ProverAsm.Heavy

/-!
# `cpu::prove_execution` from its entry to the commitment and `ood_sample`

**A warm state only** (`WarmBase`, `HoldWarm.lean`): the pool is set up at the state `m₀`, where the set starts. The
process's first call is NOT covered.

`prove_execution_to_build` chains the stages from the entry to directive 2656, and `prove_execution_to_ood` goes on to
3748. Each stage is a theorem of its own or a premise here:

| directives | stage | what is used |
| --- | --- | --- |
| 0 to 69 | the head | `prove_head`, `At69.layoutPre` |
| 69 to 118 | `layout_of`, the stack's size | `layoutOfFrag_held` |
| 118 to 2656 | `layout::build` | the premise `BuildStage` |
| 2656 to 3748 | the trace's drop to `ood_sample` | `commit_chain` |

`FrontLinks` has the two links between the stages: `build`, that the state at 118 is one that the build starts from, and
`commit`, that the state at 2656 is one that `commit_chain` starts from. `LateLink.lean` proves `commit`
(`at2656_of_build`); `build` is a premise.

**The state `m₀`.** `ProveExecutionHeldPre` asks that the set is still held at `prove_execution`'s entry. A dispatch
changes the pool's memory, so `m₀` must be after the last one. `WarmRestart.lean` takes `prove_execution`'s entry as
    `m₀`,
so it covers a run in which `execute_with` dispatched.

**The ends are conditional.** A run may also end in `AtStop`, any stop entry of the program. So nothing here says that a
stop is an allocation's failure, and nothing here gives `Returns`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel GPowTablesAt)
open ProverAsm.Commit.X64.Ood.Entry (OodStart OodEntry LendOff LateIn OodStop startLoc commit_chain)
open ProverAsm.Contract.Transcript (announced announcedBytes sizesOf)
open ProverAsm.Commit.X64.Keep (ImageSource commitCode jobStack commitStack)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Shim (EntryHyp frameSize)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr prove_head headPre_of)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

@[expose] public section

/-! ## The states at the stages' ends -/

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m m' : MachineData}

/-- **What a warm call has at directive 118**, where `layout::build` starts, for Prove's entry `m`: the pool and
`TABLES` ready, the dispatcher in no task, the hole unmapped, the image's bytes as at the entry; and the `IN_TASK` byte
is none of the runtime's, in no heap block, off the stack and the frame, and in no thread's `SCRATCH`. -/
structure WarmAt (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m1 : MachineData) : Prop where
  ready : PoolReady σ T pool wp cell sc m1.dmem
  tables : GPowTablesAt σ m1.dmem
  inTask : ProverAsm.Runtime.WordAt m1.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped m1.dmem
  image : HeldTo m S σ T sc m1
  cellOff : ProverAsm.Commit.X64.Keep.OffHeap σ (tb + addrOf inTaskDtpoffLabel) ∧
    ¬ scratch m1 S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ Fragment.InFrag m1 2888 (tb + addrOf inTaskDtpoffLabel)
  cellScr : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)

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
structure At118 (rt : Runtime) (H : HoldSet) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (mx d : MachineData) (σ1 : RtState) (m1 : MachineData) : Prop where
  head : At69 mx d
  reads : wordOf mx.dmem (ProverAsm.Statement.Commit.off (reg mx .rdx) 48) 8 = 0
  layout : LayoutOfFragOkAt rt S σ σ1 d m1
  warm : WarmAt m S σ1 T pool wp cell tb sc m1
  held : ProverAsm.Runtime.Held H σ1 m1.dmem
  flat : ∀ q, WarmFlat tb T sc q → H.F q
  poolIn : ∀ q, PoolMem pool wp T m1.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ1.thr i) threadBytes q) → H.F q
  frameOff : ∀ q, Fragment.InFrag m1 2888 q → ¬ H.F q
  late : ∀ q, InRegions (lateObjs mx) q → m1.dmem.get? q = mx.dmem.get? q ∧
    ProverAsm.Commit.X64.Keep.OffHeap σ1 q ∧ ¬ scratch m1 S q ∧ ¬ Fragment.InFrag m1 2888 q ∧ ¬ H.F q

/-- `BuildPostRt` for `prove_execution`, with its state `σ'` and the scratches' new lines `lines'` named
    (`BuildPostRt.toEnd`,
`BuildEnd.post`). -/
def BuildEnd (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (lines' : Nat → BitVec 64 × Nat) (a : BuildArgs) (m m' : MachineData) : Prop :=
  let loc := proveBuildLoc
  ∃ chunk, 0 < chunk ∧ rspOf m' = rspOf m ∧ m'.df = false ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    DispatchRt rt σ σ' pool wp cell T sc a.taken lines' m m' ∧
    KeptOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions a.taken p) m.dmem m'.dmem ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨
      InRegions (loc.frame m) p ∨ InRegions a.taken p ∨ InRange (addrOf gPowTablesLabel) 56 p) ∧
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
    ∀ i < 208, m'.dmem.get? (off (loc.witness m) (72 + i)) = m.dmem.get? (off (loc.layout m) i)

/-- **The state at 2656**, where `commit_chain` starts, with its premises on the state but for the image's: the
commitment's and `ood_sample`'s preconditions but for what the transcript's start gives, the trace that the code is
about to drop, what it reads until 3267, the message not at address 0; and the message's
sizes (`CommitSizes`), of which `CommitPre` has only a part. -/
structure At2656 (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (iv pi : Digest256) (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  commit : CommitPre rt S σ T pool wp cell sc startLoc msg m
  start : OodStart S σ T pool wp cell sc msg m
  trace : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n
  regions : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536))
  lend : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m
  late : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m
  msgNe : proveCommitLoc.msg m ≠ 0
  sizes : CommitSizes msg m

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

omit [Kraken.Labels] in
/-- A slot of the frame is in the frame. -/
theorem inFrag_slot {o n i : Nat} (h : o + n ≤ 2888) (hi : i < n) :
    Fragment.InFrag m 2888 (frameAt m o + BitVec.ofNat 64 i) := by
  have h1 := ProverAsm.Runtime.inRange_add (a := Fragment.fragBase m) (show o + i + 8 < 2888 + 8 by omega)
  rw [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at h1
  show InRange _ _ (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact h1

/-- **`HeldTo` at the build's end.** -/
theorem HeldTo.buildEnd {σ0 : RtState} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {m0 m1 : MachineData} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
    (h : CallImage proveImage σ0 tb off n unit R buf cap m) (hR : HeldTo m S σ T sc m0)
    (hP : PoolReady σ T pool wp cell sc m0.dmem) (ht : ∀ b ∈ a.taken, b ∈ σ.live)
    (hB : BuildEnd rt S σ σ' T pool wp cell tb sc lines' a m0 m1) : HeldTo m S σ' T { sc with lines := lines' } m1 := by
  obtain ⟨chunk, -, hr, -, -, -, hrt, -, -, -, hs, -⟩ := hB
  refine hR.build h hP ht (W := fun q ↦ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
    InRegions (proveBuildLoc.frame m0) q ∨ InRange (addrOf gPowTablesLabel) 56 q) (fun q hq hx ↦ ?_) hrt
    (hs.mono fun q hx ↦ ?_) hr
  · obtain ⟨r, hr, hin⟩ := id hq
    rcases hx with hx | ⟨s, hs, hx⟩ | hx
    · exact h.held.cellsOff r (List.mem_append_left _ hr) _
        (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hin hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      refine (hR.stack _ hq).2 ?_
      simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact inFrag_slot (o := 0) (n := 472) (by decide) hi
      · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi
    · exact h.link.off r hr (addrOf gPowTablesLabel, 56)
        (List.mem_map.mpr ⟨(gPowTablesLabel, 56), (by decide +kernel), rfl⟩) q hin hx
  · rcases hx with hx | hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inl hx)))
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr (.inr hx)))

end

section
variable [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}

/-- **`layout::build`'s contract** as this file takes it: `BuildSpec`'s conclusion for one pool. `BuildPre` asks
`PoolReady`, so it is the warm pool's. A build that also sets a cold pool up can replace it. `More` is asked beside it,
on the end's state and lines. -/
def BuildStage (rt : Runtime) (S T k : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (More : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop) : Prop :=
  ∀ σ a, FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
    (BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a)
    (fun m m' ↦ (∃ σ' lines', BuildEnd rt S σ σ' T pool wp cell tb sc lines' a m m' ∧ More σ' lines' m m') ∧
      HoleKept m m')

/-- **The two links between the stages**, for the entry `mx` of `prove_execution` with the runtime at
`σ` and Prove's entry `m`. `Known` is what the caller knows of the build's arguments besides `BuildPre`: that they are
the execution's, so that the model's `build` has a result.

- `build`: the state at 118 is one that the build starts from, at some arguments;
- `commit`: the state at 2656 is one that `commit_chain` starts from, `iv` the program's IV and `pi` the public
  input. -/
structure FrontLinks (rt : Runtime) (H : HoldSet) (m : MachineData) (S T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (σ : RtState) (mx : MachineData) (iv pi : Digest256)
    (Known : MachineData → MachineData → BuildArgs → Prop)
    (More : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop) : Prop where
  build : ∀ d σ1 m1, At118 rt H m S σ T pool wp cell tb sc mx d σ1 m1 →
    ∃ a, Known d m1 a ∧ BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1
  commit : ∀ d σ1 m1 a σ2 lines' m2, At118 rt H m S σ T pool wp cell tb sc mx d σ1 m1 → Known d m1 a →
    BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1 → BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2 →
    More σ2 lines' m1 m2 → HeldTo m S σ2 T { sc with lines := lines' } m2 → HoleUnmapped m2.dmem →
    ∃ msg p len w, At2656 rt S σ2 T pool wp cell { sc with lines := lines' } msg iv pi p len w m2

/-! ## The front: the entry to 118 -/

variable {σ₀ : RtState} {m₀ : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}

/-- **`HeldTo` before the first dispatch**, from the warm set held at `prove_execution`'s entry `mx` and here. -/
theorem WarmBase.heldTo (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) {σx σ1 : RtState}
    {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) : HeldTo m₀ S σ1 T sc m1 :=
  .of_at hx h rfl (fun _ hq ↦ ⟨.inr (.inl (.inl hq)), hole_isSome W.hole (fixedByte_isSome W.image hq)⟩)
    (fun b hb _ hq ↦ (warmFlat_off W.image W.poolReady (.inl hq)).2.2 b (mem_warm.mp hb).1) hs W.cells

/-- **`WarmAt`** before the first dispatch. -/
theorem WarmBase.at (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) {σx σ1 : RtState} {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem) (hla1 : LiveApart σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) :
    WarmAt m₀ S σ1 T pool wp cell tb sc m1 := by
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

/-- **The set is held at 69**, for a call of the code after it with its own stack. -/
theorem heldAt_69 {H : HoldSet} {Sc : Nat} {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat}
    (h : ProverX64V3Clmul.Shim.ProveExec.HeadPre rt Sc σ a B mx) (hH : HeldAt H (Sc + hF.P + 8) σ mx) {d : MachineData}
    (hA : At69 mx d) : HeldAt H (Sc + 8) σ d := by
  refine hH.inner (hH.toHeld.frame hA.same fun q hq hx ↦ hH.stack q hq
    (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in h.run hx))) fun q hq ↦ ?_
  refine hA.stack h rfl (Nat.le_refl _) ?_
  have hn := ProverX64V3Clmul.Shim.ProveExec.rsp_num h.run hA.rsp
  have hT := h.run.T
  have htop := h.run.top
  have hP : hF.P = 2936 := rfl
  have e1 := Fragment.sub_toNat (x := rspOf d) (n := Sc + 8) (by omega)
  have e2 := Fragment.sub_toNat (x := rspOf d) (n := 8) (by omega)
  unfold scratchRet at hq
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by omega)]
  omega

/-- **The error exits before the build**: the return of a run with unconstrained reads; or directive 112, on the path
that returns `WitnessOutOfRange`, with `H` held. -/
def FrontErr (H : HoldSet) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block))
    (rt : Runtime) (S k : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (mx : MachineData) (st : MachineState) : Prop :=
  (e.unconstrainedReads ≠ [] ∧ st.pc = retOf mx ∧ rspOf st.data = rspOf mx + 8#64 ∧ HoleKept mx st.data ∧
    ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ mx st.data) ∨
  (st.pc = Host.addrOf (k + 112) ∧ ∃ d, At69 mx d ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data)

/-- **From the entry of `prove_execution` to directive 118**, with the warm set held at the entry. `hL` and
`hM` are what the stages ask of the caller beside the function's precondition. -/
theorem front_run (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR) (hSl : Sl ≤ S)
    (hlo : LayoutOfImageSpec rt Sl)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ d σ1,
        At118 rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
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
  refine Eventually.bind (prove_head hp hp2 hdk hSf hfree C hX hpre) fun st hs ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases hs with ⟨hu, hpc, hA⟩ | hs
  swap
  · exact .done _ (.inr (.inl (.inl hs)))
  obtain rfl : pc = _ := hpc
  dsimp only at hA
  have hstk : ∀ {q}, Fragment.InFrag d 2888 q →
      ¬ ((warmHold σ₀ tb T pool wp sc m₀.dmem).add (InRegions (lateObjs mx)) mx.dmem).F q := fun hq hf ↦
    hH'.stack _ hf (hA.stack hh rfl (Nat.zero_le _) (.inr hq))
  have hex : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  refine (layoutOfFrag_held hp (by omega) (layoutOfSpec_hold hlo (W.holdsLayout.add hH.same)) (hA.layoutPre hh hL)
      (heldAt_69 hh hH' hA)
    (fun i hi ↦ hstk (inRange_offset hi)) fun r hr i hi hf ↦ ?_).mono fun st hs ↦ ?_
  · have hr' : r = (frameAt d 2432, 208) ∨ r = (frameAt d 480, 48) ∨ r = (reg d .r14, 16) ∨
        r = (Statement.Commit.off (reg d .rsi) 16, 8) ∨ r = (Statement.Commit.off (execAt d) 24, 224) := by
      simpa [proveLayoutOfLoc, execReads] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact hstk (inFrag_slot (o := 2432) (n := 208) (by decide) hi) hf
    · exact hstk (inFrag_slot (o := 480) (n := 48) (by decide) hi) hf
    · dsimp only at hi hf
      rw [hA.r14] at hf
      have hin : InRange (reg mx .rdi) 296 (Statement.Commit.off (reg mx .rdi) i) := inRange_offset (by omega)
      rcases hf with hf | ⟨r, hr, hx⟩
      · exact hO.range (b := (reg mx .rdi, 296)) (by simp) _ hf hin
      · exact ((hM r hr).2.2 _ hx).2.2.1 hin
    · dsimp only at hi hf
      rw [hsi] at hf
      rcases hf with hf | ⟨r, hr, hx⟩
      · rw [Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
        exact hO.range (b := (reg mx .rsi, 216)) (by simp) _ hf (inRange_offset (by omega))
      · exact ((hM r hr).2.2 _ hx).2.1 (inRange_offset hi)
    · dsimp only at hi hf
      have hin : InRange (reg mx .rdx) 296 (Statement.Commit.off (Statement.Commit.off (execAt d) 24) i) := by
        rw [hex, Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega)
      rcases hf with hf | ⟨r, hr, hx⟩
      · exact hO.range (b := (reg mx .rdx, 296)) (by simp) _ hf hin
      · exact ((hM r hr).2.2 _ hx).2.2.2 hin
  · rcases hs with ⟨hpc, σ1, hok, hH1'⟩ | ⟨hpc, he⟩ | hs
    · obtain ⟨bs, hrt, hr⟩ := id hok
      have hH1 := hH1'.drop hH.toHeld
      have hs : ∀ q, scratch st.data (S + 8) q ∨ Fragment.InFrag st.data 2888 q → scratchRet mx (S + hF.P + 8) q :=
        fun q hq ↦ hA.stack hh hrt.1 (Nat.le_refl _) hq
      exact .inl ⟨hpc, d, σ1, {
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
      exact .inr (.inl (.inr ⟨hpc, d, hA, σ', he, hh'.drop hH.toHeld⟩))
    · exact .inr (.inr hs)

/-! ## The whole -/

/-- **`prove_execution` from its entry to the build's end (2656), for a warm call**: the machine reaches 2656 with
`At2656`, for some runtime, lines and arguments of the frame, and the image's bytes as at Prove's entry; or an error
exit before the build (`FrontErr`); or a stop entry.

Premises that no theorem of the package gives: `W` and `hT` (the state that an earlier call and the loader left), `hX`
(the representation of a run), `hL` (`LayoutPre`), `hbuild` (the build's contract) and `links`. -/
theorem prove_execution_to_build (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem) (hla : LiveApart σ₀ m₀.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : LayoutOfImageSpec rt Sl) (hX : HeadRepr XR)
    {iv pi : Digest256}
    {Known : MachineData → MachineData → BuildArgs → Prop}
    {More : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hbuild : BuildStage rt (S + 8) T k pool wp cell tb sc More)
    (links : FrontLinks rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) T pool wp cell tb sc σ mx iv pi Known More)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ2 lines msg p len w,
        At2656 rt (S + 8) σ2 T pool wp cell { sc with lines := lines } msg iv pi p len w st.data ∧
        HeldTo m₀ (S + 8) σ2 T { sc with lines := lines } st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  refine Eventually.bind (front_run (C := C) W hT hla hp hp2 hdk hSf hfree hX hSl hlo h hL hM) fun st hs ↦ ?_
  rcases hs with ⟨hpc, d, σ1, h1⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m1, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at h1
  obtain ⟨a, hk, hB⟩ := links.build d σ1 m1 h1
  refine (hbuild σ1 a m1 hB).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc, ⟨σ2, lines', hE, hq⟩, hh⟩ | hs
  swap
  · exact .inr (.inr hs)
  have hlive : ∀ b ∈ a.taken, b ∈ σ1.live := fun b hb ↦
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)
  have hR := h1.warm.image.buildEnd W.image h1.warm.ready hlive hE
  obtain ⟨msg, p, len, w, hA⟩ := links.commit d σ1 m1 a σ2 lines' st.data h1 hk hB hE hq hR
    fun q hx ↦ hh q hx (h1.warm.hole q hx)
  exact .inl ⟨hpc, σ2, lines', msg, p, len, w, hA, hR⟩

/-- **`prove_execution` from its entry to the end of `ood_sample` (3748), for a warm call.** The premises are those of
`prove_execution_to_build`, the runtime's contracts, and `bcmp`'s with the direction flag. -/
theorem prove_execution_to_ood (hP : CodePlaced commitCode) (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell
    sc)
    (hT : GPowTablesAt σ₀ m₀.dmem) (hla : LiveApart σ₀ m₀.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl S0 Sw : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : LayoutOfImageSpec rt Sl) (hX : HeadRepr XR)
    {iv pi : Digest256}
    {Known : MachineData → MachineData → BuildArgs → Prop}
    {More : RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hbuild : BuildStage rt (S + 8) T k pool wp cell tb sc More)
    (links : FrontLinks rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) T pool wp cell tb sc σ mx iv pi Known More)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) PR XR rt (S + hF.P + 8)
        σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ AtOod rt (S + 8) T pool wp cell sc iv pi st.data) ∨
      FrontErr (warmHold σ₀ tb T pool wp sc m₀.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  refine Eventually.bind (prove_execution_to_build (C := C) W hT hla hp hp2 hdk hSf hfree hSl hlo hX hbuild links h
    hL hM)
    fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ2, lines, msg, p, len, w, hA, hH⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m2, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at hA hH
  have hdrop : DropTraceSpec rt (Sf + 48) :=
    ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_spec hp2 hdk hfree (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by
    rw [← W.tbs]
    exact W.poolReady.1.2.2.2.2.1
  refine (commit_chain (sc := { sc with lines := lines }) hP hp hR hbc hdrop hSw hS (by omega) W.tbs W.offEq hA.commit
    hA.start hA.trace hA.regions hA.lend hA.late (imageSource_of_held W.image hH W.tbs W.offEq hcell) hA.msgNe).mono
    fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ3, m3, pv, hst, -, -, hc, ho, hq⟩ | hs
  · exact .inl ⟨hpc, lines, msg, m2, σ3, m3, pv, hc, ho, hst.1.hole, hq⟩
  · exact .inr (.inr hs)

end

end

#guard_axioms HeldTo.buildEnd
#guard_axioms front_run
#guard_axioms prove_execution_to_build
#guard_axioms prove_execution_to_ood

end ProverAsm.Contract.Prove.EntryImage
