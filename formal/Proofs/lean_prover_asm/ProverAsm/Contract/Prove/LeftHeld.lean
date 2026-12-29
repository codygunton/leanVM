module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Contract.Prove.Assembly
public import ProverAsm.Contract.Prove.ImageStages
public import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Heavy

/-!
# The first two error exits of a warm call leave the state that the next call needs

`LeftCore` (`ReturnsWarm.lean`) is what a call must establish at its return. Here is its proof for the code of
`cpu::prove_execution` up to its first two error exits:

- **exit A**, the run has unconstrained reads: the return of `prove_execution` (`prove_head_left`);
- **exit B**, `WitnessOutOfRange`: directive 112, before the call of `drop_glue::<Layout>` and the frees
  (`layoutErr_left`).

`ReadyAt` is the ready state with its memory safe, the image off the heap and the hole unmapped. `ReadyAt.step` carries
it over one piece of the run (`RunSeg`), and `ReadyAt.of_entry` gives it at Prove's entry. `leftCore_of_exit` puts the
piece before `prove_execution` and the piece to the exit together.

**Open premises.**

- The piece from Prove's entry to `prove_execution`'s, with `ReadyAt` there: `start` and `execute_with`.
  `ReadyAt.start` takes the first from the clauses of `StartPostLive` for a statics memory `SM`, and one more: the
  random
  keys' statics are usable after the call. `execute_with`'s contract does not say where a new live block comes from
  (`NewLiveFrom`), nor that the hole stays unmapped.
- The piece from the return of `prove_execution` to Prove's return: the frees and the writes of `cpu::prove` and
  `leanvm_prover_prove`. For exit B also `ReadyAt` across the code from 112 to the return of `prove_execution`, whose
  run and postcondition `range_return` (`RangeExit.lean`) gives.
- `layout_of`'s contract is at the runtime `leftRt`, not at `rt`. `leftRt` does not hold the image's bytes, which
  `layout_of` reads, so `layoutOfSpec_hold` (`LayoutHeld.lean`) does not give this contract.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr headPre_of head_spec all_sub scratch_ret frame_in)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb cell : BitVec 64} {off n unit : Nat}
  {R M Z : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m m' : MachineData}

/-- The byte `q` is in one of the statics whose values a call reads. -/
def ReadyByte (q : BitVec 64) : Prop := ∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 q

/-- **The ready state of a warm pool, with what makes it last, but for the hole**: its memory `M` safe and data memory,
Prove's image and the dispatcher's thread-locals mapped and off the runtime and the heap. -/
structure ReadyOff (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (m : MachineData) : Prop where
  ready : ReadyState σ tb cell off M m.dmem
  warm : PoolWarm σ tb cell off M m.dmem
  safe : MemSafe proveImageAll σ M
  map : ∀ p, M p → (m.dmem.get? p).isSome
  image : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  live : LiveApart σ m.dmem

/-- `ReadyOff`, and the hole unmapped. -/
structure ReadyAt (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (m : MachineData) : Prop
    extends ReadyOff σ tb cell off M m where
  hole : HoleUnmapped m.dmem

/-- A byte of the image is none that the runtime or a heap block can come to hold. -/
theorem ReadyOff.not_src (h : ReadyOff σ tb cell off M m) {r : BitVec 64 × Nat}
    (hr : r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ SrcByte σ m q := by
  obtain ⟨h1, h2⟩ := h.image r hr
  rintro (hs | hs | ⟨b, hb, hs⟩)
  · exact (h2 q hq).1 hs
  · exact isNone_not_some hs (BarFix.mapped h1 hq)
  · exact (h2 q hq).2 b hb hs

/-- A writable static is one of the image's regions. -/
theorem static_image {l : Label × Nat} (hl : l ∈ proveImageAll.statics) :
    (addrOf l.1, l.2) ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

theorem ReadyOff.ready_src (h : ReadyOff σ tb cell off M m) {q : BitVec 64} (hq : ReadyByte q) : ¬ SrcByte σ m q := by
  obtain ⟨l, hl, hq⟩ := hq
  exact h.not_src (static_image (proveImageAll_statics.statics l hl)) hq

/-- The image and the cells stay mapped and off the runtime and the heap over a piece of the run. -/
theorem ReadyOff.image_step (h : ReadyOff σ tb cell off M m) (hs : HeapSeg Z σ m σ' m') :
    ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, Mapped m'.dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun _ hr =>
  ⟨fun _ hi => (hs.offHeap (h.not_src hr (Runtime.inRange_add hi))).1, fun _ hq =>
    (hs.offHeap (h.not_src hr hq)).2⟩

/-- **The statics whose values a call reads, but for the random keys'**, which `hashmap_random_keys` may write. -/
def stepStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (spawnMinLabel, 8), (minStackDlsymLabel, 8),
    (envLockLabel, 12), (gPowTablesLabel, 56)]

/-- The byte `q` is in one of them. -/
def StepByte (q : BitVec 64) : Prop := ∃ l ∈ stepStatics, InRange (addrOf l.1) l.2 q

theorem StepByte.ready {q : BitVec 64} (h : StepByte q) : ReadyByte q :=
  have hsub : ∀ l ∈ stepStatics, l ∈ readyStatics := by decide +kernel
  h.imp fun l h => ⟨hsub l h.1, h.2⟩

/-- **The ready state survives a piece of the run** (`HeapSeg`) with the same threads that changes no byte of `M` and of
the statics of `StepByte` (`hM`, `hS`), leaves the random keys' statics usable (`hrnd`), and keeps the live blocks that
have a byte of `M` (`hk`). -/
theorem ReadyOff.step_random (h : ReadyOff σ tb cell off M m) (hs : HeapSeg Z σ m σ' m') (hthr : SameThreads σ σ')
    (hla : LiveApart σ' m'.dmem) (hM : ∀ p, M p → m'.dmem.get? p = m.dmem.get? p)
    (hS : ∀ p, StepByte p → m'.dmem.get? p = m.dmem.get? p)
    (hrnd : RandomStatics m'.dmem) (hk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → M q → b ∈ σ'.live) :
    ReadyOff σ' tb cell off M m' := by
  have hown : ∀ q, M q → ¬ σ'.own q := fun q hq ho => by
    rcases hs.own q ho with hx | hx | ⟨b, hb, hx⟩
    · exact (h.safe q hq).1 hx
    · exact isNone_not_some hx (h.map q hq)
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hla.1 b (hk b hb _ hx hq) i hi ho
  have hnew : ∀ q, M q → ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live := fun q hq b hb hx => by
    rcases hs.live b hb q hx with hy | hy | ⟨b', hb', hy⟩
    · exact absurd hy (h.safe q hq).1
    · exact (isNone_not_some hy (h.map q hq)).elim
    · exact live_eq hla (hk b' hb' q hy hq) hb hy hx ▸ hb'
  have hoff := h.image_step hs
  have hb : ∀ l ∈ stepStatics, ∀ i < l.2, m'.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun l hl _ hi => hS _ ⟨l, hl, Runtime.inRange_add hi⟩
  have htop : ∀ i < 24, m'.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) := hb (topologyLabel, 24) (by decide +kernel)
  have hgp : ∀ i < 56, m'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := hb (gPowTablesLabel, 56) (by decide +kernel)
  have hw : PoolWarm σ' tb cell off M m'.dmem := by
    obtain ⟨T, pool, wp, sc, htb, hof, hp, hpl, hin'⟩ := h.warm
    have hin := fun p hp => (hin' p hp).1
    have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q := fun h2 q hq =>
      hM q (hin q (.inl ⟨h2, .inr (.inl hq)⟩))
    have htls : ∀ i < T, ∀ q, TlsByte sc i q → M q := fun i hi q hq => by
      rcases hq with hq | hq
      · exact hin q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩))
      · exact hin q (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    have hin2 := hin'
    unfold Still at hin2
    rw [← gPowBlocks_same hgp] at hin2
    refine ⟨T, pool, wp, sc, htb, hof, ProverAsm.Runtime.PoolReady.of_agree_lines hp hthr hla (fun i hi q hq => ?_)
      (fun q hq _ => ?_) (fun i hi h0 hl => ?_) (fun b hb hx => ?_) (fun q hq ho => ?_) (fun b hb => ?_),
      fun h2 => (hpl h2).of_mem hthr fun p => (ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp, fun p hx => hin2 p ?_⟩
    · rw [hM q (htls i hi q (.inr hq))]
      exact h.map q (htls i hi q (.inr hq))
    · rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩
      · exact hM q (hin q (.inl hq))
      · exact hS q ⟨(topologyLabel, 24), by decide +kernel, Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)⟩
      · exact hS q ⟨(poolLabel, 16), by decide +kernel, Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)⟩
      · exact hM q (h.ready.thread q (.inr (.inl hq)))
      · exact hS q ⟨(globalPanicCountLabel, 8), by decide +kernel, hq⟩
      · exact hM q (htls i hi q (.inl hq))
    · have hx : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 (lineBlock (sc.lines i)).1 :=
        ProverAsm.Runtime.inRange_self (h.live.2.2 _ hl).2.2.2.2.1
      exact hk _ hl _ hx (hin _ (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩)))
    · rcases hx with ⟨q, hq, hx⟩ | ⟨i, h0, hi, rfl⟩
      · exact hk b hb q hq (hin q (.inl hx))
      · have hx : InRange (σ.thr i) threadBytes (σ.thr i) := ProverAsm.Runtime.inRange_self (by decide)
        exact hk _ hb _ hx (hin _ (.inr (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hx⟩⟩))))
    · refine absurd ho (hown q ?_)
      rcases hq with hq | ⟨i, hi, hq⟩
      · exact hin q (.inl hq)
      · exact htls i hi q hq
    · by_cases hl : b ∈ σ.live
      · exact .inl hl
      · exact .inr fun i hi q hq hx => hl (hnew q (htls i hi q hq) b hb hx)
    · rcases hx with hx | hx | hx | ⟨h2, hx⟩
      · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of harr p).mp hx)
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · refine .inr (.inr (.inr ⟨h2, ?_⟩))
        unfold LateOwn at hx ⊢
        rwa [hthr.2] at hx
  have hR := h.ready
  have hgi : (gPowTablesLabel, 56) ∈ proveImageAll.statics := proveImageAll_statics.statics _ (by decide +kernel)
  refine ⟨?_, hw, fun p hp => ⟨hown p hp, (h.safe p hp).2⟩, fun p hp => by rw [hM p hp]; exact h.map p hp, hoff, hla⟩
  exact {
    topology := by
      rcases hR.topology with h | ⟨T, hT, h⟩
      · refine .inl (h.of_agree fun i hi => ?_)
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact htop _ (by omega)
      · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi =>
          htop i (by unfold topoBytes at hi; omega)⟩
    pool := .inr hw
    starts := ⟨fun l hl => (hoff _ (static_image (proveImageAll_statics.starts l hl))).1, hR.starts.noWrap,
      fun p ⟨l, hl, hp⟩ => (hoff _ (static_image (proveImageAll_statics.starts l hl))).2 p hp⟩
    tables := gPowTables_carry hR.tables (fun i hi => ((hoff _ (static_image hgi)).2 _ (Runtime.inRange_add hi)).1) hgp
      (fun b hb hl => by
        have hx : InRange b.1 b.2 b.1 := ProverAsm.Runtime.inRange_self (h.live.2.2 b hl).2.2.2.2.1
        exact hk b hl _ hx (hR.tablesMem _ ⟨b, hb, hx⟩))
      fun b hb _ q hq => hM q (hR.tablesMem q ⟨b, hb, hq⟩)
    tablesMem := fun p hp => hR.tablesMem p (by rwa [gPowBlocks_same hgp] at hp)
    panic := ProverAsm.Runtime.WordAt.of_agree hR.panic (hb (globalPanicCountLabel, 8) (by decide +kernel))
    env := hR.env.of_agree fun i hi => hb (envLockLabel, 12) (by decide +kernel) i (show i < 12 by omega)
    random := hrnd
    inTask := hR.inTask.of_agree fun _ hi => hM _ (hR.thread _ (.inr (.inr (.inl (Runtime.inRange_add hi)))))
    thread := hR.thread }

/-- `ReadyOff.step_random` for a piece that writes no static that a call reads. -/
theorem ReadyOff.step (h : ReadyOff σ tb cell off M m) (hs : HeapSeg Z σ m σ' m') (hthr : SameThreads σ σ')
    (hla : LiveApart σ' m'.dmem) (hM : ∀ p, M p → m'.dmem.get? p = m.dmem.get? p)
    (hS : ∀ p, ReadyByte p → m'.dmem.get? p = m.dmem.get? p)
    (hk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → M q → b ∈ σ'.live) : ReadyOff σ' tb cell off M m' := by
  refine h.step_random hs hthr hla hM (fun p hp => hS p hp.ready) ?_ hk
  have hb : ∀ l ∈ readyStatics, ∀ i < l.2, m'.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun l hl _ hi => hS _ ⟨l, hl, Runtime.inRange_add hi⟩
  have hdev : ∀ i < 4, m'.dmem.get? (addrOf hrkDevice + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf hrkDevice + BitVec.ofNat 64 i) := fun i hi =>
    hb (hrkDevice, 8) (by decide +kernel) i (show i < 8 by omega)
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb', h2⟩, h3⟩ := h.ready.random
  exact ⟨⟨a, ha, h1.of_agree (hb (hrkAvail, 1) (by decide +kernel))⟩,
    ⟨b, hb', h2.of_agree (hb (hrkInsecure, 1) (by decide +kernel))⟩,
    h3.imp (fun h => h.of_agree hdev) fun h => h.of_agree hdev⟩

/-- **`ReadyAt` survives a piece of the run** (`RunSeg`), as `ReadyOff` does. -/
theorem ReadyAt.step (h : ReadyAt σ tb cell off M m) (hs : RunSeg Z σ m σ' m') (hthr : SameThreads σ σ')
    (hla : LiveApart σ' m'.dmem) (hM : ∀ p, M p → m'.dmem.get? p = m.dmem.get? p)
    (hS : ∀ p, ReadyByte p → m'.dmem.get? p = m.dmem.get? p)
    (hk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → M q → b ∈ σ'.live) : ReadyAt σ' tb cell off M m' :=
  ⟨h.toReadyOff.step hs.toHeapSeg hthr hla hM hS hk, hs.holeUnmapped h.hole⟩

/-- The buffers of a built `TABLES` are live. -/
theorem gPow_live {d : DataMem} (h : GPowTablesAt σ d) {b : BitVec 64 × Nat} (hb : b ∈ gPowBlocks d) : b ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := h
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  · rcases hst with h3 | ⟨-, hv⟩
    · rw [h3.2] at h0
      cases h0
    rw [gPowBlocks_built h0] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨bf, cp, hc, hq, -, -, hl, -⟩ := hv k (List.mem_range.mp hk)
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hq).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hl
  · rw [gPowBlocks_none h0] at hb
    cases hb

/-- **`ReadyAt` at Prove's entry**, for the bytes of `M` that are data memory: from the clauses of `WarmPre`, for a warm
pool. -/
theorem ReadyAt.of_entry (h : CallImage proveImageAll σ tb off n unit R buf cap m)
    (hr : ReadyState σ tb cell off M m.dmem)
    (hw : PoolWarm σ tb cell off M m.dmem) (hs : MemSafe proveImageAll σ M) (hla : LiveApart σ m.dmem)
    (hh : HoleUnmapped m.dmem) : ReadyAt σ tb cell off (fun p => M p ∧ (m.dmem.get? p).isSome) m := by
  obtain ⟨T, pool, wp, sc, htb, hof, hP, hpl, hin⟩ := hw
  have hT1 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  have hcell : ∀ l ∈ proveImageAll.locals, ∀ q, InRange (tb + addrOf l.1) l.2 q → (m.dmem.get? q).isSome :=
    fun l hl q hq => BarFix.mapped (h.held.cells _ (List.mem_map.mpr ⟨l, hl, rfl⟩)).1 hq
  have hth : ∀ p, OwnThread tb cell off p → (m.dmem.get? p).isSome := by
    rintro p (hp | hp | hp | hp)
    · exact (PoolReady.tlsByte hP hT1 (.inl (by rw [htb, hof]; exact hp))).1
    · exact (PoolReady.tlsByte hP hT1 (.inr (.inl (hP.1.2.2.2.2.1 ▸ hp)))).1
    · exact hcell _ proveImageAll_statics.inTask p hp
    · exact hcell _ proveImageAll_statics.hooks p hp
  have hpool : ∀ p, PoolMem pool wp T m.dmem p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p → (m.dmem.get? p).isSome := by
    rintro p (⟨hT, hq⟩ | ⟨r, hr, hq⟩ | ⟨i, hi, hq⟩ | ⟨hT, ⟨i, h0, hi, hq⟩ | ⟨i, h0, hi, hq⟩⟩)
    · obtain ⟨h1, h2, h3, -⟩ := hP.1.2.2.2.2.2.2.1 hT
      rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
      · exact live_isSome hla h1 hq
      · exact live_isSome hla h2 hq
      · exact live_isSome hla (h3 i hi ho).1 (inRange_parker hq)
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (PoolReady.tlsByte hP hi (.inl hq)).1
      · obtain rfl := List.mem_singleton.mp hr
        exact BarFix.mapped (hP.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.1 hq
    · exact (PoolReady.tlsByte hP hi (.inr hq)).1
    · rcases hq with hq | hq
      · exact live_isSome hla ((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1 hq
      · exact (PoolReady.tlsByte hP hi (.inr (.inr ⟨h0, hq⟩))).1
    · exact (PoolReady.tlsByte hP hi (.inr (.inl hq))).1
  have hgp : ∀ p, InRegions (gPowBlocks m.dmem) p → (m.dmem.get? p).isSome := fun p ⟨b, hb, hp⟩ =>
    live_isSome hla (gPow_live hr.tables hb) hp
  have hw' : PoolWarm σ tb cell off (fun p => M p ∧ (m.dmem.get? p).isSome) m.dmem :=
    ⟨T, pool, wp, sc, htb, hof, hP, hpl, fun p hp => ⟨⟨(hin p hp).1, hpool p hp⟩, (hin p hp).2⟩⟩
  exact {
    ready := { hr with
      pool := .inr hw'
      tablesMem := fun p hp => ⟨hr.tablesMem p hp, hgp p hp⟩
      thread := fun p hp => ⟨hr.thread p hp, hth p hp⟩ }
    warm := hw'
    safe := fun p hp => hs p hp.1
    map := fun _ hp => hp.2
    image := fun r hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(h.held.held r hx).1, fun q hq => ⟨((h.held.held r hx).2 q hq).1, ((h.held.held r hx).2 q hq).2.1⟩⟩
      · exact ⟨(h.held.cells r hx).1, fun q hq => ⟨((h.held.cells r hx).2 q hq).1, ((h.held.cells r hx).2 q hq).2.1⟩⟩
    live := hla
    hole := hh }

/-- **`LeftCore` at the return `mr`**, from Prove's entry `m0` with the runtime at `σ0`: `h1` is the piece to
`prove_execution`'s entry `m`, `h2` the piece from there to the return, and `Fd` are the blocks that it frees.

`hown`, `hnone`, `hF`: the runtime's memory at `m`, the bytes that are unmapped there and the freed blocks come from the
runtime's memory at `m0`, from `M0`, or from bytes that were unmapped. -/
theorem leftCore_of_exit {σ0 : RtState} {m0 mr : MachineData} {M0 Z' : BitVec 64 → Prop} {Fd : HeapBlock → Prop}
    (h1 : RunSeg Z σ0 m0 σ m) (h2 : RunSeg Z' σ m σ' mr) (hR : ReadyAt σ' tb cell off M mr) (hrt : RtAt rt σ' mr.dmem)
    (hsrc : ∀ p, σ'.own p → Source σ m Fd p) (hown : ∀ p, σ.own p → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    (hnone : ∀ p, (m.dmem.get? p).isNone → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    (hF : ∀ b, Fd b → ∀ p, InRange b.1 b.2 p → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone)
    (hmem : ∀ p, M p → σ0.own p ∨ M0 p ∨ (m0.dmem.get? p).isNone) :
    LeftCore proveImageAll rt σ0 σ' tb cell off M0 M m0 mr where
  run := hrt
  ready := hR.ready
  safe := hR.safe
  image := hR.image
  hole := hR.hole
  own p hp := by
    rcases hsrc p hp with hx | hx | ⟨b, hb, hx⟩
    · exact hown p hx
    · exact hnone p hx
    · exact hF b hb p hx
  mem := hmem
  live b hb p hp := by
    rcases h1.src (h2.live b hb p hp) with hx | hx | hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr hx))
    · exact .inl hx

/-! ## `start` -/

/-- What `start` writes itself: its stack, its result at `res`, the two words at `w` of the output, and the statics
memory `SM` of its contract. -/
def StartZ (S : Nat) (res w : BitVec 64) (SM : BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m S q ∨ InRange res 296 q ∨ InRange w 16 q ∨ SM q

/-- **The ready state over the call of `start`**, from the clauses of its contract for a statics memory `SM`: it draws a
hash map's random keys, so it may write their statics. `hrnd`: they are usable after it, as `hashmap_random_keys` leaves
them. `hl`, `hn`, `hh`: what the call leaves live, where a new block comes from, and the hole (`StartPostLive`). -/
theorem ReadyAt.start {res w : BitVec 64} {SM : BitVec 64 → Prop} (h : ReadyAt σ tb cell off M m)
    (hp : ProverX64V3Clmul.Shim.RtPostW rt S σ σ' (fun p => InRange res 296 p ∨ InRange w 16 p ∨ SM p) m m')
    (hl : KeepsLive σ σ') (hn : ∀ l ∈ σ'.live, l ∈ σ.live ∨ ∀ i < l.2, σ.own (l.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (l.1 + BitVec.ofNat 64 i)).isNone) (hh : HoleKept m m') (hrnd : RandomStatics m'.dmem)
    (hZ : ∀ q, StartZ S res w SM m q → ¬ M q ∧ ¬ StepByte q) :
    ReadyAt σ' tb cell off M m' ∧ RunSeg (StartZ S res w SM m) σ m σ' m' ∧
      ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := by
  obtain ⟨⟨⟨-, hk⟩, -, hla, hs, -, -, hthr⟩, hown⟩ := hp
  have hseg : RunSeg (StartZ S res w SM m) σ m σ' m' := by
    refine .of_clauses (W := fun _ => False) (fun q hq => (hown q hq).imp_right .inl) (fun b hb => ?_) hk
      (fun q hq => hq.elim .inl False.elim) (hs.mono fun q hq => ?_) (fun q hq => hq.elim) hh
    · refine (hn b hb).imp_right fun hx q hq => ?_
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact (hx i hi).imp_right .inl
    · rcases hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
      · exact .inr (.inl hq)
  have hsame : ∀ q, ¬ SrcByte σ m q ∨ M q → ¬ StartZ S res w SM m q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq hz => hs q fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact hq.elim (fun h => h (.inl hx)) fun hM => (h.safe q hM).1 hx
      · exact hz (.inl hx)
      · exact hz (.inr hx)
      · exact hq.elim (fun h => h (.inr (.inl hx))) fun hM => isNone_not_some hx (h.map q hM)
  exact ⟨⟨h.toReadyOff.step_random hseg.toHeapSeg hthr hla
    (fun q hq => hsame q (.inr hq) fun hz => (hZ q hz).1 hq)
    (fun q hq => hsame q (.inl (h.ready_src hq.ready)) fun hz => (hZ q hz).2 hq) hrnd fun b hb _ _ _ => hl b hb,
    hseg.holeUnmapped h.hole⟩, hseg, hown⟩

/-! ## The runtime of `layout_of`'s contract -/

/-- The hole's bytes, held. -/
def holeHold (σ : RtState) (d : DataMem) : HoldSet where
  F := InHole
  L := []
  d₀ := d
  tls := σ.tls
  thr := σ.thr

omit [Kraken.Labels] in
theorem holeHold_held (hla : LiveApart σ m.dmem) (hh : HoleUnmapped m.dmem) :
    ProverAsm.Runtime.Held (holeHold σ m.dmem) σ m.dmem where
  same _ _ := rfl
  mapped _ hq hn := absurd hq hn
  hole q hq _ := hh q hq
  own _ hq hn := absurd hq hn
  vis b hb _ _ hi hq := hole_isSome hh (live_isSome hla hb (inRange_offset (a := b.1) hi)) hq
  hid _ hb := by cases hb
  disj := hla.2.1
  threads := ⟨rfl, rfl⟩

/-- **The runtime `rt` that holds the hole's bytes, in states whose live blocks are known**: each was live in `σ`, or
its bytes were the runtime's, unmapped or in a live block at `m`. A contract at this runtime says both of its return. -/
def leftRt (rt : Runtime) (σ : RtState) (m : MachineData) : Runtime :=
  (rt.hold (holeHold σ m.dmem)).watch (NewLiveFrom σ m)

/-- `LayoutOfFragErr` for `prove_execution`, its state `σ'` named. -/
def LayoutOfFragErrAt (rt : Runtime) (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  ∃ bs, FragRt rt S σ σ' (fun p ↦ InRegions (proveLayoutOfLoc.frame m) p ∨
      InRange (proveLayoutOfLoc.result m) 16 p) m m' ∧
    NoGift σ σ' m ∧ SameThreads σ σ' ∧ RegsAt proveLayoutOfLoc.errRegs m m' ∧
    proveLayoutOfLoc.progLen m = 2 ^ (proveLayoutOfLoc.progLen m).log2 ∧
    proveLayoutOfLoc.memLen m = 2 ^ (proveLayoutOfLoc.memLen m).log2 ∧
    (∀ b ∈ bs, Fresh S σ σ' m m' b.1 b.2) ∧
    LayoutLeft σ σ' m m' (proveLayoutOfLoc.layout m) bs (proveLayoutOfLoc.layoutRs m) ∧
    Whir.maxLogStack < (proveLayoutOfLoc.layoutRs m).shape.mu ∧
    UsizeAt m'.dmem (proveLayoutOfLoc.result m) witnessOutOfRangeTag ∧
    UsizeAt m'.dmem (Statement.Commit.off (proveLayoutOfLoc.result m) 8) (proveLayoutOfLoc.layoutRs m).shape.mu

end

section
variable [Host] {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
  {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ k k2 Sf Sl S off : Nat} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {M : BitVec 64 → Prop} {m : MachineData}

/-- What `prove_execution` writes itself before its first two error exits: its stack and its result. -/
def HeadZ (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m (S + hF.P + 8) q ∨ InRange (reg m .rdi) 296 q

/-- **Exit A, the return with `UnconstrainedReads`**: the ready state is kept, and the runtime's memory comes from its
own, from unmapped bytes, and from the blocks of the run and of the lanes, which the code frees.

`hZ`, `hbl`: the stack, the result and those blocks are off `M` and off the statics that a call reads. -/
theorem prove_head_left (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hS : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hR : ReadyAt σ tb cell off M m) (hZ : ∀ q, HeadZ S m q → ¬ M q ∧ ¬ ReadyByte q)
    (hbl : ∀ b ∈ ebl ++ kbl, ∀ q, InRange b.1 b.2 q → ¬ M q) (hne : e.unconstrainedReads ≠ []) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ ∃ σ', ReadyAt σ' tb cell off M st.data ∧
      RtAt rt σ' st.data.dmem ∧ SameThreads σ σ' ∧ RunSeg (HeadZ S m) σ m σ' st.data ∧
      ∀ p, σ'.own p → Source σ m (· ∈ ebl ++ kbl) p) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨a, B, hH, hlen, hin⟩ := headPre_of hX h
  refine (head_spec hp hp2 hdk hS hfree hH).mono fun st hst ↦ ?_
  rcases hst with ⟨hu, -, -⟩ | ⟨-, hpc, -, σ', hE, -⟩
  · exact absurd (List.length_eq_zero_iff.mp (hlen.symm.trans hu)) hne
  have hF : ∀ b ∈ a.all B m.dmem (reg m .rdx), b ∈ ebl ++ kbl ∧ b ∈ σ.live := fun b hb ↦
    have hg := (all_sub a B m.dmem _).subset hb
    ⟨(hin b).mp hg, hH.run.live b hg⟩
  have hB : ∀ q, ProverX64V3Clmul.KeccakGkr.InBlocks (a.all B m.dmem (reg m .rdx)) q → SrcByte σ m q :=
    fun q ⟨b, hb, hq⟩ ↦ .inr (.inr ⟨b, (hF b hb).2, hq⟩)
  have hres : ∀ q, InRange (reg m .rdi) 32 q → HeadZ S m q := fun q hq ↦
    .inr (Nat.lt_of_lt_of_le (m := 32) hq (by decide))
  have hseg : RunSeg (HeadZ S m) σ m σ' st.data := {
    own := fun q hq ↦ (hE.own q hq).imp_right fun h ↦ h.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, (hF b hb).2, h⟩
    live := fun b hb q hq ↦ .inr (.inr ⟨b, hE.old b hb, hq⟩)
    gone := fun q hq ↦ by
      by_cases hx : σ.own q ∨ ProverX64V3Clmul.KeccakGkr.InBlocks (a.all B m.dmem (reg m .rdx)) q
      · exact hx.elim .inl (hB q)
      · by_cases hs : (m.dmem.get? q).isSome
        · exact (isNone_not_some hq (hE.post.1.2 q hx hs)).elim
        · exact .inr (.inl (by simpa using hs))
    same := hE.post.2.2.2.1.mono fun q hq ↦ by
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (.inl (scratch_ret hq))))
      · exact .inr (.inr (.inr (hres q hq)))
      · exact (hB q hq).heap
      · exact .inr (.inl hq)
    hole := hE.hole }
  have hsame : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ HeadZ S m q →
      ¬ ProverX64V3Clmul.KeccakGkr.InBlocks (a.all B m.dmem (reg m .rdx)) q → st.data.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 h3 h4 ↦ hE.post.2.2.2.1 q fun hq ↦ by
      rcases hq with hq | hq | (hq | hq) | hq
      · exact h1 hq
      · exact h3 (.inl (scratch_ret hq))
      · exact h3 (hres q hq)
      · exact h4 hq
      · exact isNone_not_some hq h2
  have hblM : ∀ q, M q → ¬ ProverX64V3Clmul.KeccakGkr.InBlocks (a.all B m.dmem (reg m .rdx)) q := fun q hq ⟨b, hb, hx⟩ ↦
    hbl b (hF b hb).1 q hx hq
  refine ⟨hpc, σ', hR.step hseg hE.post.2.2.2.2.2.2 hE.post.2.2.1
    (fun q hq ↦ hsame q (hR.safe q hq).1 (hR.map q hq) (fun hz ↦ (hZ q hz).1 hq) (hblM q hq)) (fun q hq ↦ ?_)
    (fun b hb q hq hM ↦ hE.keeps b hb fun hx ↦ hblM q hM ⟨b, hx, hq⟩),
    ⟨hE.post.2.1, hE.post.2.2.1, hE.post.2.2.2.2.2.1⟩, hE.post.2.2.2.2.2.2, hseg, fun p hp ↦
      (hE.own p hp).imp_right fun h ↦ h.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, (hF b hb).1, h⟩⟩
  have hns := hR.ready_src hq
  refine hsame q (fun h ↦ hns (.inl h)) ?_ (fun hz ↦ (hZ q hz).2 hq) fun h ↦ hns (hB q h)
  by_contra hx
  exact hns (.inr (.inl (by simpa using hx)))

/-- **Exit B, directive 112 on the path that returns `WitnessOutOfRange`**: the ready state is kept, and the runtime is
given nothing. The blocks of the layout are live there: the code from 112 frees them.

`hlo` is `layout_of`'s contract at the runtime `leftRt`. `hu`: the run has no unconstrained reads. -/
theorem layoutErr_left (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hS : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : ∀ d, At69 m d → LayoutOfSpec (leftRt rt σ d) Sl) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hL : LayoutPre (S + hF.P + 8) σ m) (hR : ReadyAt σ tb cell off M m)
    (hZ : ∀ q, HeadZ S m q → ¬ M q ∧ ¬ ReadyByte q) (hu : e.unconstrainedReads = []) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 118) ∨
      (st.pc = Host.addrOf (k + 112) ∧ ∃ d σ', At69 m d ∧ LayoutOfFragErrAt rt (S + 8) σ σ' d st.data ∧
        ReadyAt σ' tb cell off M st.data ∧ RtAt rt σ' st.data.dmem ∧ SameThreads σ σ' ∧
        RunSeg (HeadZ S m) σ m σ' st.data ∧ ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∨ AtStop st)
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨a, B, hH, hlen, -⟩ := headPre_of hX h
  refine Eventually.bind (head_spec hp hp2 hdk hS hfree hH) fun st hst ↦ ?_
  rcases hst with ⟨-, hpc, hA⟩ | ⟨h0, -⟩
  swap
  · exact absurd (hlen.trans (by rw [hu]; rfl)) h0
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at hA
  have hstk : ∀ q, scratch d (S + 8) q ∨ Fragment.InFrag d 2888 q → scratchRet m (S + hF.P + 8) q := fun q hq ↦
    hA.stack hH rfl (Nat.le_refl _) hq
  -- the state at 69
  have hseg1 : RunSeg (HeadZ S m) σ m σ d := hA.seg hH fun _ hq ↦ .inl hq
  have hns : ∀ q, ReadyByte q ∨ M q → ¬ HeadZ S m q := fun q hq hz ↦
    hq.elim (hZ q hz).2 (hZ q hz).1
  have hfr : ∀ q, InRange (rspOf m - BitVec.ofNat 64 hF.P) hF.P q → HeadZ S m q := fun q hq ↦
    .inl (scratch_ret (frame_in hH.run hq))
  have hla1 : LiveApart σ d.dmem := ⟨hR.live.1, hR.live.2.1, fun b hb ↦
    ⟨fun i hi ↦ hA.kept _ ((hR.live.2.2 b hb).1 i hi), (hR.live.2.2 b hb).2⟩⟩
  have hR1 : ReadyAt σ tb cell off M d := hR.step hseg1 ⟨rfl, rfl⟩ hla1
    (fun q hq ↦ hA.same q fun hx ↦ hns q (.inr hq) (hfr q hx))
    (fun q hq ↦ hA.same q fun hx ↦ hns q (.inl hq) (hfr q hx)) fun _ hb _ _ _ ↦ hb
  -- `layout_of` at the runtime `leftRt`
  have hpre := hA.layoutPre hH hL
  have hmapS : ∀ q, scratchRet m (S + hF.P + 8) q → (d.dmem.get? q).isSome := fun q hq ↦
    hA.kept q (ProverX64V3Clmul.KeccakGkr.stackOk_mapped h.1.1.1 hq)
  have hh0 : ProverAsm.Runtime.Held (holeHold σ d.dmem) σ d.dmem := holeHold_held hla1 hR1.hole
  have hrtp := hpre.2.2.2.1
  have hheld : HeldAt (holeHold σ d.dmem) (S + 8) σ d := ⟨hh0,
    fun q hq hs ↦ hole_isSome hR1.hole (ProverX64V3Clmul.KeccakGkr.stackOk_mapped hrtp.1 hs) hq,
    fun l hl i hi hq ↦ hole_isSome hR1.hole ((hrtp.2.2.2.2.1.1 l hl).1.1 i hi) hq⟩
  have hslot : ∀ {o n i : Nat}, o + n ≤ 2888 → i < n → ¬ InHole (frameAt d o + BitVec.ofNat 64 i) := fun h1 h2 ↦
    hole_isSome hR1.hole (hmapS _ (hstk _ (.inr (inFrag_slot h1 h2))))
  have hpre1 : LayoutOfFragPre (rt.hold (holeHold σ d.dmem)) (S + 8) (σ.hold (holeHold σ d.dmem)) proveLayoutOfLoc d :=
    layoutOfFragPre_hold hpre hheld
      (fun i hi ↦ hole_isSome hR1.hole (hmapS _ (hstk _ (.inr (inRange_offset hi))))) fun r hr i hi ↦ by
        rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact hslot (o := 2432) (n := 208) (by decide) hi
          · exact hslot (o := 480) (n := 48) (by decide) hi
          · exact hole_isSome hR1.hole (hpre.2.2.2.2.2.1 i hi)
        · exact hole_isSome hR1.hole (hpre.2.2.2.2.1 r hr i hi)
  have hpre2 : LayoutOfFragPre (leftRt rt σ d) (S + 8) (σ.hold (holeHold σ d.dmem)) proveLayoutOfLoc d := by
    obtain ⟨p1, p2, p3, ⟨q1, q2, q3⟩, p4⟩ := hpre1
    exact ⟨p1, p2, p3, ⟨q1, ⟨q2, fun b hb ↦ .inl (mem_hold.mp hb).1⟩, q3⟩, p4⟩
  refine (ProverAsm.Layout.X64.Frag.layoutOfFrag_spec hp (leftRt rt σ d) (S + 8) Sl (by omega) (hlo d hA) _ d
    hpre2).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc, -⟩ | ⟨hpc, σw, bs, ⟨f0, ⟨⟨f1, hN⟩, f2, f3⟩, f4⟩, hng, hth, h2, h3, h4, h5, h6, h7⟩ | hs
  · exact .inl hpc
  swap
  · exact .inr (.inr hs)
  obtain ⟨r, rfl, hf, hh⟩ := fragRt_unhold (rt := rt) ⟨f0, ⟨f1, f2, f3⟩, f4⟩ hheld
  have hng' : NoGift σ r d := noGift_unhold hng hheld hh
  have hth' : SameThreads σ r := hth
  have hN' : NewLiveFrom σ d r := fun b hb ↦ hN b (mem_hold.mpr ⟨hb, List.not_mem_nil⟩)
  have hW : ∀ q, InRegions (proveLayoutOfLoc.frame d) q ∨ InRange (proveLayoutOfLoc.result d) 16 q → HeadZ S m q := by
    rintro q (⟨r', hr, hq⟩ | hq)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have hall : ∀ s ∈ [(0, 144), (152, 40), (200, 2688)], s.1 + s.2 ≤ 2888 := by decide
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact .inl (hstk _ (.inr (inFrag_slot (hall s hs) hi)))
    · refine .inr ?_
      have hq : InRange (reg d .r14) 16 q := hq
      rw [hA.r14] at hq
      exact Nat.lt_of_lt_of_le (m := 16) hq (by decide)
  have hseg2 : RunSeg (HeadZ S m) σ d r st.data := layoutOf_seg hf hng' (fun q hq ↦ .inl (hstk q (.inl hq))) hW hN'
    fun q hq hn ↦ by rw [hh.same q hq]; exact hn
  have hsame : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome → ¬ HeadZ S m q → st.data.dmem.get? q = d.dmem.get? q :=
    fun q h1 h2 h3 ↦ hf.2.2.2.2.2 q fun hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact h1 hq
      · exact h3 (.inl (hstk q (.inl hq)))
      · exact isNone_not_some hq h2
      · exact h3 (hW q hq)
  have hR2 : ReadyAt r tb cell off M st.data := hR1.step hseg2 hth' hf.2.1.2.1
    (fun q hq ↦ hsame q (hR1.safe q hq).1 (hR1.map q hq) (hns q (.inr hq)))
    (fun q hq ↦ by
      have hs := hR1.ready_src hq
      refine hsame q (fun h ↦ hs (.inl h)) ?_ (hns q (.inl hq))
      by_contra hx
      exact hs (.inr (.inl (by simpa using hx))))
    fun b hb _ _ _ ↦ hf.2.2.1 b hb
  refine .inr (.inl ⟨hpc, d, r, hA, ⟨bs, hf, hng', hth', h2, h3, h4, fun b hb ↦ fresh_unhold (h5 b hb) hh, ?_⟩, hR2,
    hf.2.1, hth', hseg1.trans hseg2, fun p hp ↦ (hng' p hp).imp_right fun hx ↦ ?_⟩)
  · exact ⟨layoutLeft_unhold h6 hheld, h7⟩
  · by_contra hs
    exact isNone_not_some hx (hA.kept p (by simpa using hs))

end

end

#guard_axioms ReadyOff.step_random
#guard_axioms ReadyOff.step
#guard_axioms ReadyAt.start
#guard_axioms ReadyAt.step
#guard_axioms ReadyAt.of_entry
#guard_axioms leftCore_of_exit
#guard_axioms prove_head_left
#guard_axioms layoutErr_left

end ProverAsm.Contract.Prove.EntryImage
