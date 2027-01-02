module

public import ProverAsm.Contract.Prove.ColdTopology
public import ProverAsm.Contract.Runtime.PoolSetup
public import ProverAsm.Runtime.X64.PoolInitReady
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ColdStatics
public meta import ProverAsm.Contract.Prove.ImageLists

/-!
# From a process with no pool to a pool ready for each dispatch

A dispatch in a process with no pool calls `TOPOLOGY`'s setup, and with two threads or more `POOL`'s. Between the two
the site runs its own code. The three steps:

- `topology_setup`: `TOPOLOGY`'s setup from `ColdAt` gives `ColdAt` again, with `TOPOLOGY` detected;
- `ColdAt.same`: the site's own code keeps `ColdAt`. It can write `IN_TASK`, its frame and its objects;
- `pool_setup`: `POOL`'s setup from `ColdAt` with `TOPOLOGY` detected and two threads or more gives `SetUp`. That has
  `PoolReady`, which each contract of a dispatch asks, and `PoolWarm`, the state between two dispatches.

Both setups are taken as their contracts (`TopologyInitSpec`, `PoolInitSpec`), which are the premises here.
`Once::call` runs inside them, so its contract is not a premise.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowBlocks)

@[expose] public section

/-- The objects whose values `ColdAt` states. -/
def coldObjs : List Obj := [.static (spawnMinLabel, 8), .static (minStackDlsymLabel, 8), .static (envLockLabel, 12),
  .cell (spawnHooksDtpoffLabel, 16), .static (hrkDevice, 8), .static (hrkAvail, 1), .static (hrkInsecure, 1),
  .static (poolLabel, 16), .static (globalPanicCountLabel, 8), .cell (workerIdDtpoffLabel, 8)]

section
variable [Host]

/-- **What a setup keeps**, from the runtime at `σ` in `m` to `σ'` in `m'`, where it writes the objects `os` of the
program:

- `same`: each byte of data memory that is not the runtime's, not on the setup's stack and in none of `os` is as before;
- `kept`: each byte of data memory that is not the runtime's stays data memory;
- `own`, `new`, `live`, `hole`: the runtime gains only what was unmapped, the new live blocks come from it, the old ones
  stay live, and the hole stays unmapped. -/
structure SetupKept (S : Nat) (σ σ' : RtState) (tb : BitVec 64) (os : List Obj) (m m' : MachineData) : Prop where
  same : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet m S q →
    (∀ o ∈ os, ¬ InRange (o.at tb).1 (o.at tb).2 q) → m'.dmem.get? q = m.dmem.get? q
  kept : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → (m'.dmem.get? q).isSome
  own : NoGift σ σ' m
  new : NewFromRt σ σ' m
  live : KeepsLive σ σ'
  hole : HoleKept m m'

/-- **The memory of a pool that a setup made**: the dispatcher's thread-locals and its scratch's line, and memory that
was the runtime's or unmapped before the setup and is not the runtime's after it. -/
def SetUpMem (σ σ' : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (m : MachineData)
    (q : BitVec 64) : Prop :=
  OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q ∨ InRange (lineBlock line).1 (lineBlock line).2 q ∨
    ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)

/-- **The process after `POOL`'s setup** with `T` threads, the `Pool` at `p` and the workers' array at `wp`:

- `ready`, `places`: the pool is ready for each dispatch, and where it is;
- `src`: all that its threads can write or keep is the dispatcher's scratch or number, or was the runtime's or unmapped before. So it is in `SetUpMem` (`SetUp.mem`), and the
pool is between two dispatches (`SetUp.warm`);
- `main`: the dispatcher's block is the same;
- the rest: what `LeftReady` states of the runtime, the image and the hole, and what the setup keeps. -/
structure SetUp (I : Image) (rt : Runtime) (S : Nat) (σ σ' : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (T : Nat) (p wp : BitVec 64) (m m' : MachineData) : Prop where
  ready : PoolReady σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  places : PoolPlaces σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem
  src : ∀ q, PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨
    2 ≤ T ∧ LateOwn σ' T σ'.tls q → (InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q) ∨
      InRange (lineBlock line).1 (lineBlock line).2 q ∨ ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)
  main : σ'.tls 0 = tb
  run : RtAt rt σ' m'.dmem
  file : FileAt I m'.dmem
  loader : LoaderAt I off m'
  image : ∀ r ∈ imageRegions I tb, Mapped m'.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m'.dmem
  std : StdUsable tb m'.dmem
  random : RandomStatics m'.dmem
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  kept : SetupKept S σ σ' tb (.static (poolLabel, 16) :: spawnObjs) m m'

end

end

public section

/-! ## The lists -/

private theorem pool_reads : (∀ r ∈ poolConsts, r ∈ setupImage.reads) ∧
    ∀ l ∈ poolLibcSyms ++ workerLibcSyms, l ∈ setupImage.got := by heavy_decide

private theorem pool_parts : (poolNameTemplateLabel, 0, poolNameTemplate) ∈ setupImage.parts ∧
    (minStackNameLabel, 0, minStackName) ∈ setupImage.parts ∧
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 0, topoDigits) ∈ setupImage.parts ∧
    (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 0, topoUtf8Widths) ∈ setupImage.parts := by heavy_decide

private theorem pool_slots : (topoStrWriteTable, 24, topoWriteStr) ∈ setupImage.slots ∧
    (poolOnceVtableLabel, 32, poolOnceClosureLabel) ∈ setupImage.slots ∧
    (".LCPI1071_0", 16) ∈ setupImage.aligns ∧ (hrkPathError, 4) ∈ setupImage.aligns := by heavy_decide

private theorem worker_reads : (∀ l ∈ threadTlsIndexes, l ∈ setupImage.tls) ∧
    (startVtableLabel, 32) ∈ setupImage.reads ∧ (handleVtableLabel, 40) ∈ setupImage.reads ∧
    ∀ l ∈ threadSyms, l ∈ setupImage.got := by heavy_decide

private theorem worker_slots : (startVtableLabel, 24, startCallLabel) ∈ setupImage.slots ∧
    (handleVtableLabel, 32, handleClosureLabel) ∈ setupImage.slots ∧ (dtorsKeyLabel, 8) ∈ setupImage.aligns := by
  heavy_decide

private theorem cold_sub : coldObjs ⊆ setupObjs := by heavy_decide

private theorem spawn_sub : spawnObjs ⊆ setupObjs := by heavy_decide

private theorem topo_sub : topoObjs ⊆ setupObjs := by heavy_decide

private theorem scratch_obj : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by heavy_decide

private theorem worker_obj : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by heavy_decide

private theorem inTask_obj : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by heavy_decide

private theorem start_objs : ∀ l ∈ startStatics, Obj.static l ∈ spawnObjs := by heavy_decide

section
variable [Host] {I : Image} {rt : Runtime} {σ σ' : RtState} {tb : BitVec 64} {off S : Nat}
  {line : BitVec 64 × Nat} {m m' : MachineData} {d d' : DataMem}

/-! ## The values that `ColdAt` states -/

/-- **The statics' values depend on their objects only.** -/
theorem cold_values (hag : ∀ o ∈ coldObjs, ∀ q, InRange (o.at tb).1 (o.at tb).2 q → d'.get? q = d.get? q) :
    (StdUsable tb d → StdUsable tb d') ∧ (RandomStatics d → RandomStatics d') ∧ (PoolUninit d → PoolUninit d') ∧
      (NoPanic d → NoPanic d') ∧ (ProverAsm.Runtime.WordAt d (tb + addrOf workerIdDtpoffLabel) 8 0 →
        ProverAsm.Runtime.WordAt d' (tb + addrOf workerIdDtpoffLabel) 8 0) := by
  have w : ∀ {o : Obj}, o ∈ coldObjs → ∀ {k n v : Nat}, k + n ≤ (o.at tb).2 →
      ProverAsm.Runtime.WordAt d ((o.at tb).1 + BitVec.ofNat 64 k) n v →
      ProverAsm.Runtime.WordAt d' ((o.at tb).1 + BitVec.ofNat 64 k) n v := fun ho _ _ _ hk hw =>
    hw.of_agree fun i hi => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hag _ ho _ (ProverAsm.Runtime.inRange_add (by omega))
  have w0 : ∀ {o : Obj}, o ∈ coldObjs → ∀ {n v : Nat}, n ≤ (o.at tb).2 →
      ProverAsm.Runtime.WordAt d (o.at tb).1 n v → ProverAsm.Runtime.WordAt d' (o.at tb).1 n v := fun ho _ _ hk hw =>
    hw.of_agree fun i hi => hag _ ho _ (ProverAsm.Runtime.inRange_add (by omega))
  have o1 : Obj.static (spawnMinLabel, 8) ∈ coldObjs := by decide +kernel
  have o2 : Obj.static (minStackDlsymLabel, 8) ∈ coldObjs := by decide +kernel
  have o3 : Obj.static (envLockLabel, 12) ∈ coldObjs := by decide +kernel
  have o4 : Obj.cell (spawnHooksDtpoffLabel, 16) ∈ coldObjs := by decide +kernel
  have o5 : Obj.static (hrkDevice, 8) ∈ coldObjs := by decide +kernel
  have o6 : Obj.static (hrkAvail, 1) ∈ coldObjs := by decide +kernel
  have o7 : Obj.static (hrkInsecure, 1) ∈ coldObjs := by decide +kernel
  have o8 : Obj.static (poolLabel, 16) ∈ coldObjs := by decide +kernel
  have o9 : Obj.static (globalPanicCountLabel, 8) ∈ coldObjs := by decide +kernel
  have oa : Obj.cell (workerIdDtpoffLabel, 8) ∈ coldObjs := by decide +kernel
  refine ⟨fun ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ => ⟨w0 o3 (show 4 ≤ 12 by decide) h1,
      h2.imp (w0 o2 (Nat.le_refl 8)) fun h => h.imp (w0 o2 (Nat.le_refl 8)) (w0 o2 (Nat.le_refl 8)),
      w0 o4 (show 8 ≤ 16 by decide) h3, ⟨b, hb, w o4 (k := 8) (show 8 + 1 ≤ 16 by decide) h4⟩,
      h5.imp (w0 o1 (Nat.le_refl 8)) (w0 o1 (Nat.le_refl 8))⟩,
    fun ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ => ⟨⟨a, ha, w0 o6 (Nat.le_refl 1) h1⟩, ⟨b, hb, w0 o7 (Nat.le_refl 1) h2⟩,
      h3.imp (w0 o5 (show 4 ≤ 8 by decide)) (w0 o5 (show 4 ≤ 8 by decide))⟩,
    w o8 (k := 8) (show 8 + 4 ≤ 16 by decide), w0 o9 (Nat.le_refl 8), w0 oa (Nat.le_refl 8)⟩

/-- The dispatcher's `SCRATCH` cell is one of the objects. -/
theorem scratchCell_obj (h : ScratchDtpoff off) :
    scratchCell tb off = (Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes))).1 := by
  unfold scratchCell
  rw [h]
  rfl

/-- **The dispatcher's scratch survives** a change of the runtime and of memory that keeps the cell's bytes, keeps its
line live, and takes none of the program's bytes. -/
theorem scratch_after (h : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d) (hla : LiveApart σ d)
    (hcell : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → d'.get? q = d.get? q)
    (hk : ∀ q, (d.get? q).isSome → ¬ σ.own q → (d'.get? q).isSome) (hlv : KeepsLive σ σ') (ht : σ'.tls 0 = σ.tls 0)
    (ho : ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ σ'.own q)
    (hn : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone) :
    TlsScratch σ' 1 (fun _ ↦ tb) off (fun _ ↦ line) d' := fun i hi => by
  obtain rfl : i = 0 := by omega
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h 0 Nat.one_pos
  have hc : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → (d.get? q).isSome := fun q hq =>
    BarFix.mapped h1.2.2.2.2.2.2.2.2.1 hq
  have hln : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ σ.own q := fun q hq => by
    have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
    have := hla.1 _ (h2 h0) _ hq
    rwa [eq_add_off] at this
  refine ⟨h1.of_inScratch (R := fun q => d'.get? q ≠ d.get? q) (fun q hq hm => hk q hm (hq.elim (fun hq => (h4 q hq).1)
      (hln q))) (fun q hq => Classical.not_not.mp hq) fun j hj _ e => e (hcell _ (ProverAsm.Runtime.inRange_add hj)),
    fun h0 => hlv _ (h2 h0), fun j hj hne => absurd (show 0 = j by omega) hne,
    fun q hq => ⟨ho q (hc q hq) (h4 q hq).1, (h4 q hq).2⟩, ht.trans h5,
    fun q hq => ⟨hk q (h6 q hq).1 (h6 q hq).2.1, ho q (h6 q hq).1 (h6 q hq).2.1, (h6 q hq).2.2⟩,
    fun q hq b hb hin => ?_⟩
  by_cases hb' : b ∈ σ.live
  · exact h7 q hq b hb' hin
  · exact hq.elim (fun hq => not_none_of_some (hc q hq) ((hn b hb hb' q hin).resolve_left (h4 q hq).1))
      fun hq => not_none_of_some (h6 q hq).1 ((hn b hb hb' q hin).resolve_left (h6 q hq).2.1)

/-! ## What a setup keeps -/

/-- **From the return of a call into the runtime** that writes the objects `os`. -/
theorem SetupKept.of_post {σ0 : RtState} {G : BitVec 64 → Prop} {os : List Obj} (h : RtPost rt S σ0 σ' G m m')
    (hown : σ0.own = σ.own) (hG : ∀ q, G q → ∃ o ∈ os, InRange (o.at tb).1 (o.at tb).2 q) (h1 : NoGift σ σ' m)
    (h2 : NewFromRt σ σ' m) (h3 : KeepsLive σ σ') (h4 : HoleKept m m') : SetupKept S σ σ' tb os m m' where
  same q hm ho hs hn := h.2.2.2.1 q (by
    rw [hown]
    rintro (hx | hx | hx | hx)
    · exact ho hx
    · exact hs (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · obtain ⟨o, hm', hin⟩ := hG q hx
      exact hn o hm' hin
    · exact not_none_of_some hm hx)
  kept q hm ho := h.1.2 q (by
    rw [hown]
    exact fun hx => hx.elim ho id) hm
  own := h1
  new := h2
  live := h3
  hole := h4

/-- An object that the setup does not write is as before. -/
theorem SetupKept.obj {os : List Obj} (k : SetupKept S σ σ' tb os m m') (h : ColdAt I rt σ tb off line m)
    (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m) (hI : setupImage.Sub I) (ho : os ⊆ setupObjs) {o : Obj}
    (hm : o ∈ setupObjs) (hn : o ∉ os) {q : BitVec 64} (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨a, b, c⟩ := h.byte hs (Obj.region (setupObj_in hI hm)) hq
  exact k.same q a b c fun x hx hq' =>
    obj_disjoint hl (setupObj_in hI hm) (setupObj_in hI (ho hx)) (fun e => hn (e ▸ hx)) hq hq'

/-- What the program only reads is as before. -/
theorem SetupKept.fixed {os : List Obj} (k : SetupKept S σ σ' tb os m m') (h : ColdAt I rt σ tb off line m)
    (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m) (hI : setupImage.Sub I) (ho : os ⊆ setupObjs) :
    ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq => by
  obtain ⟨a, b, c⟩ := h.byte hs (fixed_region hr) hq
  exact k.same q a b c fun x hx hq' => obj_fixed hl (setupObj_in hI (ho hx)) hr hq hq'

/-- The image's objects stay data memory, off the runtime and off the live blocks. -/
theorem SetupKept.image {os : List Obj} (k : SetupKept S σ σ' tb os m m') (h : ColdAt I rt σ tb off line m) :
    ∀ r ∈ imageRegions I tb, Mapped m'.dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun r hr => by
  obtain ⟨hm, ho⟩ := h.image r hr
  refine ⟨fun i hi => k.kept _ (hm i hi) (ho _ (ProverAsm.Runtime.inRange_add hi)).1, fun q hq => ⟨fun hx => ?_,
    fun b hb hin => ?_⟩⟩
  · exact not_taken (BarFix.mapped hm hq) (ho q hq).1 (k.own q hx)
  · by_cases hb' : b ∈ σ.live
    · exact (ho q hq).2 b hb' hin
    · exact not_taken (BarFix.mapped hm hq) (ho q hq).1 (k.new b hb hb' q hin)

theorem SetupKept.hole' {os : List Obj} (k : SetupKept S σ σ' tb os m m') (h : ColdAt I rt σ tb off line m) :
    HoleUnmapped m'.dmem := fun q hq => k.hole q hq (h.hole q hq)

/-! ## `TOPOLOGY`'s setup -/

/-- **The process still has no pool after `TOPOLOGY`'s setup.** -/
theorem ColdAt.after_topology {G : BitVec 64 → Prop} (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb)
    (hs : SetupStack I S σ tb line m) (hI : setupImage.Sub I) (hp : RtPost rt S σ σ' G m m')
    (k : SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m m') (hstd : StdUsable tb m'.dmem)
    (hrnd : RandomStatics m'.dmem) : ColdAt I rt σ' tb off line m' := by
  have hsub : Obj.static (topologyLabel, 24) :: topoObjs ⊆ setupObjs := by decide +kernel
  have hthr : σ'.tls = σ.tls := hp.2.2.2.2.2.2.1
  have hkeep : ∀ {o : Obj}, o ∈ setupObjs → o ∉ Obj.static (topologyLabel, 24) :: topoObjs → ∀ {q},
      InRange (o.at tb).1 (o.at tb).2 q → m'.dmem.get? q = m.dmem.get? q := fun hm hn _ hq =>
    k.obj h hl hs hI hsub hm hn hq
  exact {
    run := ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩
    once := ProverAsm.Runtime.WordAt.of_agree h.once fun i hi => by
      rw [show addrOf poolLabel + 8#64 + BitVec.ofNat 64 i = addrOf poolLabel + BitVec.ofNat 64 (8 + i) from
        ProverAsm.Runtime.add_ofNat_add _ 8 i]
      exact hkeep pool_obj (by decide +kernel) (ProverAsm.Runtime.inRange_add (show 8 + i < 16 by omega))
    std := hstd
    worker := h.worker.of_agree fun i hi => hkeep worker_obj (by decide +kernel) (ProverAsm.Runtime.inRange_add hi)
    threads := fun i hi => (congrFun hthr i).trans (h.threads i hi)
    scratch := scratch_after h.scratch h.run.2.1 (fun q hq => hkeep scratch_obj (by decide +kernel) (by
        rwa [scratchCell_obj h.loader.scratch] at hq)) k.kept k.live (congrFun hthr 0)
      (fun q hm ho hx => not_taken hm ho (k.own q hx)) k.new
    panic := ProverAsm.Runtime.WordAt.of_agree h.panic fun i hi =>
      hkeep panic_obj (by decide +kernel) (ProverAsm.Runtime.inRange_add hi)
    random := hrnd
    file := h.file.of_same (k.fixed h hl hs hI hsub)
    loader := h.loader.of_same (k.fixed h hl hs hI hsub)
    image := k.image h
    hole := k.hole' h }

/-! ## The site's own code -/

/-- **The site's own code keeps the state**: it changes no byte of the runtime's memory, of the runtime's GOT slots and
of the image but `IN_TASK`, and it unmaps nothing. -/
theorem ColdAt.same (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hk : Kept m.dmem m'.dmem)
    (hag : ∀ q, σ.own q ∨ (InRegions (imageRegions I tb) q ∧ q ≠ tb + addrOf inTaskDtpoffLabel) ∨
      (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) → m'.dmem.get? q = m.dmem.get? q)
    (hh : HoleUnmapped m'.dmem) : ColdAt I rt σ tb off line m' := by
  have hself : InRange ((Obj.at tb (.cell (inTaskDtpoffLabel, 1))).1) 1 (tb + addrOf inTaskDtpoffLabel) := by
    show (tb + addrOf inTaskDtpoffLabel - (tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hobj : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (inTaskDtpoffLabel, 1) → ∀ q,
      InRange (o.at tb).1 (o.at tb).2 q → m'.dmem.get? q = m.dmem.get? q := fun hm hn q hq =>
    hag q (.inr (.inl ⟨⟨_, Obj.region (setupObj_in hI hm), hq⟩, fun e =>
      obj_disjoint hl (setupObj_in hI hm) (setupObj_in hI inTask_obj) hn hq (e ▸ hself)⟩))
  have hfix : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq =>
    hag q (.inr (.inl ⟨⟨r, fixed_region hr, hq⟩, fun e =>
      obj_fixed hl (setupObj_in hI inTask_obj) hr hq (e ▸ hself)⟩))
  have hla : LiveApart σ m'.dmem := ⟨h.run.2.1.1, h.run.2.1.2.1, fun b hb =>
    ⟨fun i hi => hk _ ((h.run.2.1.2.2 b hb).1 i hi), (h.run.2.1.2.2 b hb).2⟩⟩
  have hne : ∀ o ∈ coldObjs, o ≠ .cell (inTaskDtpoffLabel, 1) := by decide +kernel
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tb) (d := m.dmem) (d' := m'.dmem) fun o ho =>
    hobj (cold_sub ho) (hne o ho)
  exact {
    run := ⟨rt.inv_frame σ _ _ h.run.1 fun p hp => hag p (.inl hp), hla,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame h.run.2.2 fun l hl' _ hi =>
        hag _ (.inr (.inr ⟨l, hl', ProverAsm.Runtime.inRange_add hi⟩))⟩
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := h.threads
    scratch := scratch_after h.scratch h.run.2.1 (fun q hq => hobj scratch_obj (by decide +kernel) q (by
        rwa [scratchCell_obj h.loader.scratch] at hq)) (fun q hm _ => hk q hm) (fun _ hb => hb) rfl (fun _ _ ho => ho)
      fun b hb hb' => absurd hb hb'
    panic := v4 h.panic
    random := v2 h.random
    file := h.file.of_same hfix
    loader := h.loader.of_same hfix
    image := fun r hr => ⟨fun i hi => hk _ ((h.image r hr).1 i hi), (h.image r hr).2⟩
    hole := hh }

/-! ## `POOL`'s setup -/

/-- What the program only reads, against what `POOL`'s setup writes. -/
theorem pool_ro (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) : Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧ ¬ InStatics (spawnStatics tb) q ∧
        ¬ InRange (addrOf poolLabel) 16 q := by
  obtain ⟨a, b, c⟩ := h.fixed_ok hl hs hr
  exact ⟨a, b, fun q hq => ⟨(c q hq).1, (c q hq).2, fixed_objs hl hI spawn_sub hr hq,
    obj_fixed hl (setupObj_in hI pool_obj) hr hq⟩⟩

/-- The regions that a worker's start only reads are fixed by the image. -/
theorem workerConsts_fixed (hI : setupImage.Sub I) :
    ∀ r ∈ workerConsts ++ (addrOf spawnHooksTlsIndexLabel, 16) :: workerLibcSyms.map (fun l ↦ (gotAddr l, 8)),
      r ∈ I.fixed := by
  obtain ⟨h1, h2, h3, -⟩ := worker_reads
  unfold workerConsts
  refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_cons.mpr
    ⟨(tls_fixed (I := I) (hI.tls (h1 spawnHooksTlsIndexLabel (by decide))) :), fun r hr => ?_⟩⟩
  · exact List.forall_mem_cons.mpr ⟨(tls_fixed (I := I) (hI.tls (h1 currentTlsIndexLabel (by decide))) :), List.forall_mem_cons.mpr
      ⟨(tls_fixed (I := I) (hI.tls (h1 workerIdTlsIndexLabel (by decide))) :), List.forall_mem_cons.mpr ⟨(reads_fixed (I := I) (hI.reads h2) :),
        List.forall_mem_cons.mpr
        ⟨(reads_fixed (I := I) (hI.reads h3) :), List.forall_mem_cons.mpr ⟨(got_fixed (I := I) (hI.got errno_got) :),
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact (got_fixed (I := I) (hI.got (pool_reads.2 l (List.mem_append_right _ hl))) :)

/-- **What a setup that spawns reads of the image.** -/
theorem poolImage_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) : SpawnHooksIndex S σ tb m ∧ PoolSlots S σ tb m ∧ PoolImage S σ tb m ∧
      WorkerImage S σ tb m := by
  obtain ⟨h1, h10⟩ := pool_reads
  obtain ⟨h2, h3, h4, h5⟩ := pool_parts
  obtain ⟨h6, -, h7, h8⟩ := pool_slots
  obtain ⟨t1, -⟩ := worker_reads
  obtain ⟨t4, t5, t6⟩ := worker_slots
  have hhook : spawnHooksTlsIndexLabel ∈ I.tls := hI.tls (t1 _ (by decide))
  obtain ⟨a, b, c⟩ := pool_ro h hl hs hI (tls_fixed (I := I) hhook :)
  refine ⟨⟨a, b, h.loader.tls _ hhook, c⟩, fun l hl' => ?_,
    ⟨fun r hr => pool_ro h hl hs hI ((reads_fixed (I := I) (hI.reads (h1 r hr)) :)),
      part_zero h.file (hI.parts h2), part_zero h.file (hI.parts h3), part_zero h.file (hI.parts h4),
      part_zero h.file (hI.parts h5), slot_at h.file hI h6, (hl.link.align _ (hI.aligns h7) :),
      (hl.link.align _ (hI.aligns h8) :)⟩,
    ⟨fun r hr => pool_ro h hl hs hI (workerConsts_fixed hI r (List.mem_append_left _ hr)),
      h.loader.tls _ (hI.tls (t1 _ (by decide))), h.loader.tls _ (hI.tls (t1 _ (by decide))),
      slot_at h.file hI t4, slot_at h.file hI t5, h.loader.got _ (hI.got errno_got),
      fun r hr => hl.link.got r (List.mem_append_left _ (workerConsts_fixed hI r hr)), (hl.link.align _ (hI.aligns t6) :)⟩⟩
  obtain ⟨-, b, c⟩ := pool_ro h hl hs hI ((got_fixed (I := I) (hI.got (h10 l hl')) :))
  exact ⟨h.loader.got l (hI.got (h10 l hl')), b, c⟩

/-- **The dispatcher at `POOL`'s setup**, from the state of the process. -/
theorem coldPool_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) {T : Nat} (ht : TopologyAt T m.dmem) :
    ColdPool S σ T tb (tb + addrOf workerIdDtpoffLabel) off line m := by
  obtain ⟨t1, t2, t3, t7⟩ := worker_reads
  have hw : (Obj.at tb (.cell (workerIdDtpoffLabel, 8))) ∈ imageRegions I tb := Obj.region (setupObj_in hI worker_obj)
  have hro : ∀ q, ThreadRo q → ∃ r ∈ I.fixed, InRange r.1 r.2 q := by
    rintro q ((⟨l, hl', hq⟩ | hq | hq) | ⟨l, hl', hq⟩)
    · exact ⟨_, (got_fixed (I := I) (hI.got (t7 l hl')) :), hq⟩
    · exact ⟨_, (reads_fixed (I := I) (hI.reads t2) :), hq⟩
    · exact ⟨_, (reads_fixed (I := I) (hI.reads t3) :), hq⟩
    · exact ⟨_, (tls_fixed (I := I) (hI.tls (t1 l hl')) :), hq⟩
  have hself : InRange ((Obj.at tb (.cell (inTaskDtpoffLabel, 1))).1) 1 (tb + addrOf inTaskDtpoffLabel) := by
    show (tb + addrOf inTaskDtpoffLabel - (tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]
    decide
  have disp : ∀ q, DispatchStatics (tb + addrOf workerIdDtpoffLabel) q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
      q = tb + addrOf inTaskDtpoffLabel → ∃ o ∈ setupObjs, o ∉ startStatics.map Obj.static ∧
        InRange (o.at tb).1 (o.at tb).2 q := by
    rintro q ((hq | hq | hq) | hq | rfl)
    · exact ⟨_, topology_obj, by decide +kernel, Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)⟩
    · exact ⟨_, pool_obj, by decide +kernel, Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)⟩
    · exact ⟨_, worker_obj, by decide +kernel, hq⟩
    · exact ⟨_, panic_obj, by decide +kernel, hq⟩
    · exact ⟨_, inTask_obj, by decide +kernel, hself⟩
  have hst : ∀ l ∈ startStatics, Obj.static l ∈ setupObjs := fun l hl' => spawn_sub (start_objs l hl')
  have hcell : ∀ q, InRange (scratchCell tb off) scratchCellBytes q →
      InRange (Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes))).1 scratchCellBytes q := fun q hq => by
    rwa [scratchCell_obj h.loader.scratch] at hq
  refine {
    topology := ht
    worker := h.worker
    cellAt := rfl
    cellNoWrap := hl.noWrap hw
    scratch := h.scratch
    cells := fun i hi => ⟨?_, fun q hq => ?_⟩
    live := h.run.2.1
    got := h.run.2.2
    prog := fun q hq => ?_
    starts := fun l hl' q hq => ?_
    keeps := fun q hq => ?_ }
  · rw [scratchCell_obj h.loader.scratch]
    exact hl.got (Obj.region (setupObj_in hI scratch_obj))
  · obtain rfl : i = 0 := by omega
    exact (hl.got hw).at_byte (hq.resolve_right fun hx => absurd hx.1 (Nat.lt_irrefl 0))
  · have key : ∃ r ∈ imageRegions I tb, InRange r.1 r.2 q := by
      rcases hq with hq | hq | hq | hq | ⟨l, hl', hq⟩
      · obtain ⟨o, ho, -, hin⟩ := disp q (.inl hq)
        exact ⟨_, Obj.region (setupObj_in hI ho), hin⟩
      · obtain ⟨o, ho, -, hin⟩ := disp q (.inr (.inl hq))
        exact ⟨_, Obj.region (setupObj_in hI ho), hin⟩
      · obtain ⟨o, ho, -, hin⟩ := disp q (.inr (.inr hq))
        exact ⟨_, Obj.region (setupObj_in hI ho), hin⟩
      · obtain ⟨r, hr, hin⟩ := hro q hq
        exact ⟨r, fixed_region hr, hin⟩
      · exact ⟨_, Obj.region (setupObj_in hI (hst l hl')), hq⟩
    obtain ⟨r, hr, hin⟩ := key
    exact ⟨(h.byte hs hr hin).1, (h.byte hs hr hin).2.1⟩
  · have off' : ∀ {q'}, (DispatchStatics (tb + addrOf workerIdDtpoffLabel) q' ∨
        InRange (addrOf globalPanicCountLabel) 8 q' ∨ q' = tb + addrOf inTaskDtpoffLabel) → q' ≠ q := by
      rintro _ hx rfl
      obtain ⟨o, ho, hn, hin⟩ := disp _ hx
      exact obj_disjoint hl (setupObj_in hI ho) (setupObj_in hI (hst l hl'))
        (fun e => hn (e ▸ List.mem_map.mpr ⟨l, hl', rfl⟩)) hin hq
    refine ⟨fun hx => off' (.inl hx) rfl, fun hx => off' (.inr (.inl hx)) rfl, fun hx => off' (.inr (.inr hx)) rfl,
      fun hx => ?_⟩
    obtain ⟨r, hr, hin⟩ := hro q hx
    exact obj_fixed hl (setupObj_in hI (hst l hl')) hr hin hq
  · have key : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .static (poolLabel, 16) → o ∉ spawnObjs →
        InRange (o.at tb).1 (o.at tb).2 q → ¬ ProverAsm.Runtime.scratch m S q ∧ ¬ PoolInitWrites T tb q :=
      fun ho h1 h2 hin => ⟨fun hx => (h.byte hs (Obj.region (setupObj_in hI ho)) hin).2.2
          (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)), fun hx => hx.elim
        (fun hx => obj_disjoint hl (setupObj_in hI ho) (setupObj_in hI pool_obj) h1 hin hx)
        fun hx => obj_objs hl hI ho spawn_sub h2 hin (spawnStatics_eq ▸ hx.2)⟩
    rcases hq with hq | hq | hq | hq
    · exact key topology_obj (by decide +kernel) (by decide +kernel)
        (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
    · exact key worker_obj (by decide +kernel) (by decide +kernel) hq
    · exact key scratch_obj (by decide +kernel) (by decide +kernel) (hcell q hq)
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
      have hlv := (h.scratch 0 Nat.one_pos).2.1 h0
      refine ⟨fun hx => (hs.off q (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))).2.2 hq, fun hx => ?_⟩
      have key : ∃ r ∈ imageRegions I tb, InRange r.1 r.2 q := by
        rcases hx with hx | ⟨-, hx⟩
        · exact ⟨_, Obj.region (setupObj_in hI pool_obj), hx⟩
        · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tb) ▸ hx)
          exact ⟨_, Obj.region (setupObj_in hI (spawn_sub ho)), hin⟩
      obtain ⟨r, hr, hin⟩ := key
      exact ((h.image r hr).2 q hin).2 _ hlv hq

/-- **The precondition of `POOL`'s setup** in a process with no pool, `TOPOLOGY` detected. -/
theorem poolPre_of_cold (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) {T : Nat} (ht : TopologyAt T m.dmem) (hT : T < 2 ^ 64) : PoolInitPre rt S σ T tb off m := by
  obtain rfl := h.main
  have hc := coldPool_of h hl hs hI ht
  have hp : (addrOf poolLabel, 16) ∈ imageRegions I (σ.tls 0) := Obj.region (setupObj_in hI pool_obj)
  have htp : (addrOf topologyLabel, 24) ∈ imageRegions I (σ.tls 0) := Obj.region (setupObj_in hI topology_obj)
  have hpn : (addrOf globalPanicCountLabel, 8) ∈ imageRegions I (σ.tls 0) := Obj.region (setupObj_in hI panic_obj)
  have hwk := Obj.region (tb := σ.tls 0) (setupObj_in hI worker_obj)
  have t24 : ∀ q, InRange (addrOf topologyLabel) topoBytes q → InRange (addrOf topologyLabel) 24 q := fun q hq =>
    Nat.lt_of_lt_of_le hq (by decide)
  have p16 : ∀ q, InRange (addrOf poolLabel) poolStaticBytes q → InRange (addrOf poolLabel) 16 q := fun q hq =>
    Nat.lt_of_lt_of_le hq (by decide)
  have hv : (poolOnceVtableLabel, 32, poolOnceClosureLabel) ∈ setupImage.slots := pool_slots.2.1
  obtain ⟨i1, i2, i3, i4⟩ := poolImage_of h hl hs hI
  have hsep : PoolInitSep S σ m := by
    refine ⟨?_, fun q hq => ⟨(h.byte hs htp (t24 q hq)).2.2, (h.byte hs htp (t24 q hq)).2.1, fun hx =>
        obj_disjoint hl (setupObj_in hI topology_obj) (setupObj_in hI pool_obj) (by decide +kernel)
          (t24 q hq) (p16 q hx)⟩,
      fun q hq => (h.byte hs hp (p16 q hq)).2.1, fun q hq => ⟨(h.byte hs hpn hq).2.2, (h.byte hs hpn hq).2.1, fun hx =>
        obj_disjoint hl (setupObj_in hI panic_obj) (setupObj_in hI pool_obj) (by decide +kernel)
          hq (p16 q hx)⟩⟩
    have h24 : NoWrap (addrOf topologyLabel) 24 := hl.noWrap htp
    unfold NoWrap topoBytes at *
    omega
  have hst : ∀ R, (∀ o ∈ spawnObjs, ∀ q, InRange (o.at (σ.tls 0)).1 (o.at (σ.tls 0)).2 q → ¬ R q) →
      StaticsReady S σ (spawnStatics (σ.tls 0)) R m := fun R hR => by
    rw [spawnStatics_eq]
    exact staticsReady_of h hl hs hI spawn_sub (by decide +kernel) hR
  refine ⟨h.rtPre hs, rfl, h.threads, fun q hq => ⟨(h.byte hs hwk hq).1, (h.byte hs hwk hq).2.1,
      fun l hl' hx => (hc.starts l hl' q hx).1 (.inr (.inr hq))⟩, ht, hT, h.once, h.panic, hsep,
    onceVtable_of h hl hs hI hv pool_obj (by decide), (h.image _ hp).1, hl.noWrap hp,
    fun q hq => ⟨(h.byte hs hp hq).2.2, (h.byte hs hp hq).2.1⟩, hl.got hp,
    fun _ => ⟨h.loader.cxa, h.loader.scratch, h.std, hst _ fun o ho q hq hx => ?_,
      i1, i2, i3, i4⟩, errnoSlot_of h hl hs hI, errno_apart hl hI pool_obj, hs.df,
    hs.align⟩
  rcases hx with hx | hx | hx | hx
  · exact obj_disjoint hl (setupObj_in hI pool_obj) (setupObj_in hI (spawn_sub ho))
      (ne_of_list ho (by decide +kernel)) hx hq
  · exact obj_disjoint hl (setupObj_in hI topology_obj) (setupObj_in hI (spawn_sub ho))
      (ne_of_list ho (by decide +kernel)) hx hq
  · exact obj_disjoint hl (setupObj_in hI panic_obj) (setupObj_in hI (spawn_sub ho))
      (ne_of_list ho (by decide +kernel)) hx hq
  · exact obj_fixed hl (setupObj_in hI (spawn_sub ho)) ((slot_fixed (I := I) (hI.slots hv) :)) hx hq

end

/-- A static that a set-up writes is one of the setups' objects. -/
theorem setupStatic_obj [Host] {tb q : BitVec 64} (h : SetupStatic tb q) : ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := by
  rcases h with h | h
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (topoStatics_eq (tb := tb) ▸ h)
    exact ⟨o, topo_sub ho, hin⟩
  · obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := tb) ▸ h)
    exact ⟨o, spawn_sub ho, hin⟩

/-- **`PoolPlaces` after the setup.** `hs`: the statics that a set-up writes are the program's. -/
theorem PoolPlaces.of_setup [Host] {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb cell p wp : BitVec 64} {line : BitVec 64 × Nat}
    {m m' : MachineData} (hc : ColdPool S σ T tb cell off line m) (h : PoolSetUp rt S σ σ' T tb p wp off m m') (hst : StartApart σ' T σ'.tls)
    (hs : ∀ q, SetupStatic tb q → (m.dmem.get? q).isSome ∧ ¬ σ.own q) :
    PoolPlaces σ' T p wp cell (setUpScratches σ' off line) m'.dmem where
  start := hst
  lines i hi q hq := by
    have hq : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1 (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hq
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have hq : InRange (lineBlock line).1 (lineBlock line).2 q := hq
      have hl : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
      have hb := (hc.scratch 0 Nat.one_pos).2.1 hl
      have e : (lineBlock line).1 + BitVec.ofNat 64 (q - (lineBlock line).1).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have h1 := hc.live.1 _ hb _ hq
      have h2 := (hc.live.2.2 _ hb).1 _ hq
      rw [e] at h1 h2
      exact ⟨fun hx => not_taken h2 h1 (h.fresh q (.inl hx)).1, fun j j0 hj hx => not_taken h2 h1 (h.fresh q (.inr ⟨j, j0, hj, hx⟩)).1⟩
    · rw [ite_eq_right (by omega)] at hq
      exact absurd hq (no_line q)
  cells i h0 hi q hq hp := by
    have hp : PoolProg (σ'.tls 0) cell q := hp
    rw [h.main] at hp
    obtain ⟨h1, h2⟩ := hc.prog q hp
    exact not_taken h1 h2 ((h.workers i h0 hi).2.1 q hq).1
  words i h0 hi q hq hx := by
    have hx : SetupStatic (σ'.tls 0) q := hx
    rw [h.main] at hx
    obtain ⟨h1, h2⟩ := hs q hx
    exact not_taken h1 h2 (hq.elim (fun hq ↦ ((h.workers i h0 hi).2.1 q hq).1) fun hq ↦ ((h.workers i h0 hi).2.2.1 q hq).1)

/-- **What `POOL`'s setup leaves** in a process with no pool, `TOPOLOGY` detected with two threads or more: the pool ready for each dispatch. -/
theorem SetUp.of_post [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat} {σ σ' : RtState} {T : Nat}
    {p wp : BitVec 64} {m m' : MachineData} (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) (h2 : 2 ≤ T) (ht : TopologyAt T m.dmem) (hq : PoolInitPost rt S off σ T m m' σ' p wp) :
    SetUp I rt S σ σ' tb off line T p wp m m' := by
  obtain rfl := h.main
  have hc := coldPool_of h hl hs hI ht
  obtain ⟨hpost, hmain, hg, hk, hpool, hal, hcl, hstd, hfr, hlive, hw, ⟨hsta, hthr⟩, hh, hn, hids⟩ := hq
  have su : PoolSetUp rt S σ σ' T (σ.tls 0) p wp off m m' :=
    ⟨hpost, hmain, hk, hn, hpool, hal, hcl, hfr, hlive, hw, hthr, hids⟩
  have hready := poolReady_of_init hc su
  have hsub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel
  have k : SetupKept S σ σ' (σ.tls 0) (.static (poolLabel, 16) :: spawnObjs) m m' :=
    .of_post hpost rfl (fun q hq => hq.elim (fun hq => ⟨_, List.mem_cons_self, hq⟩) fun hq => by
      obtain ⟨o, ho, hin⟩ := inStatics_objs (spawnStatics_eq (tb := σ.tls 0) ▸ hq.2)
      exact ⟨o, List.mem_cons_of_mem _ ho, hin⟩) hg hn hk hh
  have hrnd : RandomStatics m'.dmem := by
    have w0 : ∀ {o : Obj}, o ∈ setupObjs → o ∉ Obj.static (poolLabel, 16) :: spawnObjs → ∀ {n v : Nat},
        n ≤ (o.at (σ.tls 0)).2 → ProverAsm.Runtime.WordAt m.dmem (o.at (σ.tls 0)).1 n v →
          ProverAsm.Runtime.WordAt m'.dmem (o.at (σ.tls 0)).1 n v := fun hm hn' _ _ hle hw' =>
      hw'.of_agree fun i hi => k.obj h hl hs hI hsub hm hn' (ProverAsm.Runtime.inRange_add (by omega))
    obtain ⟨⟨a, ha, r1⟩, ⟨b, hb, r2⟩, r3⟩ := h.random
    have o5 : Obj.static (hrkDevice, 8) ∈ setupObjs := by decide +kernel
    have o6 : Obj.static (hrkAvail, 1) ∈ setupObjs := by decide +kernel
    have o7 : Obj.static (hrkInsecure, 1) ∈ setupObjs := by decide +kernel
    exact ⟨⟨a, ha, w0 o6 (by decide +kernel) (Nat.le_refl 1) r1⟩, ⟨b, hb, w0 o7 (by decide +kernel) (Nat.le_refl 1) r2⟩,
      r3.imp (w0 o5 (by decide +kernel) (show 4 ≤ 8 by decide)) (w0 o5 (by decide +kernel) (show 4 ≤ 8 by decide))⟩
  refine {
    ready := hready
    places := .of_setup hc su hsta fun q hq => by
      obtain ⟨o, ho, hin⟩ := setupStatic_obj hq
      have hb := h.byte hs (Obj.region (setupObj_in hI ho)) hin
      exact ⟨hb.1, hb.2.1⟩
    src := fun q hq => ?_
    main := hmain
    run := ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩
    file := h.file.of_same (k.fixed h hl hs hI hsub)
    loader := h.loader.of_same (k.fixed h hl hs hI hsub)
    image := k.image h
    hole := k.hole' h
    std := hstd h2
    random := hrnd
    saved := hpost.1.1
    kept := k }
  have word : ∀ i < T, ThreadWord σ'.tls i q → (InRange (scratchCell (σ.tls 0) off) scratchCellBytes q ∨ InRange (σ.tls 0 + addrOf workerIdDtpoffLabel) 8 q) ∨
      InRange (lineBlock line).1 (lineBlock line).2 q ∨ ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q) := fun i hi hx => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have hx := hx.resolve_right fun hx => absurd hx.1 (Nat.lt_irrefl 0)
      rw [hmain] at hx
      exact .inl (.inr hx)
    · have := (hw i h0 hi).2.2.1 q hx
      exact .inr (.inr ⟨this.1, this.2.2.1⟩)
  rcases hq with hq | hq | ⟨i, hi, hq⟩ | ⟨-, hq⟩
  · exact .inr (.inr ⟨(hfr q (.inl hq)).1, (hfr q (.inl hq)).2.1⟩)
  · obtain ⟨r, hr, hin⟩ := hq
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · have hin : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q := hin
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [hmain] at hin
        exact .inl (.inl hin)
      · have := (hw i h0 hi).2.1 q hin
        exact .inr (.inr ⟨this.1, this.2.1⟩)
    · obtain rfl := List.mem_singleton.mp hr
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inr (.inl hin)
      · have hin : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1
          (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hin
        rw [ite_eq_right (by omega)] at hin
        exact absurd hin (no_line q)
  · exact word i hi hq
  · rcases hq with ⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨i, h0, hi, hq⟩
    · have := hfr q (.inr ⟨i, h0, hi, hq⟩)
      exact .inr (.inr ⟨this.1, this.2.1⟩)
    · exact word i hi (.inr ⟨h0, l, hl', hq⟩)
    · exact word i hi (.inl hq)

/-- **The pool's bytes after the setup** are in `SetUpMem`. -/
theorem SetUp.mem [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat} {σ σ' : RtState} {T : Nat}
    {p wp : BitVec 64} {m m' : MachineData} (su : SetUp I rt S σ σ' tb off line T p wp m m') {q : BitVec 64}
    (hq : PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨ 2 ≤ T ∧ LateOwn σ' T σ'.tls q) : SetUpMem σ σ' tb off line m q :=
  (su.src q hq).imp_left fun hq => hq.elim .inl fun hq => .inr (.inl hq)

/-- **The pool's bytes after the setup are off what no dispatch writes**, if `TABLES`' buffers were live before it and are none of the dispatcher's line: the setup's
new memory was the runtime's or unmapped, and the image is neither. -/
theorem SetUp.still_off [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat} {σ σ' : RtState} {T : Nat}
    {p wp : BitVec 64} {m m' : MachineData} (su : SetUp I rt S σ σ' tb off line T p wp m m') (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hs : HasStatics I)
    (hg : ∀ b ∈ gPowBlocks m'.dmem, b ∈ σ.live) (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m'.dmem) q) {q : BitVec 64}
    (hq : PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨ 2 ≤ T ∧ LateOwn σ' T σ'.tls q) : ¬ Still tb m'.dmem q := by
  have obj : ∀ {o : Obj}, o.In I → o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) → o ≠ .cell (workerIdDtpoffLabel, 8) → ¬ InRange (o.at tb).1 (o.at tb).2 q := by
    intro o ho h1 h2 hin
    have hi := h.image _ (Obj.region (tb := tb) ho)
    have hoff := (hi.2 q hin)
    rcases su.src q hq with (hq | hq) | hq | ⟨hq, -⟩
    · rw [scratchCell_obj h.loader.scratch] at hq
      exact obj_disjoint hl ho (setupObj_in hI (o := .cell (scratchDtpoffLabel, scratchCellBytes)) (by decide +kernel)) h1 hin hq
    · exact obj_disjoint hl ho (setupObj_in hI (o := .cell (workerIdDtpoffLabel, 8)) (by decide +kernel)) h2 hin hq
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
      exact hoff.2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hq
    · exact not_taken (BarFix.mapped hi.1 hin) hoff.1 hq
  rintro (⟨b, hb, hin⟩ | ⟨l, hl', hin⟩ | hin)
  · have hlv := hg b hb
    rcases su.src q hq with hq | hq | ⟨hq, -⟩
    · obtain ⟨o, ho, ho'⟩ : ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q := by
        rcases hq with hq | hq
        · rw [scratchCell_obj h.loader.scratch] at hq
          exact ⟨.cell (scratchDtpoffLabel, scratchCellBytes), by decide +kernel, hq⟩
        · exact ⟨.cell (workerIdDtpoffLabel, 8), by decide +kernel, hq⟩
      exact ((h.image _ (Obj.region (setupObj_in hI ho))).2 q ho').2 b hlv hin
    · exact hline q hq ⟨b, hb, hin⟩
    · have e : b.1 + BitVec.ofNat 64 (q - b.1).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have h1 := h.run.2.1.1 b hlv _ hin
      have h2 := (h.run.2.1.2.2 b hlv).1 _ hin
      rw [e] at h1 h2
      exact not_taken h2 h1 hq
  · exact obj (o := .static l) (hs.statics l hl') nofun nofun hin
  · exact obj (o := .cell (spawnHooksDtpoffLabel, 16)) hs.hooks (by decide +kernel) (by decide +kernel) hin

/-- **The pool after the setup is between two dispatches**, under the same conditions. -/
theorem SetUp.warm [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat} {σ σ' : RtState} {T : Nat}
    {p wp : BitVec 64} {m m' : MachineData} (su : SetUp I rt S σ σ' tb off line T p wp m m') (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) (hs : HasStatics I)
    (hg : ∀ b ∈ gPowBlocks m'.dmem, b ∈ σ.live) (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m'.dmem) q) :
    PoolWarm σ' tb (tb + addrOf workerIdDtpoffLabel) off (SetUpMem σ σ' tb off line m) m'.dmem :=
  ⟨T, p, wp, setUpScratches σ' off line, su.main, rfl, su.ready, fun _ => su.places, fun _ hq => ⟨su.mem hq, su.still_off h hl hI hs hg hline hq⟩⟩

/-! ## The two setups on a host -/

section
variable [Host] {I : Image} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {line : BitVec 64 × Nat}

/-- **`TOPOLOGY`'s setup** in a process with no pool: it returns with `num_threads()` some `T`, and still no pool, or
it comes to one of its named ends. -/
theorem topology_setup (hspec : TopologyInitSpec rt S tb) (hl : ImageLink I tb) (hI : setupImage.Sub I) (σ : RtState) :
    ∀ m, (ColdAt I rt σ tb off line m ∧ SetupStack I S σ tb line m ∧
        (ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem)) → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' T, ColdAt I rt σ' tb off line st.data ∧ TopologyAt T st.data.dmem ∧ T < 2 ^ 64 ∧ SameThreads σ σ' ∧
        (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧
        SetupKept S σ σ' tb (.static (topologyLabel, 24) :: topoObjs) m st.data) ∨ TopologyInitEnd AtStop st)
      ⟨m, Kraken.label! topologyInitLabel⟩ := by
  rintro m ⟨h, hs, ht⟩
  obtain rfl := h.main
  refine (hspec σ m (topologyPre_of_cold h hl hs hI ht)).mono
    fun st hst => hst.imp_left fun ⟨h1, h2, hq⟩ => ⟨h1, h2, ?_⟩
  obtain ⟨σ', T, hp, hg, hk, htop, hT, hh, hn, hstd, hrnd⟩ := hq
  have k : SetupKept S σ σ' (σ.tls 0) (.static (topologyLabel, 24) :: topoObjs) m st.data :=
    .of_post hp rfl (fun q hq => hq.elim (fun hq => ⟨_, List.mem_cons_self, hq⟩) fun hq => by
      obtain ⟨o, ho, hin⟩ := inStatics_objs (topoStatics_eq (tb := σ.tls 0) ▸ hq)
      exact ⟨o, List.mem_cons_of_mem _ ho, hin⟩) hg hn hk hh
  exact ⟨σ', T, h.after_topology hl hs hI hp k hstd hrnd, htop, hT, hp.2.2.2.2.2.2, hp.1.1, k⟩

/-- **`POOL`'s setup** in a process with no pool, `TOPOLOGY` detected with two threads or more: it returns with the pool
ready for each dispatch (`SetUp`), or comes to one of its named ends. -/
theorem pool_setup (hspec : PoolInitSpec rt S tb off) (hl : ImageLink I tb) (hI : setupImage.Sub I) (σ : RtState)
    {T : Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) :
    ∀ m, (ColdAt I rt σ tb off line m ∧ SetupStack I S σ tb line m ∧ TopologyAt T m.dmem) → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' p wp, SetUp I rt S σ σ' tb off line T p wp m st.data) ∨ PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st)
      ⟨m, Kraken.label! poolInitLabel⟩ := by
  rintro m ⟨h, hs, ht⟩
  refine (poolInitSpec_iff.mp hspec σ T m (poolPre_of_cold h hl hs hI ht hT)).mono fun st hst =>
    hst.imp_left fun ⟨h1, h2', σ', p, wp, hq⟩ => ⟨h1, h2', σ', p, wp, .of_post h hl hs hI h2 ht hq⟩

end

end

#guard_axioms ColdAt.same
#guard_axioms topology_setup
#guard_axioms poolPre_of_cold
#guard_axioms pool_setup

end ProverAsm.Contract.Prove.EntryImage
