module

public import ProverAsm.Contract.Prove.BuildReady
public import ProverAsm.Contract.Prove.BuildArgsAt
import ProverAsm.Heavy

/-!
# The regions of `BuildPre` where `layout::build` starts

The facts on memory that `BuildPre` needs at directive 118, from the warm set,
    the image and the frame. `BuildEntry.lean`
proves `BuildPre` from them. The regions of `BuildPre` are of four kinds: the caller's (`CallerByte`),
    the image's (`FixedByte`), `IN_TASK`, and
`TABLES` with its two buffers. Each is off what a dispatch uses, off the scratches, the stack and the frame (`RegIn`).

**Open.** `BuildLink`, on the linked file; `PoolPlaced` and `TablesBuilt`, on the warm state. The writer of the first
is the check of the linked file (as for `CommitLink`), that of the others the pool's set-up and `start`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.TranscriptTier (rcSize)
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-! ## The read-only regions -/

/-- The tables that the build and its callees read. -/
def buildTs : List (Label × List UInt8) :=
  buildTables ++ blockLanesTables ++ runRodata ++ Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables

section
variable {cold : Option Nat}
variable [Kraken.Labels]

/-- The build's vtables and the `tls_index` of `IN_TASK`. -/
def buildVt : List (BitVec 64 × Nat) := vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The build's tables and `g_powers`' constant, which may share bytes with each other. -/
def buildRot : List (BitVec 64 × Nat) := tableRegions buildTs ++ [(addrOf gPowersConst, 16)]

/-- **The linked file's part**: the build's vtables, the `tls_index` of `IN_TASK` and the round constants are pairwise
apart, the build's tables are apart from them, and all but the `tls_index` are apart from the two vtables that a pool's
thread reads at its start. -/
structure BuildLink : Prop where
  pair : (buildVt ++ [(TranscriptTier.rcAddr, rcSize)]).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2
  tables : ∀ t ∈ buildRot, ∀ r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)], Apart t.1 t.2 r.1 r.2
  starts : ∀ r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot,
    ∀ v ∈ ([(addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] : List (BitVec 64 × Nat)),
      Apart r.1 r.2 v.1 v.2

omit [Kraken.Labels] in
theorem buildTs_mem {t : Label × List UInt8} (ht : t ∈ buildTs) : t ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold buildTs at ht
  unfold proveOnlyAll
  simp only [List.mem_append] at ht ⊢
  rcases ht with ((((h | h) | h) | h) | h) | h <;> simp only [h, true_or, or_true]

omit [Kraken.Labels] in
theorem buildTs_pos : ∀ t ∈ buildTs, 0 < t.2.length := by decide +kernel

omit [Kraken.Labels] in
theorem buildVtables_mem {v : Label × Nat} (hv : v ∈ buildVtables) : v ∈ proveImageAll.reads :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hv))

omit [Kraken.Labels] in
theorem buildVtables_pos : ∀ v ∈ buildVtables, 0 < v.2 := by decide +kernel

variable {r : BitVec 64 × Nat}

/-- The build's read-only regions but for the `tls_index` are among those that the program only reads. -/
theorem buildRo_readOnly (hr : r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot) :
    r ∈ proveImageAll.readOnly ∧ 0 < r.2 := by
  have ht : ∀ {t : Label × List UInt8}, t ∈ proveImageAll.tables →
      ((Kraken.label! t.1).toBitVec, t.2.length) ∈ proveImageAll.readOnly := fun ht ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      exact ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, buildVtables_mem hv, rfl⟩))), buildVtables_pos v hv⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨?_, show 0 < rcSize by decide⟩
      have := ht rc_mem
      rwa [ProverAsm.Commit.X64.Keep.rcBytes_length] at this
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
      exact ⟨ht (buildTs_mem h), buildTs_pos t h⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨ht gPowers_mem, show 0 < 16 by decide⟩

/-- The build's read-only regions are the image's. -/
theorem buildRo_fixed (hr : r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot) : r ∈ proveImageAll.fixed ∧
    0 < r.2 := by
  have key : r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot →
      r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun h ↦
    ⟨List.mem_append_left _ (buildRo_readOnly h).1, (buildRo_readOnly h).2⟩
  simp only [buildVt, List.mem_append] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · exact key (List.mem_append_left _ (List.mem_append_left _ hr))
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨tls_fixed oodIndex_mem.1, show 0 < 16 by decide⟩
  · exact key (List.mem_append_left _ (List.mem_append_right _ hr))
  · exact key (List.mem_append_right _ hr)

/-- **What the pool's threads only read is in none of the build's read-only regions but the `tls_index`.** -/
theorem threadRo_build (hl : LinkOk proveImageAll) (hc : BuildLink) {q : BitVec 64} (hq : ThreadRo q)
    (hr : r ∈ vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot) : ¬ InRange r.1 r.2 q :=
        fun hx ↦ by
  have hro := (buildRo_readOnly hr).1
  have hnwf : ∀ {s : BitVec 64 × Nat}, s ∈ proveImageAll.fixed → NoWrap s.1 s.2 := fun hs ↦
    hl.noWrap _ (List.mem_append_left _ hs)
  have hnw : NoWrap r.1 r.2 := hnwf (List.mem_append_left _ hro)
  rcases hq with (⟨l, hl', hq⟩ | hq | hq) | ⟨l, hl', hq⟩
  · exact Fragment.not_apart hnw (hnwf (got_fixed (threadSyms_mem l hl'))) hx hq
      (hl.gotOff r (List.mem_append_left _ hro) l (List.mem_append_left _ (threadSyms_mem l hl')))
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.1)) hx hq (hc.starts r hr _ List.mem_cons_self)
  · exact Fragment.not_apart hnw (hnwf (read_fixed threadVtables_mem.2)) hx hq
      (hc.starts r hr _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact Fragment.not_apart (hnwf (tls_fixed (threadIndex_mem l hl'))) hnw hq hx
      (hl.tlsOff l (threadIndex_mem l hl') r hro)

omit [Kraken.Labels] in
theorem buildJobSlots : (∀ v ∈ buildJobVtables, (v.1, vtableCall, v.2) ∈ proveOnlyAll.slots) ∧
    ∀ v ∈ tableFillVtables, (v.1, vtableCall, v.2) ∈ proveOnlyAll.slots := by
  constructor <;> intro v hv <;> [have h : _ ∈ callSlots buildJobVtables := List.mem_map.mpr ⟨v, hv, rfl⟩;
    have h : _ ∈ callSlots tableFillVtables := List.mem_map.mpr ⟨v, hv, rfl⟩] <;>
  · unfold proveOnlyAll
    simp only [List.mem_append, h, true_or, or_true]

omit [Kraken.Labels] in
theorem tableSlots {v : TableVtable} (hv : v ∈ tableVtables) {s : Label × Nat × Label}
    (hs : s ∈ [(v.vtable, tableNCommitted, v.nCommitted), (v.vtable, tablePadding, v.padding),
      (v.vtable, tableFill, v.fill)]) : s ∈ proveOnlyAll.slots := by
  have h : s ∈ tableVtables.flatMap fun v ↦ [(v.vtable, tableNCommitted, v.nCommitted),
    (v.vtable, tablePadding, v.padding), (v.vtable, tableFill, v.fill)] := List.mem_flatMap.mpr ⟨v, hv, hs⟩
  unfold proveOnlyAll
  exact List.mem_append_right _ h

omit [Kraken.Labels] in
theorem tableVt_mem : ∀ v ∈ tableVtables, (v.vtable, 56) ∈ buildVtables := by decide +kernel

omit [Kraken.Labels] in
theorem jobVt_mem : ∀ v ∈ buildJobVtables ++ tableFillVtables, (v.1, vtableCall + 8) ∈ buildVtables := by
  decide +kernel

omit [Kraken.Labels] in
theorem initVt_mem : (gPowInitVtableLabel, 40) ∈ buildVtables ∧
    (gPowInitVtableLabel, 32, gPowInitLabel) ∈ proveImageAll.slots := by decide +kernel

omit [Kraken.Labels] in
theorem only_slots {s : Label × Nat × Label} (hs : s ∈ proveOnlyAll.slots) : s ∈ proveImageAll.slots :=
  List.mem_append_right _ hs

/-- A slot of a vtable of the build, from the image's bytes. -/
theorem vtableSlot_at (hl : LinkOk proveImageAll) {d : DataMem} (hd : FileAt proveImageAll d) (l f : Label) (o k : Nat)
    (hs : (l, o, f) ∈ proveImageAll.slots) (hk : (l, k) ∈ buildVtables) (hle : o + 8 ≤ k) :
    VtableSlotAt d (addrOf l) o (Kraken.label! f) := by
  have hw : NoWrap (addrOf l) k := hl.noWrap (addrOf l, k) (List.mem_append_left _ (read_fixed (buildVtables_mem hk)))
  refine ⟨hd.slot (l, o, f) hs, ?_⟩
  unfold NoWrap at hw ⊢
  omega

/-- The jobs' and the initializer's vtables. -/
theorem job_slots (hl : LinkOk proveImageAll) {d : DataMem} (hd : FileAt proveImageAll d) :
    VtablesAt d buildJobVtables ∧ VtablesAt d tableFillVtables ∧ GPowInitVtableAt d :=
  ⟨fun v hv ↦ vtableSlot_at hl hd v.1 v.2 vtableCall (vtableCall + 8) (only_slots (buildJobSlots.1 v hv))
      (jobVt_mem v (List.mem_append_left _ hv)) (Nat.le_refl _),
    fun v hv ↦ vtableSlot_at hl hd v.1 v.2 vtableCall (vtableCall + 8) (only_slots (buildJobSlots.2 v hv))
      (jobVt_mem v (List.mem_append_right _ hv)) (Nat.le_refl _),
    vtableSlot_at hl hd gPowInitVtableLabel gPowInitLabel 32 40 initVt_mem.2 initVt_mem.1 (by decide)⟩

/-- The tables' vtables. -/
theorem table_slots (hl : LinkOk proveImageAll) {d : DataMem}
    (hd : FileAt proveImageAll d) : TableVtablesAt d := fun v hv ↦
  ⟨vtableSlot_at hl hd v.vtable v.nCommitted tableNCommitted 56 (only_slots (tableSlots hv List.mem_cons_self))
      (tableVt_mem v hv) (by decide),
    vtableSlot_at hl hd v.vtable v.padding tablePadding 56
      (only_slots (tableSlots hv (List.mem_cons_of_mem _ List.mem_cons_self))) (tableVt_mem v hv) (by decide),
    vtableSlot_at hl hd v.vtable v.fill tableFill 56
      (only_slots (tableSlots hv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (tableVt_mem v hv) (by decide)⟩

/-- The fills' read-only data are placed. -/
theorem fillRodata_placed (hl : LinkOk proveImageAll) : FillRodataPlaced := fun r hr ↦ by
  have hf : r ∈ proveImageAll.fixed := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      refine table_fixed ?_
      rcases List.mem_append.mp ht with ht | ht
      · refine buildTs_mem ?_
        unfold buildTs buildTables
        simp only [List.mem_append] at ht ⊢
        rcases ht with h | h <;> simp only [h, true_or, or_true]
      · exact keccakFTables_sub ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
      · exact read_fixed (buildVtables_mem initVt_mem.1)
  exact ⟨hl.noWrap r (List.mem_append_left _ hf), fun i hi hx ↦ hl.off r hf (addrOf gPowTablesLabel, 56)
    (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩) _ (inRange_offset hi) hx⟩

end

/-! ## The state -/

section
variable {cold : Option Nat}
variable [Host] {rt : Runtime} {σ₀ σ σ1 : RtState} {m₀ mx m1 : MachineData} {tb pool wp cell buf : BitVec 64}
  {off n unit T S Sx cap : Nat} {R : BitVec 64 → Prop} {sc : Scratches} {a : BuildArgs} {q : BitVec 64}
  {r r' : BitVec 64 × Nat}

/-- **What the proof of `BuildPre` has**: the warm state `m₀` with `TABLES` built, the linked file, and at 118 (`m1`)
the held set, the image and the arguments. -/
structure StartFacts (cold : Option Nat) (rt : Runtime) (σ₀ σ σ1 : RtState) (m₀ mx m1 : MachineData) (tb : BitVec 64)
    (off n unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (Sx S : Nat)
    (a : BuildArgs) : Prop where
  warm : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc
  placed : PoolPlaced σ₀ T pool wp cell sc m₀.dmem
  lives : LiveApart σ₀ m₀.dmem
  tables : GPowTablesAt σ₀ m₀.dmem
  built : TablesBuilt m₀.dmem
  link : BuildLink
  entry : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σ mx
  start : WarmAtStart cold m₀ S σ1 T pool wp cell tb sc m1
  held : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem
  args : BuildIn rt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx S mx σ1 m1 a
  eight : 8 ≤ S

local notation "Hw" => warmHold σ₀ tb T pool wp sc m₀.dmem

/-- **A region that `BuildPre` may speak of**: `RegOk`, and off the frame. -/
def RegIn (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m : MachineData)
    (r : BitVec 64 × Nat) : Prop :=
  RegOk S σ T pool wp cell sc m r ∧ ∀ q, InRange r.1 r.2 q → ¬ Fragment.InFrag m 2888 q

namespace StartFacts
variable (F : StartFacts cold rt σ₀ σ σ1 m₀ mx m1 tb off n unit R buf cap T pool wp cell sc Sx S a)
include F

theorem off_stack (h : ¬ scratchRet mx Sx q) : ¬ scratchRet m1 S q ∧ ¬ Fragment.InFrag m1 2888 q :=
  ⟨not_scratchRet_of F.args.rt.1 F.args.low F.args.top (fun hx ↦ h (F.args.stack q (.inl hx))) fun hx ↦
    h (F.args.stack q (.inr hx)), fun hx ↦ h (F.args.stack q (.inr hx))⟩

theorem frame0 : FragmentFrame σ1 pool wp cell T sc S 2888 [] m1 :=
  frame_of_warm F.warm F.placed F.lives F.entry F.held F.start.ready F.args.low F.args.top F.args.rt.1 F.args.stack
    F.args.frame F.args.offLive

/-- A caller's byte is off what a dispatch uses and off the scratches. -/
theorem caller_off (h : CallerByte Hw Sx mx σ1 m1 q) :
    ¬ Shared σ1 T pool wp cell sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q :=
  ⟨fun hx ↦ h.held (shared_held F.warm F.held hx).1, fun hx ↦ h.held (regions_held F.warm hx)⟩

theorem caller_in (h0 : 0 < r.2) (hn : NoWrap r.1 r.2) (h : ∀ q, InRange r.1 r.2 q → CallerByte Hw Sx mx σ1 m1 q) :
    RegIn S σ1 T pool wp cell sc m1 r :=
  ⟨{ pos := h0
     noWrap := hn
     got := fun l hl i hi hin ↦ (h _ hin).got l hl i hi (inRange_self (by decide))
     some := fun q hq ↦ (h q hq).some
     own := fun q hq ↦ (h q hq).own
     stack := fun q hq ↦ (F.off_stack (h q hq).stack).1
     shared := fun q hq ↦ (F.caller_off (h q hq)).1
     scratch := fun q hq ↦ (F.caller_off (h q hq)).2 }, fun q hq ↦ (F.off_stack (h q hq).stack).2⟩

theorem fixed_in (hr : r ∈ proveImageAll.fixed) (h0 : 0 < r.2) : RegIn S σ1 T pool wp cell sc m1 r :=
  ⟨fixed_ok F.warm.image F.start.image F.start.ready F.args.rt.1 F.args.low F.args.top hr h0,
    fun q hq ↦ (F.start.image.stack q ⟨r, hr, hq⟩).2⟩

/-- A held region that is data memory at the warm state, off what a dispatch uses and off the scratches there. -/
theorem held_in (h0 : 0 < r.2) (hn : NoWrap r.1 r.2) (h : ∀ q, InRange r.1 r.2 q → (Hw).F q ∧
      (m₀.dmem.get? q).isSome ∧ ¬ Shared σ₀ T pool wp cell sc m₀.dmem q ∧ ¬ InRegions (sc.regions T) q) :
    RegIn S σ1 T pool wp cell sc m1 r := by
  have hb := fun q (hq : InRange r.1 r.2 q) ↦ held_byte F.warm.hole F.entry F.held (h q hq).1 (h q hq).2.1
  exact ⟨{
    pos := h0
    noWrap := hn
    got := fun l hl i hi hin ↦ (hb _ hin).2.2.2 l hl i hi (inRange_self (by decide))
    some := fun q hq ↦ (hb q hq).1
    own := fun q hq ↦ (hb q hq).2.1
    stack := fun q hq ↦ (F.off_stack (hb q hq).2.2.1).1
    shared := fun q hq hx ↦ (h q hq).2.2.1 (shared_held F.warm F.held hx).2
    scratch := fun q hq ↦ (h q hq).2.2.2 }, fun q hq ↦ (F.off_stack (hb q hq).2.2.1).2⟩

/-- A byte in no heap block is off what a dispatch uses when it is off the statics and the threads' words. -/
theorem flat_not_shared (hq : WarmFlat tb T sc q)
    (hs : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      ¬ InRange (addrOf l.1) l.2 q)
    (ht : ∀ i < T, ¬ ThreadWord sc.tbs i q) : ¬ Shared σ₀ T pool wp cell sc m₀.dmem q := by
  have hP := F.warm.poolReady
  have hl := (warmFlat_off F.warm.image hP hq).2.2
  rintro ((hx | hx | hx | hx | hx) | (⟨i, hi, ⟨hT, h0, ho, hx⟩ | hx⟩ | ⟨hT, hx⟩))
  · obtain ⟨b, hb, hx⟩ := poolMem_live hP hx
    exact hl b hb hx
  · exact hs (topologyLabel, 24) (by simp) (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
  · exact hs (poolLabel, 16) (by simp) (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
  · exact ht 0 F.warm.pos (.inl (hP.cellEq ▸ hx))
  · exact hs (globalPanicCountLabel, 8) (by simp) hx
  · exact hl _ ((hP.live hT).2.2.1 i hi ho).1 hx
  · exact ht i hi (.inl hx)
  · rcases hx with ⟨i, h0, hi, hx | hx⟩ | ⟨l, hl', hx⟩
    · exact hl _ ((hP.live hT).2.2.2 i h0 hi).1 hx
    · exact ht i hi (.inr ⟨h0, hx⟩)
    · exact hs l (List.mem_append_right _ hl') hx

/-- A byte in no heap block is off the scratches when it is off the threads' cells. -/
theorem flat_not_scratch (hq : WarmFlat tb T sc q)
    (hc : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : ¬ InRegions (sc.regions T) q := by
  rintro ⟨r, hr, hx⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hc i hi hx
  · obtain rfl := List.mem_singleton.mp hr
    exact (warmFlat_off F.warm.image F.warm.poolReady hq).2.2 _ (line_live F.warm.poolReady hi hx) hx

omit F in
theorem tables_flat (hq : InRange (addrOf gPowTablesLabel) 56 q) : WarmFlat tb T sc q :=
  warm_static (l := (gPowTablesLabel, 56)) (by simp [warmStatics]) (Nat.le_refl _) hq

omit F in
theorem it_flat : WarmFlat tb T sc (tb + addrOf inTaskDtpoffLabel) := .inr (.inr (.inl (inRange_self (by decide))))

/-- `TABLES`' region. -/
theorem tables_in : RegIn S σ1 T pool wp cell sc m1 (addrOf gPowTablesLabel, 56) := by
  have hmem : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      l ∈ proveImageAll.statics ∧ l ≠ (gPowTablesLabel, 56) := by decide +kernel
  have hg : (gPowTablesLabel, 56) ∈ proveImageAll.statics := by decide +kernel
  have nw : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → NoWrap (addrOf l.1) l.2 := fun hl ↦
    F.warm.image.link.noWrap _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩))
  refine F.held_in (show 0 < 56 by decide) (nw hg) fun q hq ↦ ?_
  have hf : WarmFlat tb T sc q := tables_flat hq
  exact ⟨.inr (.inl hf), (warmFlat_off F.warm.image F.warm.poolReady hf).1, F.flat_not_shared hf (fun l hl hx ↦
      Fragment.not_apart (nw (hmem l hl).1) (nw hg) hx hq
        (F.warm.image.link.apart l (hmem l hl).1 (gPowTablesLabel, 56) hg (hmem l hl).2))
      fun i hi hx ↦ F.placed.tables i hi q (.inr hx) hq,
    F.flat_not_scratch hf fun i hi hx ↦ F.placed.tables i hi q (.inl hx) hq⟩

/-- The `IN_TASK` byte's region. -/
theorem it_in : RegIn S σ1 T pool wp cell sc m1 (tb + addrOf inTaskDtpoffLabel, 1) := by
  have hc : (tb + addrOf inTaskDtpoffLabel, 1) ∈ proveImageAll.cells tb :=
    List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩
  have hs : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      l ∈ proveImageAll.statics := by decide +kernel
  refine F.held_in (show 0 < 1 by decide) (F.warm.image.held.cellsNoWrap _ hc) fun q hq ↦ ?_
  have hq := BarFix.one hq
  subst hq
  refine ⟨.inr (.inl it_flat), (warmFlat_off F.warm.image F.warm.poolReady it_flat).1,
    F.flat_not_shared it_flat (fun l hl hx ↦ F.warm.image.held.cellsOff (addrOf l.1, l.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨l, hs l hl, rfl⟩)) _ hc _ hx (inRange_self (show 0 < 1 by decide)))
      fun i hi hx ↦ ?_,
    F.flat_not_scratch it_flat F.start.cellScr⟩
  by_cases h0 : 0 < i
  · have hT : 2 ≤ T := by omega
    refine (F.warm.poolReady.last hT).1 ?_
    rw [F.warm.tbs]
    rcases hx with hx | ⟨-, hx⟩
    · exact .inr ⟨i, h0, hi, hx⟩
    · exact .inl (.inl ⟨i, h0, hi, .inr hx⟩)
  · obtain rfl : i = 0 := by omega
    rcases hx with hx | ⟨h, -⟩
    · rw [F.warm.tbs] at hx
      exact F.warm.image.held.cellsApart (workerIdDtpoffLabel, 8) (by decide +kernel) (inTaskDtpoffLabel, 1)
        (by decide +kernel) (by decide +kernel) _ hx (inRange_self (by decide))
    · exact h0 h

/-- `TABLES`' buffers are as at the warm state, live there and held. -/
theorem buffers : gPowBlocks m1.dmem = gPowBlocks m₀.dmem ∧
    ∀ b ∈ gPowBlocks m₀.dmem, b ∈ σ₀.live ∧ ∀ q, InRange b.1 b.2 q → (Hw).F q := by
  refine ⟨gPowBlocks_same fun i hi ↦ F.held.same _ (.inr (.inl (tables_flat (inRange_offset hi)))), fun b hb ↦ ?_⟩
  have hl : b ∈ σ₀.live := by
    rcases F.tables.2.2.2.2 with h3 | ⟨-, h⟩
    · have h3 := h3.2
      rw [show wordOf m₀.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 from F.built] at h3
      cases h3
    · rw [gPowBlocks_built F.built] at hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      obtain ⟨bf, cp, h1, h2, -, -, h5, -⟩ := h k (List.mem_range.mp hk)
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact h5
  exact ⟨hl, fun q hq ↦ .inr (.inr ⟨b, hl, .inr (.inr hb), hq⟩)⟩

theorem buffer_in (hr : r ∈ gPowBlocks m1.dmem) : RegIn S σ1 T pool wp cell sc m1 r := by
  rw [F.buffers.1] at hr
  obtain ⟨h1, h2⟩ := F.buffers.2 r hr
  have h3 := F.lives.2.2 r h1
  exact F.held_in h3.2.2.2.2.1 h3.2.1 fun q hq ↦ ⟨h2 q hq, live_isSome F.lives h1 hq,
    (F.placed.buffers q ⟨r, hr, hq⟩).1, (F.placed.buffers q ⟨r, hr, hq⟩).2⟩

/-! ### Two regions of different kinds -/

omit F in
theorem fixed_held (h : FixedByte q) : (Hw).F q := .inr (.inl (.inl h))

theorem caller_not (h : CallerByte Hw Sx mx σ1 m1 q) : ¬ FixedByte q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
    ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks m1.dmem) q := by
  refine ⟨fun hx ↦ h.held (fixed_held hx), fun hx ↦ h.held (.inr (.inl (.inr (.inr (.inl hx))))),
    fun hx ↦ h.held (.inr (.inl (tables_flat hx))), fun ⟨b, hb, hx⟩ ↦ ?_⟩
  rw [F.buffers.1] at hb
  exact h.held ((F.buffers.2 b hb).2 q hx)

theorem fixed_not (h : FixedByte q) : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
    ¬ InRange (addrOf gPowTablesLabel) 56 q := by
  obtain ⟨r, hr, hq⟩ := h
  exact ⟨F.warm.image.held.cellsOff r (List.mem_append_left _ hr) (tb + addrOf inTaskDtpoffLabel, 1)
      (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hq,
    F.warm.image.link.off r hr (addrOf gPowTablesLabel, 56)
      (List.mem_map.mpr ⟨(gPowTablesLabel, 56), (by decide +kernel), rfl⟩) q hq⟩

theorem it_not_tables (h : InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : ¬ InRange (addrOf gPowTablesLabel) 56 q :=
  fun hx ↦ F.warm.image.held.cellsOff (addrOf gPowTablesLabel, 56)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), (by decide +kernel), rfl⟩))
    (tb + addrOf inTaskDtpoffLabel, 1) (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hx h

theorem buffer_not_flat (h : InRegions (gPowBlocks m1.dmem) q) : ¬ WarmFlat tb T sc q := fun hx ↦ by
  obtain ⟨b, hb, hq⟩ := h
  rw [F.buffers.1] at hb
  exact (warmFlat_off F.warm.image F.warm.poolReady hx).2.2 b (F.buffers.2 b hb).1 hq

end StartFacts

end

end

#guard_axioms StartFacts.buffer_in
#guard_axioms StartFacts.it_in

end ProverAsm.Contract.Prove.EntryImage
