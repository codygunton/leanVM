import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.EntryStep
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Home
import ProverAsm.Heavy

/-!
# What `prove_execution` keeps at 3748 (x86-64)

`AtPacket` has the run from the entry `mx` to 3748 by its cuts at 69, 118 and 2656. **`AtPacket.kept`** gives `ExecKept` from it, for held blocks `own` that are `HeldMine`: live, off what the pool and its threads use, and with bytes that the call may have.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffLines)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **The run from the entry `mx` at 3748**, in the state `m'` with the runtime at `σe` and the scratches' lines `lines`: what is known at the entry; the cuts at 69 (`d`), 118 (`m1`) and 2656 (`m2`); the build as a step; and the run to the packet, which hands back the trace's blocks. -/
structure AtPacket [CallShape] [Host] {Block : Type} (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl ebl kbl : List HeapBlock) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ρ : Nat) (mx d : MachineData) (σ1 : RtState) (m1 : MachineData)
    (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (a : BuildArgs) (W : ProverAsm.Model.Witness.Columns.StackWitness) (Q : BitVec 64 × BitVec 64) (iv pi : LeanVM.Protocol.Digest256) (m2 : MachineData)
    (σe : RtState) (lines : Nat → BitVec 64 × Nat) (m' : MachineData) : Prop where
  entry : EntryHeld cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx
  start : At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1
  built : EndAt rt (S + 8) σ1 σ' T' pool' wp' tb off sc' a W Q iv pi (reg mx .r8) [] (traceBlocks m2.dmem (frameAt m2 536)) m1 m2
  trace : TraceEnd (S + 8) σ' T' pool' wp' cell sc' a W.q.toList (traceBlocks m2.dmem (frameAt m2 536)) m1 m2
  build : BuildStep (InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2) σ1 (startPool cold T pool wp sc) (sc.blocks T) tb (buildFreed a m1) m1 σ' T' pool' wp' sc' (witnessBlocks m2.dmem (proveBuildLoc.witness m1)) m2
  freed : ∀ b ∈ buildFreed a m1, b ∈ ebl ++ kbl
  layout : a.layout = proveLayoutOfLoc.layoutRs d
  tbs : sc'.tbs 0 = tb
  offEq : sc'.off = off
  samePool : cold = none → T' = T ∧ pool' = pool ∧ wp' = wp ∧ sc'.tbs = sc.tbs
  count : ∀ n, cold = some n → T' = n
  hole : HoleKept mx m2
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  carried : Carried rt (S + 8) σ' T' pool' wp' cell sc' (traceBlocks m2.dmem (frameAt m2 536)) m2 σe lines m'

/-- The scratches with other lines. -/
abbrev withLines (sc : Scratches) (lines : Nat → BitVec 64 × Nat) : Scratches := { sc with lines := lines }

/-- **A block that the call may hold at 3748**: it is live, off what the pool, its threads and the scratches use, and each of its bytes was loose at the entry. -/
def HeldMine [Host] (σ : RtState) (old freed : List (BitVec 64 × Nat)) (mx : MachineData) (σe : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (m' : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b ∈ σe.live ∧ ∀ q, InRange b.1 b.2 q → ¬ ((PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions (sc'.regions T') q) ∧ Loose σ old freed mx.dmem q

/-- A byte of `TOPOLOGY`, of `POOL`, of the count of panics, or of the thread's number of a worker. -/
def UsedStat [Host] (tb q : BitVec 64) : Prop := InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf poolLabel) 16 q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q

namespace AtPacket
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m2 m' : MachineData} {a : BuildArgs}
  {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {lines : Nat → BitVec 64 × Nat}
  (Z : AtPacket cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a W Q iv pi m2 σe lines m')
include Z

local notation "bs2" => traceBlocks m2.dmem (frameAt m2 536)
local notation "scE" => withLines sc' lines

theorem live0 : LiveApart σ mx.dmem := Z.entry.pre.1.1.1.2.2.1

theorem pos : 0 < T' := by
  obtain ⟨_, _, -, -, -, -, h1⟩ := Z.carried.ready.1.1
  exact h1

theorem rsp1 : rspOf m1 = rspOf d := by
  obtain ⟨_, ⟨e1, -⟩, -⟩ := id Z.start.layout
  exact e1

theorem rsp : rspOf m2 = xf mx 0 := by
  rw [Z.built.rsp, Z.rsp1, Z.start.head.rsp]
  exact (BitVec.add_zero _).symm

/-- The frame's words are those of the entry's names. -/
theorem frame (o : Nat) : frameAt m2 o = xf mx o := by
  unfold frameAt
  rw [Z.rsp]
  unfold xf
  rw [BitVec.add_zero]

theorem trace_freed : ∀ b ∈ bs2, b ∈ buildFreed a m1 := fun b hb ↦ by
  rw [← Z.trace.same] at hb
  exact List.mem_append_right _ hb

private theorem code2 : ∀ q, CodeByte (S + 8) m2 q → InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2 q := fun q hq ↦ by
  have e : frameRegion (S + 8) m1 = frameRegion (S + 8) m2 := by unfold frameRegion; rw [Z.built.rsp]
  rw [e]
  have ht := Z.built.state.frame.2.1
  have h8 := Z.built.state.rt.1.1
  rcases hq with hq | hq
  · exact inRange_le hq (show S + 8 + 8 ≤ S + 8 + 2888 by omega)
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    have e3 : Fragment.fragBase m2 + BitVec.ofNat 64 i = (frameRegion (S + 8) m2).1 + BitVec.ofNat 64 (S + i) := by
      show rspOf m2 - BitVec.ofNat 64 8 + _ = rspOf m2 - BitVec.ofNat 64 (S + 8) + _
      rw [BitVec.ofNat_add S 8, BitVec.ofNat_add S i]
      ring
    rw [e3]
    exact inRange_offset (by show S + i < S + 8 + 2888; omega)

/-- **The run as one step from the state at 69.** -/
theorem headStep : BuildStep (InRange (frameRegion (S + 8) m1).1 (frameRegion (S + 8) m1).2) σ (startPool cold T pool wp sc) (sc.blocks T) tb (buildFreed a m1) d σe T' pool' wp' scE (witnessBlocks m2.dmem (proveBuildLoc.witness m1)) m' :=
  (Z.entry.head_step Z.start Z.build).carry Z.carried (ProverAsm.Commit.X64.Keep.LiveApart.kept Z.live0 Z.start.head.kept) Z.trace_freed Z.code2

/-- **The run as one step from the entry.** -/
theorem step : BuildStep (scratchRet mx (S + hF.P + 8)) σ (startPool cold T pool wp sc) (sc.blocks T) tb (buildFreed a m1) mx σe T' pool' wp' scE (witnessBlocks m2.dmem (proveBuildLoc.witness m1)) m' :=
  (Z.entry.step Z.start Z.build).carry Z.carried Z.live0 Z.trace_freed fun q hq ↦ entry_body Z.start (Z.code2 q hq)

/-- A byte of data memory that the runtime and the heap do not have at the entry was not loose. -/
theorem not_loose (h1 : (mx.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : ¬ Loose σ (sc.blocks T) (buildFreed a m1) mx.dmem q := by
  rintro (h | h | ⟨b, hb, h⟩ | ⟨b, hb, h⟩)
  · exact h2 h
  · exact isNone_not_some h h1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h3 _ (line_live Z.entry.base.poolReady (List.mem_range.mp hi) h) h
  · exact h3 b (Z.entry.freed_live (Z.freed b hb)) h

/-- **Such a byte is data memory at 3748, which the runtime and the heap do not have.** -/
theorem stays_off (h1 : (mx.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : (m'.dmem.get? q).isSome ∧ ¬ σe.own q ∧ ∀ b ∈ σe.live, ¬ InRange b.1 b.2 q := by
  have hn := Z.not_loose h1 h2 h3
  refine ⟨by_contra fun h ↦ hn (Z.step.back q (.inr (.inl (by simpa using h)))), fun h ↦ hn (Z.step.back q (.inl h)), fun b hb hx ↦ ?_⟩
  exact (Z.step.fresh b hb).elim (fun h ↦ h3 b h hx) fun h ↦ hn (h q hx)

/-- A byte of the image. -/
theorem image (h : ∃ r ∈ imageList tb, InRange r.1 r.2 q) : ((m'.dmem.get? q).isSome ∧ ¬ σe.own q ∧ ∀ b ∈ σe.live, ¬ InRange b.1 b.2 q) ∧ ¬ scratchRet mx (S + hF.P + 8) q := by
  obtain ⟨r, hr, hq⟩ := h
  obtain ⟨h1, h2⟩ := image_stack Z.entry.base rfl r hr
  exact ⟨Z.stays_off (BarFix.mapped h1 hq) (h2 q hq).1 (h2 q hq).2.1, (h2 q hq).2.2⟩

/-- A byte of the stack. -/
theorem stack (hq : scratchRet mx (S + hF.P + 8) q) : (m'.dmem.get? q).isSome ∧ ¬ σe.own q ∧ ∀ b ∈ σe.live, ¬ InRange b.1 b.2 q :=
  let ⟨h1, h2, h3, _⟩ := Z.entry.stack hq
  Z.stays_off h1 h2 h3

omit [CallShape] Z in
/-- What the pool's calls read of the linked file: the statics `TOPOLOGY`, `POOL` and the count of panics, and the thread-local worker's number. -/
theorem used_image (h : UsedStat tb q) : ∃ r ∈ imageList tb, InRange r.1 r.2 q := by
  obtain ⟨s1, s2, s3⟩ : (topologyLabel, 24) ∈ proveImageAll.statics ∧ (poolLabel, 16) ∈ proveImageAll.statics ∧ (globalPanicCountLabel, 8) ∈ proveImageAll.statics := by decide +kernel
  rcases h with h | h | h | h
  · exact ⟨_, static_image s1, h⟩
  · exact ⟨_, static_image s2, h⟩
  · exact ⟨_, static_image s3, h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨(workerIdDtpoffLabel, 8), by decide +kernel, rfl⟩), h⟩

/-- **What a dispatch, the threads and the scratches use** is the pool's, or one of four objects of the linked file. -/
theorem user_stat (h : Shared σe T' pool' wp' cell scE m'.dmem q ∨ ∃ i < T', TlsByte scE i q) :
    ((PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions ((scE).regions T') q) ∨ UsedStat tb q := by
  have hP := Z.carried.ready
  have h0 := Z.pos
  have tw : ∀ i < T', ThreadWord sc'.tbs i q → ((PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions ((scE).regions T') q) ∨ UsedStat tb q := fun i hi hq ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases hq with hq | hq
      · rw [Z.tbs] at hq
        exact .inr (.inr (.inr (.inr hq)))
      · exact absurd hq.1 (Nat.lt_irrefl 0)
    · refine .inl (.inl (.inr ⟨by omega, ?_⟩))
      rcases hq with hq | ⟨-, l, hl, hq⟩
      · exact .inr ⟨i, hi0, hi, hq⟩
      · exact .inl (.inl ⟨i, hi0, hi, .inr ⟨l, hl, hq⟩⟩)
  rcases h with (((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, i0, hw, hq⟩ | hq⟩ | ⟨h2, hq⟩)) | ⟨i, hi, hq | hq⟩
  · exact .inl (.inl (.inl hq))
  · exact .inr (.inl (inRange_le hq (by decide)))
  · exact .inr (.inr (.inl (inRange_le hq (by decide))))
  · rw [Z.cellEq] at hq
    exact .inr (.inr (.inr (.inr hq)))
  · exact .inr (.inr (.inr (.inl hq)))
  · rw [((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i i0 hi).2.2.1 hw] at hq
    exact .inl (.inl (.inr ⟨h2, .inl (.inl ⟨i, i0, hi, .inl hq⟩)⟩))
  · exact tw i hi (.inl hq)
  · exact .inl (.inl (.inr ⟨h2, .inl hq⟩))
  · exact .inl (.inr (cell_regions hi hq))
  · exact tw i hi hq

theorem user (h : Shared σe T' pool' wp' cell scE m'.dmem q ∨ ∃ i < T', TlsByte scE i q) :
    ((PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions ((scE).regions T') q) ∨ ∃ r ∈ imageList tb, InRange r.1 r.2 q :=
  (Z.user_stat h).imp_right used_image

/-! ## The image and `gpow`'s tables -/

/-- **A byte of the image that no thread writes is as at 2656, and no later stage writes it.** -/
theorem image_keep (h : ∃ r ∈ imageList tb, InRange r.1 r.2 q) (hT : ∀ i < T', ¬ TlsByte sc' i q) (hS : ¬ StartStatic q) :
    m'.dmem.get? q = m2.dmem.get? q ∧ Untouched (S + 8) σe T' pool' wp' scE [] m' q := by
  obtain ⟨r, hr, hq⟩ := id h
  obtain ⟨g1, g2⟩ := Z.built.image r hr
  obtain ⟨g2, g3⟩ := g2 q hq
  have hP := Z.built.state.ready
  refine Z.carried.get q ⟨BarFix.mapped g1 hq, g2, ⟨fun hx ↦ ?_, fun ⟨h2, hx⟩ ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_⟩, fun hx ↦ (Z.image h).2 (entry_body Z.start (Z.code2 q hx)), fun ⟨b, hb, hx⟩ ↦ g3 b (Z.trace.lend.live b hb) hx⟩
  · obtain ⟨b, hb, hx⟩ := poolMem_live (cold := none) hP hx
    exact g3 b hb hx
  · rcases lateMem_iff.mp hx with (⟨i, i0, hi, hx | hx⟩ | ⟨i, i0, hi, hx⟩) | hx
    · exact g3 _ ((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i i0 hi).1 hx
    · exact hT i hi (.inr (.inr ⟨i0, hx⟩))
    · exact hT i hi (.inr (.inl hx))
    · exact hS hx
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hT i hi (.inl hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact g3 _ (line_live (cold := none) hP hi hx) hx

/-- **What the program only reads is as at the entry.** -/
theorem fixed (h : FixedByte q) : m'.dmem.get? q = mx.dmem.get? q := by
  obtain ⟨r, hr, hq⟩ := id h
  have hl := Z.entry.base.image.link
  have h1 := (Z.image_keep ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩ (fun i hi hx ↦ Z.built.state.image.workers i hi q hx h)
    fun ⟨l, hl', hx⟩ ↦ hl.off r hr _ (List.mem_map.mpr ⟨l, proveImageAll_statics.starts l hl', rfl⟩) q hq hx).1
  exact h1.trans ((Z.built.state.image.same q h).trans (Z.start.warm.image.same q h))

private theorem static_keep (h : InRange (addrOf gPowTablesLabel) 56 q) : m'.dmem.get? q = m2.dmem.get? q ∧ Untouched (S + 8) σe T' pool' wp' scE [] m' q :=
  Z.image_keep ⟨_, static_image (l := (gPowTablesLabel, 56)) (by decide +kernel), h⟩ (fun i hi hx ↦ Z.built.placed.tables i hi q hx h)
    fun hx ↦ ready_start Z.entry.base.image.link ⟨(gPowTablesLabel, 56), by decide +kernel, h⟩ hx

private theorem buffer_keep {b : BitVec 64 × Nat} (hb : b ∈ gPowBlocks m2.dmem) : (b ∈ σe.live ∧ b ∉ (scE).blocks T') ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m2.dmem.get? q ∧ Untouched (S + 8) σe T' pool' wp' scE [] m' q := by
  have E := Z.built
  have hl := gPow_live E.tables hb
  have hla := E.state.rt.2.2.1
  refine Z.carried.block hla hl (hla.2.2 b hl).2.2.2.2.1 (E.tablesApart.freed b hb) (fun hx ↦ ?_) (fun b hb ↦ Z.trace.lend.live b hb) (fun q hq ↦ ?_) fun q hq hx ↦ ?_
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    exact E.tablesApart.line b hb i (List.mem_range.mp hi) e.symm
  · obtain ⟨h1, h2⟩ := E.placed.buffers q ⟨b, hb, hq⟩
    exact ⟨fun hx ↦ h1 (late_shared (.inl hx)), fun hx ↦ h1 (late_shared (.inr hx)), h2⟩
  · exact hx.elim (E.tablesApart.stack q ⟨b, hb, hq⟩) fun hx ↦ Fragment.not_apart (hla.2.2 b hl).2.1 E.state.frame.noWrap hq hx (E.state.frame.stackOffLive b hl)

/-- `gpow`'s buffers are those of 2656, and those of the entry. -/
theorem pow_blocks : gPowBlocks m'.dmem = gPowBlocks m2.dmem ∧ gPowBlocks m2.dmem = gPowBlocks mx.dmem :=
  ⟨gPowBlocks_same fun i hi ↦ (Z.static_keep (ProverAsm.Runtime.inRange_add hi)).1, Z.built.tablesSame.trans (gPowBlocks_same fun i hi ↦
    Z.start.held.same _ (.inr (.inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(gPowTablesLabel, 56), by simp [warmStatics], rfl⟩, ProverAsm.Runtime.inRange_add hi⟩)))))⟩

theorem pow_keep (h : PowByte m'.dmem q) : Untouched (S + 8) σe T' pool' wp' scE [] m' q := by
  rcases h with h | h
  · exact (Z.static_keep h).2
  · rw [Z.pow_blocks.1] at h
    obtain ⟨b, hb, h⟩ := h
    exact ((Z.buffer_keep hb).2 q h).2

theorem tables : GPowTablesAt σe m'.dmem ∧ TablesBuilt m'.dmem :=
  ⟨gPowTables_carry Z.built.tables (fun _ hi ↦ (Z.static_keep (ProverAsm.Runtime.inRange_add hi)).2.own) (fun _ hi ↦ (Z.static_keep (ProverAsm.Runtime.inRange_add hi)).1) (fun _ hb _ ↦ (Z.buffer_keep hb).1.1)
    fun _ hb _ q hq ↦ ((Z.buffer_keep hb).2 q hq).1, tablesBuilt_same Z.built.built fun _ hq ↦ (Z.static_keep hq).1⟩

/-- The buffers were not loose at the entry. -/
theorem pow_loose (h : InRegions (gPowBlocks m'.dmem) q) : ¬ Loose σ (sc.blocks T) (buildFreed a m1) mx.dmem q := by
  rw [Z.pow_blocks.1, Z.pow_blocks.2] at h
  obtain ⟨b, hb, hq⟩ := id h
  have hl := gPow_live Z.entry.tables hb
  rintro (hx | hx | ⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
  · exact live_not_own Z.live0 hl hq hx
  · exact isNone_not_some hx (live_mapped Z.live0 hl hq)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact (Z.entry.placed.buffers q h).2 (line_regions (List.mem_range.mp hi) hx)
  · have hf := Z.freed c hc
    obtain rfl := live_eq Z.live0 hl (Z.entry.freed_live hf) hq hx
    exact Z.entry.pre.2.2.2 b (by rw [List.append_assoc]; exact List.mem_append_right _ hf) (List.mem_filter.mpr ⟨hl, by simp only [decide_eq_true_eq]; exact .inr (.inr hb)⟩)

/-! ## The pool's places -/

/-- **A byte that the run to the packet was given at 2656** is none that the pool, its threads or a scratch's cell used there. -/
theorem given_off (h : Given σ' T' sc' bs2 m2 q) : ¬ (PoolMem pool' wp' T' m2.dmem q ∨ 2 ≤ T' ∧ LateMem σ' T' sc'.tbs q) ∧ ∀ i < T', ¬ InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q := by
  have E := Z.built
  have hP := E.state.ready
  have hla := E.state.rt.2.2.1
  have hcell := Z.cellEq
  subst hcell
  -- what the pool and the cells use is data memory and none of the runtime's
  have hmap : (PoolMem pool' wp' T' m2.dmem q ∨ 2 ≤ T' ∧ LateMem σ' T' sc'.tbs q) ∨ (∃ i < T', InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q) → (m2.dmem.get? q).isSome ∧ ¬ σ'.own q := fun hx ↦ by
    have lv : (∃ b ∈ σ'.live, InRange b.1 b.2 q) → (m2.dmem.get? q).isSome ∧ ¬ σ'.own q := fun ⟨b, hb, hq⟩ ↦ ⟨live_mapped hla hb hq, live_not_own hla hb hq⟩
    rcases hx with (hx | ⟨h2, hx⟩) | ⟨i, hi, hx⟩
    · exact lv (poolMem_live (cold := none) hP hx)
    · rcases lateMem_iff.mp hx with (⟨i, i0, hi, hx | hx⟩ | ⟨i, i0, hi, hx⟩) | ⟨l, hl, hx⟩
      · exact lv ⟨_, ((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i i0 hi).1, hx⟩
      · exact PoolReady.tlsByte hP hi (.inr (.inr ⟨i0, hx⟩))
      · exact PoolReady.tlsByte hP hi (.inr (.inl hx))
      · obtain ⟨g1, g2⟩ := E.image _ (static_image (proveImageAll_statics.starts l hl))
        exact ⟨BarFix.mapped g1 hx, (g2 q hx).1⟩
    · exact PoolReady.tlsByte hP hi (.inl hx)
  rcases h with (h | h | ⟨j, hj, h⟩) | h
  · exact ⟨fun hx ↦ (hmap (.inl hx)).2 h, fun i hi hx ↦ (hmap (.inr ⟨i, hi, hx⟩)).2 h⟩
  · exact ⟨fun hx ↦ isNone_not_some h (hmap (.inl hx)).1, fun i hi hx ↦ isNone_not_some h (hmap (.inr ⟨i, hi, hx⟩)).1⟩
  · have hl := line_live (cold := none) hP hj h
    exact ⟨fun hx ↦ E.placed.scratch q (late_shared hx) (line_regions hj h), fun i hi hx ↦ (hP.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inl hx) _ hl h⟩
  · exact ⟨fun hx ↦ Z.trace.lend.shared q h (late_shared hx), fun i hi hx ↦ Z.trace.lend.scratch q h (cell_regions hi hx)⟩

theorem places (h2 : 2 ≤ T') : PoolPlaces σe T' pool' wp' cell scE m'.dmem := by
  have hp : PoolPlaces σ' T' pool' wp' cell sc' m2.dmem := by rw [Z.cellEq]; exact Z.built.places h2
  have ht := Z.carried.threads
  refine ⟨?_, fun i hi q hq ↦ ?_, hp.cells, hp.words⟩
  · have := hp.start
    unfold StartApart StartMem at this ⊢
    rwa [ht.2]
  · have h := (Z.given_off (Z.carried.lines i hi q hq)).1
    exact ⟨fun hx ↦ h (Z.carried.pool q (.inl hx)), fun j j0 hj hx ↦ h (.inr ⟨h2, .inl (.inl ⟨j, j0, hj, .inl (ht.2 ▸ hx)⟩)⟩)⟩

/-- **A live block that the run to the packet made is the call's**, if it is no scratch's line. -/
theorem mine_new {b : BitVec 64 × Nat} (hb : b ∈ σe.live) (hl : ∀ i < T', ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → ¬ InRange b.1 b.2 q) (hg : ∀ q, InRange b.1 b.2 q → Given σ' T' sc' bs2 m2 q) :
    HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' scE m' b := by
  refine ⟨hb, fun q hq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Z.given_off (hg q hq)
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases hx with hx | ⟨r, hr, hx⟩
    · exact h1 (Z.carried.pool q hx)
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h2 i hi hx
      · obtain rfl := List.mem_singleton.mp hr
        exact hl i hi q hx hq
  · exact (hg q hq).elim ((Z.entry.step Z.start Z.build).back q) fun ⟨b, hb, hq⟩ ↦ .inr (.inr (.inr ⟨b, Z.trace_freed b hb, hq⟩))

/-! ## The held blocks -/

theorem liveE : LiveApart σe m'.dmem := Z.carried.rt.2.1

theorem first {b : BitVec 64 × Nat} (hb : b ∈ σe.live) : InRange b.1 b.2 b.1 := inRange_self (Z.liveE.2.2 b hb).2.2.2.2.1

/-- **What was loose at the entry, the call may have.** -/
theorem loose_writes (h : Loose σ (sc.blocks T) (buildFreed a m1) mx.dmem q) : ExecWrites (S + hF.P + 8) σ cold T pool wp tb sc ebl kbl mx q := by
  rcases h with h | h | ⟨b, hb, h⟩ | ⟨b, hb, h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi := List.mem_range.mp hi
    refine .inr (.inr (.inr (.inl (.inr (.inr ?_)))))
    have h1 := Z.entry.base.poolReady
    cases cold with
    | none => exact .inr (.inl (line_regions hi h))
    | some n =>
      obtain rfl : T = 1 := h1.1
      obtain rfl : i = 0 := by omega
      exact h
  · exact .inr (.inr (.inr (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Z.freed b hb))), h⟩)))

/-- **The saved registers and the return address**, at the top of the call's stack. -/
theorem top {j : Nat} (hj : j < 56) : m'.dmem.get? (rspOf mx - 48#64 + BitVec.ofNat 64 j) = d.dmem.get? (rspOf mx - 48#64 + BitVec.ofNat 64 j) := by
  have hlow := Z.entry.low
  have hlt := (rspOf mx).isLt
  have htop := Z.entry.pre.1.1.1.1.2.1
  have hP : hF.P = 2936 := rfl
  have hq : scratchRet mx (S + hF.P + 8) (rspOf mx - 48#64 + BitVec.ofNat 64 j) := by
    have e : rspOf mx - 48#64 + BitVec.ofNat 64 j = rspOf mx - BitVec.ofNat 64 (S + hF.P + 8) + BitVec.ofNat 64 (S + 2896 + j) := by
      rw [show S + hF.P + 8 = S + 2896 + 48 by omega, BitVec.ofNat_add (S + 2896) 48, BitVec.ofNat_add (S + 2896) j]
      ring
    unfold scratchRet
    rw [e]
    exact inRange_offset (by omega)
  obtain ⟨h1, h2⟩ := Z.entry.stack_head Z.start.head Z.freed hq
  refine Z.headStep.same _ fun hx ↦ hx.elim h1 fun hx ↦ hx.elim h2 fun hx ↦ ?_
  have e1 : rspOf m1 = rspOf mx - 2936#64 := Z.rsp1.trans Z.start.head.rsp
  have e : rspOf mx - 48#64 + BitVec.ofNat 64 j - (rspOf m1 - BitVec.ofNat 64 (S + 8)) = BitVec.ofNat 64 (S + 2896 + j) := by
    rw [e1, BitVec.ofNat_add S 8, show S + 2896 + j = S + (2896 + j) by omega, BitVec.ofNat_add S (2896 + j), BitVec.ofNat_add 2896 j]
    have : (2936#64 : BitVec 64) + 8#64 - 48#64 = 2896#64 := by decide
    calc _ = (2936#64 + BitVec.ofNat 64 8 - 48#64) + (BitVec.ofNat 64 S + BitVec.ofNat 64 j) := by ring
      _ = _ := by rw [show (2936#64 : BitVec 64) + BitVec.ofNat 64 8 - 48#64 = BitVec.ofNat 64 2896 from this]; ring
  have hx : (rspOf mx - 48#64 + BitVec.ofNat 64 j - (rspOf m1 - BitVec.ofNat 64 (S + 8))).toNat < S + 8 + 2888 := hx
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hx
  omega

private theorem saved_word {v : BitVec 64} {k : Nat} (hk : k ≤ 40) (h : KeccakF.WordAt d.dmem (stackBelow mx (hF.P + 8) + BitVec.ofNat 64 (2896 + k)) v) : ProverAsm.Runtime.WordAt m'.dmem (xf mx (2888 + k)) 8 v.toNat := by
  have h := ProverX64V3Clmul.Hints.wordAt_of_kword h
  have e : stackBelow mx (hF.P + 8) + BitVec.ofNat 64 (2896 + k) = rspOf mx - 48#64 + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add 2896]
    show rspOf mx - 2944#64 + _ = _
    rw [show (2944#64 : BitVec 64) = BitVec.ofNat 64 2896 + 48#64 from rfl]
    ring
  have e2 : xf mx (2888 + k) = rspOf mx - 48#64 + BitVec.ofNat 64 k := by
    unfold xf
    rw [BitVec.ofNat_add 2888, show (2936#64 : BitVec 64) = BitVec.ofNat 64 2888 + 48#64 from rfl]
    ring
  rw [e] at h
  rw [e2]
  refine h.of_agree fun i hi ↦ ?_
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact Z.top (by omega)

/-- The saved registers are in their places. -/
theorem saved : ∀ r ∈ [(Reg64.rbx, 2888), (.r12, 2896), (.r13, 2904), (.r14, 2912), (.r15, 2920), (.rbp, 2928)], ProverAsm.Runtime.WordAt m'.dmem (xf mx r.2) 8 (reg mx r.1).toNat := fun r hr ↦ by
  have w := Z.start.head.words
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Z.saved_word (k := 0) (by decide) (w (.rbx, 2896) (by simp))
  · exact Z.saved_word (k := 8) (by decide) (w (.r12, 2904) (by simp))
  · exact Z.saved_word (k := 16) (by decide) (w (.r13, 2912) (by simp))
  · exact Z.saved_word (k := 24) (by decide) (w (.r14, 2920) (by simp))
  · exact Z.saved_word (k := 32) (by decide) (w (.r15, 2928) (by simp))
  · exact Z.saved_word (k := 40) (by decide) (w (.rbp, 2936) (by simp))

/-- The return address's eight bytes are the entry's. -/
theorem ret {i : Nat} (hi : i < 8) : m'.dmem.get? (rspOf mx + BitVec.ofNat 64 i) = mx.dmem.get? (rspOf mx + BitVec.ofNat 64 i) := by
  have hlow := Z.entry.low
  have hP : hF.P = 2936 := rfl
  have h := Z.top (j := 48 + i) (by omega)
  have e : rspOf mx - 48#64 + BitVec.ofNat 64 (48 + i) = rspOf mx + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add 48 i]
    ring
  rw [e] at h
  refine h.trans (Z.start.head.same _ fun hx ↦ ?_)
  have e : rspOf mx + BitVec.ofNat 64 i - (rspOf mx - BitVec.ofNat 64 hF.P) = BitVec.ofNat 64 (2936 + i) := by
    rw [hP, BitVec.ofNat_add 2936 i]
    ring
  have hx : (rspOf mx + BitVec.ofNat 64 i - (rspOf mx - BitVec.ofNat 64 hF.P)).toNat < hF.P := hx
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hx
  omega

theorem mem : SameOutside mx.dmem m'.dmem (ExecWrites (S + hF.P + 8) σ cold T pool wp tb sc ebl kbl mx) := fun q hq ↦ by
  by_cases hs : scratchRet mx (S + hF.P + 8) q
  · have hn : ¬ scratch mx (S + hF.P + 8) q := fun h ↦ hq (.inl h)
    obtain ⟨i, hi, rfl⟩ := range_offset hs
    have hlow := Z.entry.low
    have hlt := (rspOf mx).isLt
    have hi2 : S + hF.P + 8 ≤ i := by
      by_contra h
      exact hn (inRange_offset (by omega))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi2
    have e : rspOf mx - BitVec.ofNat 64 (S + hF.P + 8) + BitVec.ofNat 64 (S + hF.P + 8 + j) = rspOf mx + BitVec.ofNat 64 j := by
      rw [BitVec.ofNat_add (S + hF.P + 8) j]
      ring
    rw [e]
    exact Z.ret (by omega)
  · exact Z.step.same q fun hx ↦ hx.elim (fun h ↦ hq (Z.loose_writes h)) fun hx ↦ hx.elim (fun h ↦ hq (.inr (.inr (.inr (.inl h))))) hs

/-- **A byte of the stack or of a held block is none that the calls share.** -/
theorem mine_off {own : List (BitVec 64 × Nat)} (ho : ∀ b ∈ own, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' scE m' b) (h : scratchRet mx (S + hF.P + 8) q ∨ InRegions own q) :
    ¬ (Shared σe T' pool' wp' cell scE m'.dmem q ∨ ∃ i < T', TlsByte scE i q) ∧ (∀ r ∈ imageList tb, ¬ InRange r.1 r.2 q) ∧ ¬ PowByte m'.dmem q := by
  have himg : ∀ r ∈ imageList tb, ¬ InRange r.1 r.2 q := fun r hr hx ↦ by
    obtain ⟨⟨-, -, h1⟩, h2⟩ := Z.image ⟨r, hr, hx⟩
    exact h.elim h2 fun ⟨b, hb, hq⟩ ↦ h1 b (ho b hb).1 hq
  refine ⟨fun hx ↦ ?_, himg, fun hx ↦ ?_⟩
  · rcases Z.user hx with hx | ⟨r, hr, hx⟩
    · rcases h with h | ⟨b, hb, hq⟩
      · exact (Z.step.shared q hx).elim (Z.entry.stack_loose Z.freed h) (Z.entry.stack h).2.2.2.2.2
      · exact ((ho b hb).2 q hq).1 hx
    · exact himg r hr hx
  · rcases hx with hx | hx
    · exact himg _ (static_image (l := (gPowTablesLabel, 56)) (by decide +kernel)) hx
    · rcases h with h | ⟨b, hb, hq⟩
      · obtain ⟨c, hc, hx⟩ := hx
        exact (Z.stack h).2.2 c (gPow_live Z.tables.1 hc) hx
      · exact Z.pow_loose hx ((ho b hb).2 q hq).2

theorem offStack {b : BitVec 64 × Nat} (hb : b ∈ σe.live) : OffStack mx (S + hF.P + 8) b.1 b.2 := by
  have hl := Z.liveE.2.2 b hb
  have hlow := Z.entry.low
  have h2 := Z.entry.pre.1.1.1.1.2.1
  have hlt := (rspOf mx).isLt
  generalize hN : S + hF.P + 8 = N at hlow h2 ⊢
  have hst : ∀ q, scratchRet mx N q → ∀ b ∈ σe.live, ¬ InRange b.1 b.2 q := fun q hx ↦ by
    subst hN
    exact (Z.stack hx).2.2
  refine ⟨hl.2.1, Fragment.apart_of_disjoint hl.2.2.2.2.1 (by omega) hl.2.1 ?_ fun q hq hx ↦ hst q hx b hb hq⟩
  unfold NoWrap
  rw [Fragment.sub_toNat (by omega)]
  omega

omit [CallShape] Z in
theorem task_image : ∃ r ∈ imageList tb, InRange r.1 r.2 (tb + addrOf inTaskDtpoffLabel) :=
  ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩), inRange_self Nat.one_pos⟩

/-- `IN_TASK` is clear. -/
theorem task : ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 := by
  have hT : ∀ i < T', ¬ TlsByte sc' i (tb + addrOf inTaskDtpoffLabel) := fun i hi hx ↦ by
    have h := Z.built.state.itOk.1
    have hq : InRange (sc'.tbs 0 + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
      rw [Z.tbs]
      exact inRange_self Nat.one_pos
    rcases hx with hx | hx | ⟨i0, l, hl, hx⟩
    · exact h.scratch _ hq (cell_regions hi hx)
    · exact h.shared _ hq (.inr (.inl ⟨i, hi, .inr hx⟩))
    · exact h.shared _ hq (.inr (.inr ⟨by omega, .inl ⟨i, i0, hi, .inr ⟨l, hl, hx⟩⟩⟩))
  have hS : ¬ StartStatic (tb + addrOf inTaskDtpoffLabel) := fun ⟨l, hl, hx⟩ ↦
    Z.entry.base.image.held.cellsOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, proveImageAll_statics.starts l hl, rfl⟩)) _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩) _ hx (inRange_self Nat.one_pos)
  have h0 : ProverAsm.Runtime.WordAt m2.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 := by
    have h := Z.built.state.inTask
    rwa [Z.tbs] at h
  refine h0.of_agree fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rw [show tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = tb + addrOf inTaskDtpoffLabel from BitVec.add_zero _]
  exact (Z.image_keep task_image hT hS).1

/-- **What `prove_execution` keeps at 3748**, where it holds the blocks `own`. -/
theorem kept {own : List (BitVec 64 × Nat)} (hdf : m'.df = false) (ho : ∀ b ∈ own, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' scE m' b) (hnd : own.Nodup) :
    ExecKept rt (S + hF.P + 8) σ cold T pool wp tb cell off sc ebl kbl mx σe T' pool' wp' scE own 0 m' := by
  have hrt := Z.entry.pre.1.1.1
  have hP := Z.carried.ready
  exact {
    rsp := by rw [Z.carried.rsp, Z.rsp]; exact (BitVec.sub_zero _).symm
    df := hdf
    saved := Z.saved
    ret := ProverAsm.Runtime.LibcWitness.retOf_congr rfl fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact Z.ret hi
    rt := Z.carried.rt
    live := fun b hb _ hn hs ↦ (Z.step.live b hb (fun h ↦ hn (Z.freed b h)) hs).1
    ready := hP
    tbs := ⟨Z.tbs, Z.offEq⟩
    samePool := Z.samePool
    count := Z.count
    inTask := Z.task
    tables := Z.tables
    hole := Z.hole.trans Z.carried.hole
    mem := Z.mem
    source := fun q hq ↦ by
      have sh : (PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σe T' sc'.tbs q) ∨ InRegions ((scE).regions T') q → ExecWrites (S + hF.P + 8) σ cold T pool wp tb sc ebl kbl mx q := fun h ↦
        (Z.step.shared q h).elim Z.loose_writes fun h ↦ .inr (.inr (.inr (.inl h)))
      rcases hq with hq | hq | ⟨i, hi, hq⟩ | ⟨b, hb, hq⟩
      · exact Z.loose_writes (Z.step.back q hq)
      · exact sh (.inl hq)
      · exact sh (.inr (cell_regions hi hq))
      · exact Z.loose_writes ((ho b hb).2 q hq).2
    taken := fun b hb hl _ ↦ by
      by_contra hn
      have h1 := Z.step.live b hl (fun h ↦ hn (.inl (Z.freed b h))) fun h ↦ hn (.inr h)
      refine hb.elim (fun hb ↦ ?_) h1.2
      have h0 := inRange_self (a := b.1) (Z.live0.2.2 b hl).2.2.2.2.1
      rcases ((ho b hb).2 b.1 h0).2 with h | h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
      · exact live_not_own Z.live0 hl h0 h
      · exact isNone_not_some h (live_mapped Z.live0 hl h0)
      · obtain ⟨i, hi, e⟩ := List.mem_map.mp hc
        exact hn (.inr (live_eq Z.live0 hl (e ▸ line_live Z.entry.base.poolReady (List.mem_range.mp hi) (by rw [show lineBlock (sc.lines i) = c from e]; exact h)) h0 h ▸ hc))
      · exact hn (.inl (live_eq Z.live0 hl (Z.entry.freed_live (Z.freed c hc)) h0 h ▸ Z.freed c hc))
    offLines := fun b hb hx ↦ by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      refine ((ho b hb).2 b.1 (Z.first (ho b hb).1)).1 (.inr (line_regions (List.mem_range.mp hi) ?_))
      rw [show lineBlock ((scE).lines i) = b from e]
      exact Z.first (ho b hb).1
    frame := {
      rule := Z.entry.layout.align
      stack := ⟨hrt.1.1, hrt.1.2.1, fun i hi ↦ (Z.stack (inRange_offset hi)).1⟩
      own := fun q hq ↦ (Z.stack hq).2.1
      live := fun b hb ↦ Z.offStack hb
      got := hrt.2.2.2.2.2 }
    image := {
      same := fun q hq ↦ Z.fixed hq
      off := fun q hq ↦ (Z.image hq).1
      threads := fun i hi q hq ↦ Z.built.state.image.workers i hi q hq
      places := fun h2 ↦ Z.places h2 }
    apart := {
      mine := fun q hq ↦ by
        obtain ⟨h1, h2, h3⟩ := Z.mine_off ho hq
        refine ⟨fun h ↦ h1 (.inl (.inl h)), fun h ↦ h1 (.inl (.inr h)), fun i hi h ↦ h1 (.inr ⟨i, hi, h⟩), fun e ↦ ?_, fun _ h ↦ ?_, h3⟩
        · obtain ⟨r, hr, hx⟩ := task_image
          exact h2 r hr (e ▸ hx)
        · obtain ⟨r, hr, hx⟩ := threadRo_fixed h
          exact h2 r (List.mem_append_left _ (List.mem_append_left _ hr)) hx
      powers := fun q hq ↦ by
        have h := Z.pow_keep hq
        refine ⟨h.some, h.own, h.pool.2.2, h.pool.1, fun h2 hx ↦ h.pool.2.1 ⟨h2, hx⟩, fun e ↦ ?_⟩
        rcases hq with hq | ⟨b, hb, hq⟩
        · exact Z.entry.base.image.held.cellsOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩)) _ (List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩) _ hq
            (e ▸ inRange_self Nat.one_pos)
        · exact (Z.image (e ▸ task_image)).1.2.2 b (gPow_live Z.tables.1 hb) hq }
    own := {
      live := fun b hb ↦ (ho b hb).1
      apart := hnd.imp_of_mem fun hb hc hne ↦ ProverAsm.Runtime.pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) Z.liveE.2.1 (ho _ hb).1 (ho _ hc).1 hne
      stack := fun b hb ↦ Z.offStack (ho b hb).1 } }

end AtPacket

#guard_axioms AtPacket.kept
#guard_axioms AtPacket.mine_new

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
