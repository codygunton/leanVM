module

public import ProverAsm.Contract.Prove.ColdMoved
public import ProverX64V3Clmul.Hints.Contract
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Contract.Layout.TraceFrame
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# `WarmStart` at the build's start with the pool put in place

`WarmStartAt.moved`: from a start with no pool (`WarmStartAt (some n)`), the build's facts at the setup's call
(`BeforeSetup`) and the setup's result
(`SetUp`, `PoolPlaced`), the start with the pool put in place (`Moved`) is a `WarmStart`, for the runtime with the least
invariant (`weakRt`). So the theorems of the build with a pool that is ready apply to it.

The start's line is `line0`, and `line` is the line at the setup's call. `GoneOk`: the blocks that may be gone by then
are the start's, off all that the build reads. `StartKept`: what the moved start keeps of the first one.

`hreads`: the bytes that the build reads through its arguments' pointers are off the image. Its writer is the caller of
the build.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverX64V3Clmul.Hints (tableLabel)
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Callees
open NativeRustcX64.Sym.Cfg (Unm)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

private theorem all_sub [Kraken.Labels] {tb : BitVec 64} : imageRegions proveImage tb ⊆ imageList tb := fun _ hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (prove_sub_all.all hr)
  · exact List.mem_append_right _ (prove_sub_all.cells tb hr)

private theorem writes_sub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel

private theorem kept_objs : ∀ o ∈ Obj.static (poolLabel, 16) :: spawnObjs,
    o ≠ .cell (inTaskDtpoffLabel, 1) ∧ o ≠ .static (gPowTablesLabel, 56) := by decide +kernel

/-- `TABLE` is one of the image's statics, and none that a setup or a dispatch uses. -/
private theorem table_obj : (Obj.static (tableLabel, ProverX64V3Clmul.Hints.tableBytes)).In proveImageAll ∧ ∀ o ∈ setupObjs, o ≠ .static (tableLabel, ProverX64V3Clmul.Hints.tableBytes) := by decide +kernel

private theorem tables_in : (Obj.static (gPowTablesLabel, 56)).In proveImageAll :=
    warmStatics_prove _ (by simp [warmStatics])

variable [Host] {rt : Runtime} {S Si : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {off n : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 p wp : BitVec 64}
      {line0 line : BitVec 64 × Nat} {gone : List (BitVec 64 × Nat)}
  {m0 m e : MachineData} {d' : DataMem} {q : BitVec 64}

/-- **The blocks that may be gone** at the setup's call: live at the start, off the frame, the stack, the caller's bytes
and `TABLES`' buffers. The start's line is one. -/
structure GoneOk (S : Nat) (σ0 : RtState) (a : BuildArgs) (m0 : MachineData) (line0 : BitVec 64 × Nat)
    (gone : List (BitVec 64 × Nat)) : Prop where
  line : lineBlock line0 ∈ gone
  live : ∀ b ∈ gone, 0 < b.2 → b ∈ σ0.live
  caller : RegionsApart gone (frameRegion S m0 :: callerRegions a m0)
  tables : RegionsApart gone (gPowBlocks m0.dmem)

/-- **What the pool's setup leaves at the moved start** `m1`: std's statics and those of the random keys are usable, and all that the pool, its threads and the scratches keep is the
dispatcher's scratch or number, or was at the start `m0` the runtime's, unmapped or in one of the blocks `gone`. -/
structure SetupLeft (σ0 : RtState) (tb : BitVec 64) (off : Nat) (gone : List (BitVec 64 × Nat)) (m0 : MachineData) (σ1 : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (m1 : MachineData) : Prop where
  std : StdUsable tb m1.dmem
  random : RandomStatics m1.dmem
  src : ∀ q, PoolMem p wp T m1.dmem q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ1 T sc.tbs q →
    (InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q) ∨ σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions gone q

/-- **What the moved start keeps of the build's start** `m0`: its bytes off the runtime, the image and the blocks `gone`
(`Firm`), `TABLES`, `TABLE`, the live blocks, and the places of the caller's bytes. What a dispatch or the threads use there is
off the bytes that are kept. `setup`: with two threads or more, what the setup leaves (`SetupLeft`). -/
structure StartKept (S : Nat) (σ0 : RtState) (tb cell : BitVec 64) (gone : List (BitVec 64 × Nat)) (a : BuildArgs)
    (m0 : MachineData) (σ1 : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (m1 : MachineData) : Prop where
  goneLive : ∀ b ∈ gone, 0 < b.2 → b ∈ σ0.live
  goneCaller : RegionsApart gone (frameRegion S m0 :: callerRegions a m0)
  goneTables : RegionsApart gone (gPowBlocks m0.dmem)
  same : ∀ q, Firm σ0 tb gone m0 q → m1.dmem.get? q = m0.dmem.get? q
  tables : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → m1.dmem.get? q = m0.dmem.get? q
  table : ∀ q, InRange (addrOf tableLabel) ProverX64V3Clmul.Hints.tableBytes q → m1.dmem.get? q = m0.dmem.get? q ∧
    ¬ Shared σ1 T p wp cell sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q
  live : ∀ b ∈ σ0.live, b ∉ gone → b ∈ σ1.live
  own : ∀ q, σ1.own q → σ0.own q ∨ Unm m0 q ∨ InRegions gone q
  caller : callerRegions a m1 = callerRegions a m0
  trace : traceBlocks m1.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m1) 56) =
    traceBlocks m0.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m0) 56)
  fresh : ∀ b ∈ σ1.live, b ∈ σ0.live ∨ ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q ∨ InRegions gone q
  fixed : ∀ q, InRegions proveImageAll.fixed q → m1.dmem.get? q = m0.dmem.get? q ∧
    ¬ Shared σ1 T p wp cell sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q
  off : ∀ q, Firm σ0 tb gone m0 q → ¬ Shared σ1 T p wp cell sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q
  setup : 2 ≤ T → SetupLeft σ0 tb sc.off gone m0 σ1 T p wp sc m1

omit [Host] in
/-- A block with a byte has a size. -/
private theorem pos_of {b : BitVec 64 × Nat} (h : InRange b.1 b.2 q) : 0 < b.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h

/-- **The start's line alone** may be gone. -/
theorem WarmStartAt.gone_line {cold : Option Nat} (F : WarmStartAt cold rt S σ0 tb off prog img steps a 1 pool wp0
    (coldScratch tb off line0) m0) : GoneOk S σ0 a m0 line0 [lineBlock line0] where
  line := List.mem_singleton_self _
  live b hb h0 := by
    obtain rfl := List.mem_singleton.mp hb
    exact (F.ready.tls 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h ↦ by
      have h0 : 0 < (lineBlock line0).2 := h0
      simp only [coldScratch] at h
      simp [lineBlock, h] at h0)
  caller q hq hx := by
    obtain ⟨b, hb, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hb
    exact F.scratchOff q ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr Nat.one_pos, List.mem_cons_of_mem _
      List.mem_cons_self⟩, hq⟩ hx
  tables q hq hx := by
    obtain ⟨b, hb, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hb
    exact (F.placed.buffers q hx).2 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr Nat.one_pos,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩

/-- A block that the build got since the start is not the start's line. -/
theorem WarmStartAt.fresh_ne {cold : Option Nat} (F : WarmStartAt cold rt S σ0 tb off prog img steps a 1 pool wp0
    (coldScratch tb off line0) m0) {dm : DataMem} (hla : LiveApart σ dm) {b : BitVec 64 × Nat} {d : MachineData}
    (h : ProverAsm.Commit.X64.Keep.FreshK σ0 σ m0 b d) : b ≠ lineBlock line0 := fun he ↦
  h.2.1 (he ▸ F.gone_line.live _ (List.mem_singleton_self _) (he ▸ (hla.2.2 _ h.1).2.2.2.2.1))

/-- **The caller's bytes are firm**: those of the stack, the frame, the arguments and the layout. -/
theorem WarmStartAt.firm (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line0)
    m0)
    (hG : GoneOk S σ0 a m0 line0 gone) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hq : InRegions (frameRegion S m0 :: callerRegions a m0) q) :
    Firm σ0 tb gone m0 q := by
  have hline : ¬ InRegions gone q := fun hx ↦ hG.caller q hx hq
  have offLive : ∀ {b}, b ∈ σ0.live → InRange b.1 b.2 q → ¬ InRegions (imageRegions proveImage tb) q :=
      fun hb hx ⟨r, hr, hin⟩ ↦
    ((F.image r (all_sub hr)).2 q hin).2 _ hb hx
  obtain ⟨r, hr, hin⟩ := id hq
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨F.frame_isSome hin, ?_, fun ⟨r, hr, hx⟩ ↦ F.imageOffFrame q ⟨r, all_sub hr, hx⟩ ⟨_, List.mem_singleton_self
      _, hin⟩, hline⟩
    exact (F.frame_split hin).elim (fun h ↦ F.runtime.2.2.2.1 q h) fun h ↦ F.frame.byte (rsp_frag h)
  · rcases List.mem_append.mp hr with hr | hr
    · have hc := (F.mine hr).2.2 q hin
      refine ⟨hc.some, hc.own, ?_, hline⟩
      rcases List.mem_append.mp hr with h | h
      · exact fun ⟨r', hr', hx⟩ ↦ hreads q ⟨r', all_sub hr', hx⟩ ⟨r, h, hin⟩
      · exact offLive (F.arg_live h) hin
    · have hb := (F.layout_live hr).2
      have hla := F.runtime.2.2.1
      refine ⟨live_isSome hla hb hin, fun ho ↦ ?_, offLive hb hin, hline⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact hla.1 _ hb i hi ho

/-- **The setup's result gives `SetupLeft` at the start with the pool put in place**, from the same facts as `WarmStartAt.moved`. -/
theorem Moved.setupLeft (M : Moved σ0 tb off gone m0 e d') (B : BeforeSetup rt S σ0 tb off gone line m0 σ m)
    (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e) (hl : ImageLink proveImage tb) (hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q)
    (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S) (hS : S ≤ (rspOf m0).toNat) (hst : ∀ q, scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q → Firm σ0 tb gone m0 q) :
    SetupLeft σ0 tb off gone m0 (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (setUpScratches σ' off line) { m0 with dmem := d' } := by
  have hin : ∀ o ∈ coldObjs, o ∈ setupObjs ∧ o ≠ .cell (inTaskDtpoffLabel, 1) := by decide +kernel
  obtain ⟨v1, v2, -⟩ := cold_values (tb := tb) (d := e.dmem) (d' := d') fun o ho q hq ↦ M.obj B su hl hsi hi hS8 hS (hin o ho).1 (hin o ho).2 hq
  refine ⟨v1 su.std, v2 su.random, fun q hq ↦ ?_⟩
  have hpm := ProverX64V3Clmul.Runtime.poolMem_congr_of (p := p) (fun h2 q hq ↦ M.array B su hl h2 hsi hst hq) q
  rcases su.src q (hq.imp_left hpm.mp) with h | h | ⟨h, -⟩
  · exact .inl h
  · exact .inr (B.line_start h)
  · exact .inr (h.elim (B.own q) B.unm)

/-- **The start with the pool put in place** is a `WarmStart`, and keeps the start's facts. -/
theorem WarmStartAt.moved (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0
    (coldScratch tb off line0)
    m0)
    (hG : GoneOk S σ0 a m0 line0 gone) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
    (buildReads proveBuildLoc m0))
    (B : BeforeSetup rt S σ0 tb off gone line m0 σ m) (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (hpl : PoolPlaced σ' n p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) e.dmem)
    (M : Moved σ0 tb off gone m0 e d') (h2 : 2 ≤ n) (hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q) :
    WarmStart (weakRt rt σ'.tls σ'.thr) S (movedRt σ0 σ σ' gone (lineBlock line)) tb off prog img steps a n p wp
        (setUpScratches σ' off line)
      { m0 with dmem := d' } ∧
    StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a m0 (movedRt σ0 σ σ' gone (lineBlock line)) n p wp
      (setUpScratches σ' off line) { m0 with dmem := d' } := by
  have hS8 := F.eight
  have hS := F.runtime.1.1
  have hi : ImageOffFrame S tb m0 := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, all_sub hr, hq⟩ hx
  have caller : ∀ q, InRegions (frameRegion S m0 :: callerRegions a m0) q → Firm σ0 tb gone m0 q := fun q hq ↦
      F.firm hG hreads hq
  have inR : ∀ {rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} {q}, r ∈ rs → InRange r.1 r.2 q → InRegions rs q :=
      fun h hq ↦ ⟨_, h, hq⟩
  have hst : ∀ q, scratchRet m0 S q ∨ Fragment.InFrag m0 2888 q → Firm σ0 tb gone m0 q := fun q hq ↦
      caller q (inR List.mem_cons_self (by
    rcases hq with hq | hq
    · exact F.in_frame.mpr (by
        have h1 := F.runtime.1.2.1
        have hx : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) q := hq
        rw [NativeRustcX64.Sym.inRange_iff (by rw [Fragment.sub_toNat hS]; omega), Fragment.sub_toNat hS] at hx
        omega)
    · exact F.frame_of (.inr hq)))
  have same : ∀ q, InRegions (frameRegion S m0 :: callerRegions a m0) q → d'.get? q = m0.dmem.get? q := fun q hq ↦
      M.same_firm B (caller q hq)
  -- a byte that is live at the start
  have liveOld : ∀ {b}, b ∈ σ0.live → ∀ q, InRange b.1 b.2 q → ¬ InRegions gone q →
      d'.get? q = m0.dmem.get? q :=
    fun {b} hb q hq hln ↦ M.same_firm B ⟨live_isSome F.runtime.2.2.1 hb hq, fun ho ↦ by
      obtain ⟨i, hi', rfl⟩ := range_offset hq
      exact F.runtime.2.2.1.1 b hb i hi' ho, fun ⟨r, hr, hx⟩ ↦ ((F.image r (all_sub hr)).2 q hx).2 b hb hq, hln⟩
  -- a byte of the image is in no block that may be gone
  have imgGone : ∀ {r}, r ∈ imageList tb → ∀ {q}, InRange r.1 r.2 q → ¬ InRegions gone q := fun hr _ hq ⟨b, hb, hx⟩ ↦
    ((F.image _ hr).2 _ hq).2 b (hG.live b hb (pos_of hx)) hx
  -- a byte of the image that the setup does not write
  have imgOld : ∀ {r}, r ∈ imageList tb → ∀ {q}, InRange r.1 r.2 q →
      (∀ o ∈ Obj.cell (scratchDtpoffLabel, scratchCellBytes) :: Obj.static (poolLabel, 16) :: spawnObjs, ¬ InRange
          (o.at tb).1 (o.at tb).2 q) →
      d'.get? q = m0.dmem.get? q := fun {r} hr {q} hq hno ↦ by
    obtain ⟨h1, h3⟩ := F.image r hr
    refine M.old q ?_
    rintro (hx | hx | (hx | hx) | ⟨o, ho, hx⟩)
    · exact (h3 q hq).1 hx
    · have := BarFix.mapped h1 hq
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
    · rw [scratchCell_obj B.cold.loader.scratch] at hx
      exact hno _ List.mem_cons_self hx
    · exact imgGone hr hq hx
    · exact hno o (List.mem_cons_of_mem _ ho) hx
  have inAll : ∀ {o : Obj}, o ∈ Obj.cell (scratchDtpoffLabel, scratchCellBytes) :: Obj.static (poolLabel, 16) ::
      spawnObjs → o.In proveImageAll :=
    fun ho ↦ setupObj_in setup_sub_proveAll ((List.mem_cons.mp ho).elim (fun h ↦ h ▸ scratch_obj) fun h ↦ writes_sub h)
  have fixOld : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → d'.get? q = m0.dmem.get? q := fun r hr q hq ↦
    imgOld (fixed_region (tb := tb) hr) hq fun o ho hx ↦ obj_fixed F.link (inAll ho) hr hq hx
  have tabOld : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d'.get? q = m0.dmem.get? q := fun q hq ↦
    imgOld (Obj.region (tb := tb) tables_in) hq fun o ho hx ↦ obj_disjoint F.link (inAll ho) tables_in (by
      rcases List.mem_cons.mp ho with rfl | ho
      · nofun
      · exact (kept_objs o ho).2) hx hq
  have itOld : d'.get? (tb + addrOf inTaskDtpoffLabel) = m0.dmem.get? (tb + addrOf inTaskDtpoffLabel) := by
    have hin : InRange ((Obj.at tb (.cell (inTaskDtpoffLabel, 1))).1) 1 (tb + addrOf inTaskDtpoffLabel) :=
        inRange_self (by decide)
    have ho1 : (Obj.cell (inTaskDtpoffLabel, 1)).In proveImageAll := setupObj_in setup_sub_proveAll inTask_obj
    exact imgOld (Obj.region (tb := tb) ho1) hin fun o ho hx ↦ obj_disjoint F.link (inAll ho) ho1 (by
      rcases List.mem_cons.mp ho with rfl | ho
      · decide
      · exact (kept_objs o ho).1) hx hin
  have notOwn : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ InRegions gone q →
      ¬ (movedRt σ0 σ σ' gone (lineBlock line)).own q := fun q h ho hg ↦ not_own_moved B su h ho hg
  -- a live block of the moved state is off what was data memory and not the runtime's, but for the start's blocks
  have liveNew : ∀ b ∈ (movedRt σ0 σ σ' gone (lineBlock line)).live, b ∉ σ0.live →
      ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ InRegions gone q → ¬ InRange b.1 b.2 q :=
    fun b hb hn q hm ho hg hq ↦ not_loose hm ho hg ((movedRt_live B su hb).resolve_left hn q hq)
  have liveKeep : ∀ b ∈ σ0.live, b ∉ gone → b ∈ (movedRt σ0 σ σ' gone (lineBlock line)).live := fun b hb hg ↦
    mem_movedRt.mpr ⟨su.kept.live b ((B.live b hb).resolve_left hg), fun h ↦ hg (h.2.1 hb)⟩
  have selfByte : ∀ {b}, b ∈ σ0.live → InRange b.1 b.2 b.1 := fun hb ↦
    inRange_self (F.runtime.2.2.1.2.2 _ hb).2.2.2.2.1
  have offTab : ∀ {b}, b ∈ gPowBlocks m0.dmem → b ∈ σ0.live → ∀ q, InRange b.1 b.2 q → ¬ InRegions gone q :=
    fun hb _ q hq hx ↦ hG.tables q hx ⟨_, hb, hq⟩
  -- the lists of blocks and pointers
  have frameSame : ∀ {o w : Nat}, o + w ≤ 2888 → ∀ i < w, d'.get? (frameAt m0 o + BitVec.ofNat 64 i) = m0.dmem.get?
      (frameAt m0 o + BitVec.ofNat 64 i) :=
    fun {o w} ho i hi' ↦ same _ (inR List.mem_cons_self (F.frame_of_rsp (by
      show InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega))))
  have eExec : proveBuildLoc.exec { m0 with dmem := d' } = proveBuildLoc.exec m0 := by
    show BitVec.ofNat 64 (wordOf d' (frameAt m0 192) 8) = BitVec.ofNat 64 (wordOf m0.dmem (frameAt m0 192) 8)
    rw [ProverAsm.Runtime.wordOf_congr fun i hi' ↦ frameSame (o := 192) (w := 8) (by decide) i hi']
  have regSame : ∀ {r}, r ∈ argRegions a m0 → ∀ q, InRange r.1 r.2 q → d'.get? q = m0.dmem.get? q := fun hr q hq ↦
    same q (inR (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) hq)
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → r ∈ argRegions a m0 := fun h ↦ List.mem_append_left _ h
  have progWord : ∀ o, o + 8 ≤ 24 → wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) o) 8 =
      wordOf m0.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) o) 8 := fun o ho ↦
          ProverAsm.Runtime.wordOf_congr fun i hi' ↦ by
    refine regSame (r := (proveBuildLoc.program m0, 24)) (rd (by simp [buildReads])) _ ?_
    show InRange (proveBuildLoc.program m0) 24 (proveBuildLoc.program m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have eReads : buildReads proveBuildLoc { m0 with dmem := d' } = buildReads proveBuildLoc m0 := by
    unfold buildReads
    rw [eExec]
    show [_, _, _, (BitVec.ofNat 64 (wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) 8) 8),
      48 * wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) 16) 8)] = _
    rw [progWord 8 (by decide), progWord 16 (by decide)]
    rfl
  have eTrace : traceBlocks d' (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m0) 56) =
      traceBlocks m0.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m0) 56) := by
    refine (F.args.1.2.2.2.2.2.1.congr fun q hq ↦ ?_).2
    rcases hq with hq | ⟨b, hb, hq⟩
    · refine regSame (r := (proveBuildLoc.exec m0, 296)) (rd (by simp [buildReads])) q ?_
      obtain ⟨i, hi', rfl⟩ := range_offset hq
      show InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 56 + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    · exact regSame (List.mem_append_right _ (List.mem_append_right _ hb)) q hq
  have eLayout : layoutBlocks a.layout d' (proveBuildLoc.layout m0) = layoutBlocks a.layout m0.dmem
      (proveBuildLoc.layout m0) := by
    refine layoutBlocks_move F.args.2.2.2.2 (fun i hi' ↦ frameSame (o := 2432) (w := 208) (by decide) i hi') fun q
        ⟨b, hb, hq⟩ ↦ ?_
    exact same q (inR (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) hq)
  have eArgs : argRegions a { m0 with dmem := d' } = argRegions a m0 := by
    unfold argRegions
    rw [eReads, eExec, eTrace]
  have eCaller : callerRegions a { m0 with dmem := d' } = callerRegions a m0 := by
    unfold callerRegions
    rw [eArgs]
    exact congrArg _ eLayout
  have eTab : gPowBlocks d' = gPowBlocks m0.dmem := gPowBlocks_same fun i hi' ↦ tabOld _ (inRange_offset hi')
  -- what the setup made is off the caller's bytes and off what the image fixes
  have clearNot : ∀ {q}, Clear σ tb off line m q → ¬ Shared (movedRt σ0 σ σ' gone (lineBlock line)) n p wp
      (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) d' q ∨
      InRegions (imageRegions proveImage tb) q := fun {q} c ↦ by
    by_cases hx : Shared (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel)
        (setUpScratches σ' off line) d' q
    · refine .inr ?_
      obtain ⟨c1, -, -⟩ := su.clear h2 c
      rcases (M.shared B su hl h2 hsi hst).mp hx with (h | h | h | h | h) | h
      · exact absurd (.inl h) c1
      · exact ⟨_, Obj.region (o := .static (topologyLabel, 24)) (setupObj_in setup_sub_prove (by decide +kernel)),
          Nat.lt_of_lt_of_le h (show topoBytes ≤ 24 by decide)⟩
      · exact ⟨_, Obj.region (o := .static (poolLabel, 16)) (setupObj_in setup_sub_prove (by decide +kernel)),
          Nat.lt_of_lt_of_le h (show poolStaticBytes ≤ 16 by decide)⟩
      · exact absurd h c.word
      · exact ⟨_, Obj.region (o := .static (globalPanicCountLabel, 8)) (setupObj_in setup_sub_prove (by
          decide +kernel)), h⟩
      · exact absurd (.inr (.inr h)) c1
    · exact .inl hx
  have late : ∀ {q}, PoolLate (movedRt σ0 σ σ' gone (lineBlock line)) p wp n σ'.tls d' q →
      Shared (movedRt σ0 σ σ' gone (lineBlock line)) n p wp
      (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) d' q := fun h ↦ by
    rcases h with h | ⟨-, h | ⟨i, -, hi', h⟩⟩
    · exact .inl (.inl h)
    · exact .inr (.inr ⟨h2, h⟩)
    · exact .inr (.inl ⟨i, hi', .inr h⟩)
  have R := M.ready B su hl h2 hsi hi hS8 hS hst
  have hrt := M.runtime B su hl hsi hst F.runtime F.frame.got
  -- a byte of the image that is in no object of a setup or a dispatch
  have idleClear : ∀ {r}, r ∈ imageList tb → ∀ {q}, InRange r.1 r.2 q → (∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q) →
      Clear σ tb off line m q := fun {r} hr {q} hq hn ↦ by
    obtain ⟨h1, h3⟩ := F.image r hr
    have hm := BarFix.mapped h1 hq
    have ho := (h3 q hq).1
    have hg := imgGone hr hq
    exact ⟨B.kept q ho hg hm, fun hx ↦ not_loose hm ho hg (B.own q hx),
      fun hx ↦ hn _ scratch_obj (by rwa [scratchCell_obj B.cold.loader.scratch] at hx), fun hx ↦ hn _ worker_obj hx,
      fun hx ↦ not_loose hm ho hg (B.line_start hx), fun l hl' hx ↦ hn _ (start_obj l hl') hx⟩
  have idleNot : ∀ {r}, r ∈ imageList tb → ∀ {q}, InRange r.1 r.2 q → (∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q) →
      ¬ Shared (movedRt σ0 σ σ' gone (lineBlock line)) n p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) d' q := fun {_} hr {q} hq hn hx ↦ by
    have c := idleClear hr hq hn
    obtain ⟨c1, -, -⟩ := su.clear h2 c
    rcases (M.shared B su hl h2 hsi hst).mp hx with (h | h | h | h | h) | h
    · exact absurd (.inl h) c1
    · exact hn (.static (topologyLabel, 24)) (by decide +kernel) (Nat.lt_of_lt_of_le h (show topoBytes ≤ 24 by decide))
    · exact hn (.static (poolLabel, 16)) (by decide +kernel) (Nat.lt_of_lt_of_le h (show poolStaticBytes ≤ 16 by decide))
    · exact absurd h c.word
    · exact hn (.static (globalPanicCountLabel, 8)) (by decide +kernel) h
    · exact absurd (.inr (.inr h)) c1
  have fixedIdle : ∀ {r}, r ∈ proveImageAll.fixed → ∀ {q}, InRange r.1 r.2 q → ∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q := fun hr _ hq _ ho ↦
    obj_fixed F.link (setupObj_in setup_sub_proveAll ho) hr hq
  have fixedClear : ∀ {q}, InRegions proveImageAll.fixed q → Clear σ tb off line m q := fun {_} ⟨_, hr, hq⟩ ↦ idleClear (fixed_region (tb := tb) hr) hq (fixedIdle hr hq)
  have tableIdle : ∀ {q}, InRange (addrOf tableLabel) ProverX64V3Clmul.Hints.tableBytes q → ∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q := fun hq o ho hx ↦
    obj_disjoint F.link (setupObj_in setup_sub_proveAll ho) table_obj.1 (table_obj.2 o ho) hx hq
  refine ⟨{
    rows := F.rows
    counters := F.counters
    layout := F.layout
    admitted := F.admitted
    args := by
      have h := at_foot F.args d' fun q hq ↦ by
        rcases hq with ⟨r, hr, hq⟩ | hq | ⟨b, hb, hq⟩
        · exact regSame hr q hq
        · obtain ⟨i, hi', rfl⟩ := range_offset hq
          exact frameSame (o := 2432) (w := 208) (by decide) i hi'
        · exact same q (inR (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) hq)
      show ExecAt d' (proveBuildLoc.exec { m0 with dmem := d' }) a ∧ _
      rw [eExec]
      exact h
    liveIn := by
      show wordOf d' (frameAt m0 112) 8 = wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) 16) 8
      rw [progWord 16 (by decide), ProverAsm.Runtime.wordOf_congr fun i hi' ↦ frameSame (o := 112) (w := 8) (by decide)
          i hi']
      exact F.liveIn
    eight := hS8
    frame := ⟨F.frame.low, F.frame.top, fun i hi' ↦ by
        have := hst _ (.inr (rsp_frag (inRange_offset hi')))
        exact M.some_of_start B su this.mapped this.own this.gone, fun i hi' ↦ by
        have := hst _ (.inr (inRange_offset hi'))
        exact notOwn _ this.mapped this.own this.gone, F.frame.got, fun b hb ↦ ?_⟩
    stackOffLive := fun b hb ↦ ?_
    align := F.align
    df := F.df
    runtime := hrt
    link := F.link
    buildLink := F.buildLink
    file := F.file.of_same fixOld
    loader := F.loader.of_same fixOld
    image := fun r hr ↦ by
      obtain ⟨h1, h3⟩ := F.image r hr
      refine ⟨fun i hi' ↦ M.some_of_start B su (h1 i hi') (h3 _ (inRange_offset hi')).1
          (imgGone hr (inRange_offset hi')),
        fun q hq ↦ ?_⟩
      have hm := BarFix.mapped h1 hq
      have hg := imgGone hr hq
      refine ⟨notOwn q hm (h3 q hq).1 hg, fun b hb hx ↦ ?_⟩
      by_cases h0 : b ∈ σ0.live
      · exact (h3 q hq).2 b h0 hx
      · exact liveNew b hb h0 q hm (h3 q hq).1 hg hx
    imageOffFrame := F.imageOffFrame
    hole := fun q hq ↦ by
      rw [M.new q (.inr (.inl (F.hole q hq)))]
      exact su.hole q hq
    tables := gPowTables_carry F.tables (fun i hi' ↦ by
        have hr := Obj.region (tb := tb) tables_in
        obtain ⟨h1, h3⟩ := F.image _ hr
        exact notOwn _ (h1 i hi') (h3 _ (inRange_offset hi')).1 (imgGone hr (inRange_offset hi'))) (fun i hi' ↦
            tabOld _ (inRange_offset hi'))
            (fun b hb hbl ↦ liveKeep b hbl fun hg ↦ offTab hb hbl _ (selfByte hbl) ⟨b, hg, selfByte hbl⟩)
      fun b hb hbl q hq ↦ liveOld hbl q hq (offTab hb hbl q hq)
    built := by
      show wordOf d' (addrOf gPowTablesLabel + 48#64) 4 = 0
      rw [ProverAsm.Runtime.wordOf_congr fun i hi' ↦ tabOld _ (by
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega))]
      exact F.built
    tablesOff := by
      show RegionsApart (gPowBlocks d') _
      rw [eTab, eCaller]
      exact F.tablesOff
    owned := fun b hb ↦ by
      rw [eExec] at hb
      rw [show traceBlocks ({ m0 with dmem := d' } : MachineData).dmem _ = _ from eTrace,
        show layoutBlocks a.layout ({ m0 with dmem := d' } : MachineData).dmem
            (proveBuildLoc.layout { m0 with dmem := d' }) = _ from eLayout] at hb
      have hbl := F.owned b hb
      refine liveKeep b hbl fun hg ↦ hG.caller b.1 ⟨b, hg, selfByte hbl⟩ (inR (List.mem_cons_of_mem _ ?_)
          (selfByte hbl))
      rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_right _ hb)
      · exact List.mem_append_right _ hb
    layoutOffTaken := by
      show RegionsApart (layoutBlocks a.layout d' (proveBuildLoc.layout m0)) _
      rw [eLayout]
      exact F.layoutOffTaken
    regions := by
      rw [eArgs]
      refine ⟨fun r hr ↦ ⟨(F.regions.1 r hr).1, fun i hi' ↦ ?_, (F.regions.1 r hr).2.2⟩, F.regions.2⟩
      have hc := (F.mine hr).2.2 _ (inRange_offset hi')
      exact notOwn _ hc.some hc.own fun hx ↦ hG.caller _ hx
        (inR (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) (inRange_offset hi'))
    frameOff := by rw [eArgs]; exact F.frameOff
    readsOff := by rw [eReads]; exact F.readsOff
    tbs := su.main
    offEq := rfl
    ready := R
    places := fun _ ↦ M.places B su hl h2 hsi hst
    placed := ⟨fun q hq ↦ hpl.scratch q ((M.shared B su hl h2 hsi hst).mp hq), hpl.starts, hpl.tables, fun q hq ↦ ?_⟩
    inTask := F.inTask.of_agree fun i hi' ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      exact itOld
    scratchOff := by
      rw [eCaller]
      exact fun q hq hx ↦ (su.clear h2 ((caller q hx).clear B)).2.1 hq
    offPool := by
      rw [eCaller]
      exact fun b hb q hq hx ↦ ((clearNot ((caller q ⟨b, hb, hq⟩).clear B)).resolve_right (caller q ⟨b, hb, hq⟩).image)
          (late hx)
    tlsOffImage := fun i hi' q hq hx ↦ by
      obtain ⟨c1, c2, -⟩ := su.clear h2 (fixedClear hx)
      rcases hq with hq | hq | ⟨h0, hq⟩
      · exact c2 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', List.mem_cons_self⟩, hq⟩
      · exact c1 (.inr (.inr (.inl ⟨i, hi', .inr hq⟩)))
      · exact c1 (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi', .inr hq⟩⟩)))
    thread := fun _ ho q hq hx ↦ ?_ }, {
    goneLive := hG.live
    setup := fun _ ↦ M.setupLeft B su hl hsi hi hS8 hS hst
    goneCaller := hG.caller
    goneTables := hG.tables
    same := fun q hq ↦ M.same_firm B hq
    tables := tabOld
    table := fun q hq ↦
      have hr := Obj.region (tb := tb) table_obj.1
      ⟨imgOld hr hq fun o ho ↦ tableIdle hq o ((List.mem_cons.mp ho).elim (fun h ↦ h ▸ scratch_obj) fun h ↦ writes_sub h), idleNot hr hq (tableIdle hq),
        (su.clear h2 (idleClear hr hq (tableIdle hq))).2.1⟩
    live := liveKeep
    own := fun q hq ↦ movedRt_own B su hq
    caller := eCaller
    trace := by rw [eExec]; exact eTrace
    fresh := fun b hb ↦ movedRt_live B su hb
    fixed := fun q hq ↦
      let ⟨r, hr, hx⟩ := id hq
      ⟨fixOld r hr q hx, idleNot (fixed_region (tb := tb) hr) hx (fixedIdle hr hx), (su.clear h2 (fixedClear hq)).2.1⟩
    off := fun q hq ↦ ⟨(clearNot (hq.clear B)).resolve_right hq.image, (su.clear h2 (hq.clear B)).2.1⟩ }⟩
  · by_cases h0 : b ∈ σ0.live
    · exact F.frame.live b h0
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (hrt.2.2.1.2.2 b hb).2.2.2.2.1 (by decide) fun i hi' ↦ ?_
      have := hst (rspOf m0 - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) (.inr (inRange_offset hi'))
      exact liveNew b hb h0 _ this.mapped this.own this.gone
  · by_cases h0 : b ∈ σ0.live
    · exact F.stackOffLive b h0
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (hrt.2.2.1.2.2 b hb).2.2.2.2.1 (by omega) fun i hi' ↦ ?_
      have := hst (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) (.inl (inRange_offset hi'))
      exact liveNew b hb h0 _ this.mapped this.own this.gone
  · obtain ⟨b, hb, hx⟩ := hq
    have hb : b ∈ gPowBlocks m0.dmem := eTab ▸ hb
    have hbl := gPow_live F.tables hb
    have f : Firm σ0 tb gone m0 q := ⟨live_isSome F.runtime.2.2.1 hbl hx, fun ho ↦ by
      obtain ⟨i, hi', rfl⟩ := range_offset hx
      exact F.runtime.2.2.1.1 b hbl i hi' ho, fun ⟨r, hr, hy⟩ ↦ ((F.image r (all_sub hr)).2 q hy).2 b hbl hx,
        fun hy ↦ hG.tables q hy ⟨b, hb, hx⟩⟩
    have c := f.clear B
    exact ⟨(clearNot c).resolve_right f.image, (su.clear h2 c).2.1⟩
  · rw [eReads] at hx
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨b, hb, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hb
    have f := caller q (inR (List.mem_cons_of_mem _ (List.mem_append_left _ (rd hr))) hx)
    have hbl := ((R.1.2.2.2.2.2.2.1 h2).2.2.1 0 (by omega) ho).1
    refine liveNew _ hbl (fun h0 ↦ ?_) q f.mapped f.own f.gone hq
    have hp : InRange (threadOf d' wp 0) threadBytes (threadOf d' wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64
        0) := by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by decide)
    have hm : PoolMem p wp n d' (threadOf d' wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 0) :=
      ⟨h2, .inr (.inr ⟨0, by omega, ho, inRange_offset (by decide)⟩)⟩
    generalize threadOf d' wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 0 = x at hp hm
    have hm' := (ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq ↦ M.array B su hl h2 hsi hst hq) x).mp hm
    refine (Firm.clear B (⟨live_isSome F.runtime.2.2.1 h0 hp, fun ho ↦ ?_, fun ⟨r, hr, hy⟩ ↦
        ((F.image r (all_sub hr)).2 x hy).2 _ h0 hp,
      fun ⟨b', hb', hy⟩ ↦ f.gone ⟨_, live_eq F.runtime.2.2.1 (hG.live b' hb' (pos_of hy)) h0 hy hp ▸ hb', hq⟩⟩ :
          Firm σ0 tb gone m0 x)).not_src su (.inl hm')
    obtain ⟨i, hi', rfl⟩ := range_offset hp
    exact F.runtime.2.2.1.1 _ h0 i hi' ho

end

#guard_axioms WarmStartAt.moved

end ProverAsm.Contract.Prove.EntryImage
