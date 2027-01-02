module

public import ProverAsm.Contract.Prove.WarmReturn
public import ProverAsm.Contract.Prove.LateLink
public import ProverAsm.Contract.Prove.LeftHeld
public import ProverAsm.Contract.Prove.ImageReturn
public import ProverAsm.Contract.Prove.TranscriptSizes
public import ProverAsm.Contract.Bus.LayoutMove
public import ProverAsm.Contract.Prove.WitnessKept
import ProverAsm.Heavy

/-!
# The state at 2656 for a pool that is set up

`WarmStart.endAt`: from a warm start (`WarmStart`) and the build's end (`BuildEndAt`), the facts of the state at 2656
that
the commitment and the transcript start from (`EndAt`): the runtime, the pool, the image and the tables of powers as at
118; the `Witness` that `Columns::build` gives; its committed stack in the buffer of 1856, live and off all that the
code still uses; the layout; the sizes; the program's IV and the public input.

`WarmStart.kept`: a live block that the build does not free, off the pool and the scratches, is as it was.

**Open.** A `WarmStart` at 118; the seed's bytes there (`SeedIn`) and the blocks that the caller keeps (`Keeps`); that
no block of the layout is one of the trace's (`At118At.layout_old` gives it).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Ood.Entry (lateStat lendOff_build piBytes_len LendOff LateIn)
open ProverAsm.Commit.X64.Keep (OffHeap)
open ProverAsm.Contract.Transcript (ivAddr piBytes ProveSizes proveSizes_of_witness)
open ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

/-- The transcript's seed: the program's IV in the program, and the public input's bytes at `w`. -/
def seedRegions (w : BitVec 64) (m : MachineData) : List (BitVec 64 × Nat) := [(reg m .r12 + 184#64, 32), (w, 48)]

/-- **The transcript's seed at 118**: its bytes, in memory that no one owns or writes. -/
structure SeedIn [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches)
    (iv pi : LeanVM.Protocol.Digest256) (w : BitVec 64) (m : MachineData) : Prop where
  slot : frameWord m 472 = w.toNat
  iv : BytesAt m.dmem (reg m .r12 + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes iv)
  pi : BytesAt m.dmem w (piBytes pi)
  noWrap : ∀ r ∈ seedRegions w m, NoWrap r.1 r.2
  off : ∀ q, InRegions (seedRegions w m) q → OffHeap σ q ∧ ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q ∧
    ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q
  scratch : ScratchPre T sc (seedRegions w m)
  offPool : BlocksOffPool σ pool wp T sc.tbs m.dmem (seedRegions w m)

/-- **The state at 2656 and at 2658**, the runtime at `σ'`, for a build that started at `m` with the runtime at `σ`. `w`
is what `Columns::build` gives, `Q` the length and the address of the committed stack at 1856, `iv`, `pi` and `p` the
transcript's seed (`SeedIn`), `hold` blocks that the caller keeps (`Keeps`), `bs` the trace's blocks, none once the
trace is dropped. -/
structure EndAt [Host] (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp tb : BitVec 64) (tlsOff : Nat)
    (sc : Scratches) (a : BuildArgs) (w : ProverAsm.Model.Witness.Columns.StackWitness) (Q : BitVec 64 × BitVec 64)
    (iv pi : LeanVM.Protocol.Digest256) (p : BitVec 64) (hold bs : List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop where
  build : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w
  rsp : rspOf m' = rspOf m
  regs : RegsAt proveBuildLoc.regs m m'
  slots : SlotsAt (proveBuildLoc.slots m) m'.dmem
  state : LateState rt (imageM m) S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList Q.1.toNat m'
  main : σ'.tls 0 = σ.tls 0
  places : 2 ≤ T → PoolPlaces σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem
  placed : PoolPlaced σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc m'.dmem
  file : FileAt proveImageAll m'.dmem
  loader : LoaderAt proveImageAll tlsOff m'
  image : ∀ r ∈ imageList tb, Mapped m'.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q
  tables : GPowTablesAt σ' m'.dmem
  built : TablesBuilt m'.dmem
  tablesSame : gPowBlocks m'.dmem = gPowBlocks m.dmem
  tablesBytes : ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks m.dmem) q → m'.dmem.get? q = m.dmem.get? q
  tablesApart : TablesApart S T wp sc bs m'
  msg : proveCommitLoc.msg m' = Q.2
  msgNe : Q.2 ≠ 0
  msgCap : frameWord m' 1824 = Q.1.toNat
  msgLen : w.q.toList.length = Q.1.toNat
  msgStack : OffStack m' S Q.2 (8 * Q.1.toNat)
  msgFrame : Apart Q.2 (8 * Q.1.toNat) (rspOf m') 2888
  msgOff : ∀ q, InRange Q.2 (8 * Q.1.toNat) q →
    ¬ PoolLate σ' pool wp T sc.tbs m'.dmem q ∧ ¬ InRegions (sc.regions T ++ gPowBlocks m'.dmem) q
  caps : frameWord m' 1848 = 36 ∧ frameWord m' 1872 = 27
  witness : WitnessKept a w m'
  witnessOff : ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness m), b ∉ bs ∧
    ∀ q, InRange b.1 b.2 q → ¬ scratchRet m' S q
  witnessPool : ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness m), ∀ q, InRange b.1 b.2 q → ¬ PoolLate σ' pool wp T sc.tbs m'.dmem q ∧ ¬ InRegions (sc.regions T) q
  layoutFree : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ bs
  layoutPool : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), ∀ q, InRange b.1 b.2 q → ¬ scratchRet m' S q ∧ ¬ PoolLate σ' pool wp T sc.tbs m'.dmem q ∧ ¬ InRegions (sc.regions T) q
  layoutAt : LayoutAt m'.dmem (frameAt m' 1896) a.layout
  layoutSame : layoutBlocks a.layout m'.dmem (frameAt m' 1896) = layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)
  mu : frameWord m' 1992 = a.layout.shape.mu
  lanes : frameWord m' 2000 = a.layout.shape.nLanes
  sizes : ProveSizes a.mem.len.log2 a.layout.rows (reg m .r13).toNat m'
  owned : ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness m) ++ layoutBlocks a.layout m'.dmem (frameAt m' 1896) ++
    gPowBlocks m'.dmem, b ∈ σ'.live
  held : ∀ b ∈ hold, b ∈ σ.live ∧ b ∉ bs ∧ b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q
  seedSlot : frameWord m' 472 = p.toNat
  seedIv : BytesAt m'.dmem (reg m .r12 + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes iv)
  seedPi : BytesAt m'.dmem p (piBytes pi)
  lateIn : LateIn S σ' bs iv pi (vecBlock m'.dmem (frameAt m' 1968) 24).1 a.layout.placements.length p m'

/-- **The trace at 2656**, at `536(%rsp)`: the run's, in the blocks `bs` that it had at 118, live and off all that the
drop uses. -/
structure TraceEnd [Kraken.Labels] (S : Nat) (σ' : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (msg : List LeanVM.Parameters.K) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop where
  at_ : TraceAt m'.dmem (frameAt m' 536) a.trace a.bytecodeCount a.counts
  now : traceBlocks m'.dmem (frameAt m' 536) = bs
  same : traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) = bs
  lend : LendOff σ' S T pool wp cell sc msg bs m'
  regions : Regions σ' m' S ((frameAt m' 536, 224) :: bs)

/-- **The caller keeps the blocks `hold`** at 118: they are live, none is one that the code frees, and none of their
bytes is the pool's or a scratch's. -/
structure Keeps [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (hold : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  live : ∀ b ∈ hold, b ∈ σ.live
  freed : RegionsApart hold (a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
  scratch : ScratchPre T sc hold
  offPool : BlocksOffPool σ pool wp T sc.tbs m.dmem hold

end

public section

/-- What the pool or a thread that starts late uses, a dispatch shares. -/
theorem late_shared [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}
    {q : BitVec 64}
    (h : PoolLate σ pool wp T sc.tbs d q) : Shared σ T pool wp cell sc d q := by
  rcases h with h | ⟨hT, h | ⟨i, -, hi, h⟩⟩
  · exact .inl (.inl h)
  · exact .inr (.inr ⟨hT, h⟩)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)

/-- The layout in the `Witness` at `1824(%rsp)` is at `1896(%rsp)`. -/
theorem witness_layout {m m' : MachineData} (hr : rspOf m' = rspOf m) (i : Nat) :
    off (proveBuildLoc.witness m) (72 + i) = frameAt m' 1896 + BitVec.ofNat 64 i := by
  have h1 := frameAt_add m' 1824 (72 + i)
  have h2 := frameAt_add m' 1896 i
  rw [show 1824 + (72 + i) = 1896 + i by omega, ← h2] at h1
  rw [← h1]
  unfold off frameAt
  rw [hr]
  rfl

/-- A seed's byte is data memory. -/
theorem SeedIn.isSome [Kraken.Labels] {S T : Nat} {σ : RtState} {pool wp : BitVec 64} {sc : Scratches}
    {m : MachineData} {q : BitVec 64} {iv pi : LeanVM.Protocol.Digest256}
    {p cl : BitVec 64} (hs : SeedIn S σ T pool wp cl sc iv pi p m) (hq : InRegions (seedRegions p m) q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨i, hi, rfl⟩ := range_offset hx
  unfold seedRegions at hr
  rcases List.mem_cons.mp hr with h | h
  · subst h
    exact Option.isSome_iff_exists.mpr ⟨_, hs.iv i ((ProverAsm.Commit.X64.Finish.length_digestBytes iv).symm ▸ hi)⟩
  · obtain rfl := List.mem_singleton.mp h
    exact Option.isSome_iff_exists.mpr ⟨_, hs.pi i ((piBytes_len pi).symm ▸ hi)⟩

namespace WarmStart
variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m m' : MachineData} {q : BitVec 64} {lines : Nat → BitVec 64 × Nat}
variable (F : WarmStart rt₀ S σ tb tlsOff prog img steps a T pool wp sc m)
include F

local notation "cell" => tb + addrOf workerIdDtpoffLabel

/-! ## What the build leaves alone -/

/-- What the build frees is live at its start. -/
theorem taken_live {b : BitVec 64 × Nat} (hb : b ∈ (onFoot a m).taken) : b ∈ σ.live :=
  F.arg_live (List.mem_append_left _ hb)

omit F in
/-- **A byte that the build does not write** is as it was: none of the runtime's, the pool's or a scratch's, off the
stack, the frame's regions that the build uses and what it frees. -/
theorem same_of (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hf : ¬ scratch m S q) (hl : ¬ InRegions (proveBuildLoc.frame m) q)
    (hi : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (ht : ¬ InRegions a.taken q)
    (hp : ¬ PoolLate σ pool wp T sc.tbs m.dmem q) (hs : ¬ InRegions (sc.regions T) q) :
    m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, hsame, -⟩ := hE
  have hn : ¬ (m.dmem.get? q).isNone := ProverAsm.Runtime.not_none_of_some hm
  refine hsame q ?_
  rintro ((hx | hx | hx | hx | (⟨i, hi', hx⟩ | hx | hx)) | hx | hx | hx)
  · exact hf hx
  · exact ho hx
  · exact hn hx
  · exact hp hx
  · refine hs ?_
    rcases hx with hx | hx
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', List.mem_cons_self⟩, hx⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi', List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
        hx⟩
  · exact ho hx
  · exact hn hx
  · exact hi hx
  · exact hl hx
  · exact ht hx

/-- **A byte off the stack and the frame that no one owns or writes** is as it was over the build. -/
theorem byte_same (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hf : ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q)
    (hi : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (ht : ¬ InRegions a.taken q)
    (hp : ¬ PoolLate σ pool wp T sc.tbs m.dmem q) (hs : ¬ InRegions (sc.regions T) q) :
    m'.dmem.get? q = m.dmem.get? q := by
  refine same_of hE hm ho (fun hx ↦ hf (F.frame_of (.inl hx))) (fun ⟨r, hr, hx⟩ ↦ hf (F.frame_of (.inr ?_))) hi ht hp
      hs
  obtain ⟨i, hi', rfl⟩ := range_offset hx
  simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact inFrag_slot (o := 0) (n := 472) (by decide) hi'
  · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi'

/-- **The word at `472(%rsp)`**, which the build does not use, is as it was. -/
theorem slot472 (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') :
    ProverAsm.Runtime.WordAt m'.dmem (frameAt m 472) 8 (frameWord m 472) := by
  have h2 := F.frame.top
  unfold NoWrap at h2
  have hin : ∀ i < 8, InRange (rspOf m) 2888 (frameAt m 472 + BitVec.ofNat 64 i) := fun i hi ↦ by
    show InRange _ _ (rspOf m + BitVec.ofNat 64 472 + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have hw : ProverAsm.Runtime.WordAt m.dmem (frameAt m 472) 8 (frameWord m 472) :=
    ⟨fun i hi ↦ BarFix.mapped F.frame.map (hin i hi), rfl⟩
  refine hw.of_agree fun i hi ↦ ?_
  have hF := F.frame_of_rsp (hin i hi)
  have hnum : (frameAt m 472 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 472 + i := by
    show (rspOf m + BitVec.ofNat 64 472 + BitVec.ofNat 64 i).toNat = _
    rw [ProverAsm.Runtime.add_ofNat_add, num_add (by omega)]
    omega
  have hcell : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageList tb :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩)
  refine same_of hE (F.frame_isSome hF) (F.frame.byte (rsp_frag (hin i hi))) (fun hx ↦ ?_) (fun ⟨r, hr, hx⟩ ↦ ?_)
    (fun hx ↦ F.imageOffFrame _ ⟨_, hcell, hx⟩ ⟨_, List.mem_singleton_self _, hF⟩)
    (fun ⟨b, hb, hx⟩ ↦ F.frame_off_live (F.taken_live hb) hx hF) (F.offPool _ List.mem_cons_self _ hF)
    fun hx ↦ F.scratchOff _ hx ⟨_, List.mem_cons_self, hF⟩
  · have h0 := F.runtime.1.1
    have h01 := Fragment.sub_toNat (x := rspOf m) (n := S) h0
    unfold scratch at hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega), hnum] at hx
    omega
  · have hk : ∀ k < 2888, (frameAt m k).toNat = (rspOf m).toNat + k := fun k hk ↦ num_add (by omega)
    simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only at hx
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hk 0 (by omega)]; omega), hk 0 (by omega), hnum] at hx
      omega
    · dsimp only at hx
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hk 480 (by omega)]; omega), hk 480 (by omega), hnum] at hx
      omega

/-- **A mapped byte off the heap** is one after the build. -/
theorem heap_after (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m')
    (hm : (m.dmem.get? q).isSome) (ho : OffHeap σ q) : (m'.dmem.get? q).isSome ∧ OffHeap σ' q := by
  obtain ⟨_, -, -, -, -, -, hD, hk, -⟩ := hE
  have hn : ¬ (m.dmem.get? q).isNone := ProverAsm.Runtime.not_none_of_some hm
  have hl : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun i hi ↦
    lines_off F.ready ho.2 hi
  have ht : ¬ InRegions a.taken q := fun ⟨b, hb, hx⟩ ↦ ho.2 b (F.taken_live hb) hx
  have hR : ¬ (RtMem σ T sc.lines m.dmem q ∨ InRegions a.taken q) := by
    rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
    · exact ho.1 hx
    · exact hn hx
    · exact hl i hi hx
    · exact ht hx
  refine ⟨hk q hR hm, fun hx ↦ ?_, fun b hb hx ↦ ?_⟩
  · rcases hD.2.2.2.2.2.2.1 q hx with hx | hx | ⟨b, hb, hx⟩
    · exact ho.1 hx
    · exact hn hx
    · rcases List.mem_append.mp hb with hb | hb
      · exact ht ⟨b, hb, hx⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact hl i (List.mem_range.mp hi) hx
  · by_cases h0 : b ∈ σ.live
    · exact ho.2 b h0 hx
    · exact hR (hD.2.2.2.2.2.1 b hb h0 q hx)

/-- **A live block that the build does not free**, off the pool and the scratches, stays live, with its bytes. -/
theorem kept (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (ht : ∀ q, InRange b.1 b.2 q → ¬ InRegions a.taken q)
    (hs : ∀ q, InRange b.1 b.2 q → ¬ InRegions (sc.regions T) q)
    (hp : ∀ q, InRange b.1 b.2 q → ¬ PoolLate σ pool wp T sc.tbs m.dmem q) :
    b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q := by
  have hla := F.runtime.2.2.1
  have h0 := inRange_self (a := b.1) (hla.2.2 b hb).2.2.2.2.1
  have hcell : (tb + addrOf inTaskDtpoffLabel, 1) ∈ imageList tb :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩)
  refine ⟨?_, fun q hq ↦ F.byte_same hE (live_isSome hla hb hq) ?_ (F.frame_off_live hb hq)
    (fun hx ↦ ((F.image _ hcell).2 q hx).2 b hb hq) (ht q hq) (hp q hq) (hs q hq)⟩
  · obtain ⟨_, -, -, -, -, -, hD, -⟩ := hE
    refine hD.2.1 b hb (fun hx ↦ ?_) fun hx ↦ ht _ h0 ⟨b, hx, h0⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hs _ h0 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, h0⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hla.1 b hb i hi

/-! ## The end -/

/-- **The seed's bytes** are as they were, and still in no block. -/
theorem seed_same (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m')
    {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64} (hs : SeedIn S σ T pool wp tb sc iv pi p m)
    (hq : InRegions (seedRegions p m) q) : m'.dmem.get? q = m.dmem.get? q ∧ OffHeap σ' q := by
  obtain ⟨s1, s2, s3⟩ := hs.off q hq
  have hm := hs.isSome hq
  refine ⟨F.byte_same hE hm s1.1 s2 s3 (fun ⟨b, hb, hx⟩ ↦ s1.2 b (F.taken_live hb) hx) ?_ fun hx ↦ hs.scratch q hx hq,
    (F.heap_after hE hm s1).2⟩
  obtain ⟨r, hr, hx⟩ := id hq
  exact hs.offPool r hr q hx

theorem seed_bytes (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m')
    {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64} (hs : SeedIn S σ T pool wp tb sc iv pi p m) :
    BytesAt m'.dmem (reg m .r12 + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes iv) ∧
      BytesAt m'.dmem p (piBytes pi) := by
  refine ⟨fun i hi ↦ (F.seed_same hE hs ⟨(reg m .r12 + 184#64, 32), List.mem_cons_self, inRange_offset ?_⟩).1.trans
    (hs.iv i hi), fun i hi ↦ (F.seed_same hE hs ⟨(p, 48), List.mem_cons_of_mem _ (List.mem_singleton_self _),
      inRange_offset ?_⟩).1.trans (hs.pi i hi)⟩
  · exact ProverAsm.Commit.X64.Finish.length_digestBytes iv ▸ hi
  · exact piBytes_len pi ▸ hi

/-- **The state at 2656.** `hlt`: no block of the layout is one of the trace's (`At118At.layout_old`). -/
theorem endAt (hE : BuildEndAt rt S σ σ' T pool wp cell tb sc lines (onFoot a m) m m') (hhole : HoleKept m m')
    {Q : BitVec 64 × BitVec 64} (hQ : StackAt Q m') {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64}
    (hs : SeedIn S σ T pool wp tb sc iv pi p m) (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4)
    {hold : List (BitVec 64 × Nat)} (hh : Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) :
    ∃ w, EndAt rt S σ σ' T pool wp tb tlsOff { sc with lines := lines } a w Q iv pi p hold
        (traceBlocks m'.dmem (frameAt m' 536)) m m' ∧
      TraceEnd S σ' T pool wp cell { sc with lines := lines } a w.q.toList (traceBlocks m'.dmem (frameAt m' 536)) m
          m' := by
  have hB := F.buildPre
  have hC := F.callImage
  have hR := F.startFacts.start.image.buildEnd hC F.ready (fun _ ↦ F.taken_live) hE
  have hH : HoleUnmapped m'.dmem := fun q hq ↦ hhole q hq (F.hole q hq)
  obtain ⟨chunk, w, h0, hw, hW, hsz⟩ := witness_of_build (a := a) hE.post F.rows F.layout F.admitted
  obtain ⟨hL, hne⟩ := lateState_of_witness F.eight hC F.tbs F.startFacts.start hB hE hR hH hW hsz hrate
  have hla' := hL.rt.2.2.1
  obtain ⟨_, -, hr', -, hregs, hslots, hD, -, -, hgt, hsame, hfresh, htr, hlive, hreg, -, -, htsame, hmv, htab⟩ := id hE
  have hfr : ∀ k, frameAt m k = frameAt m' k := fun k ↦ by
    unfold frameAt
    rw [hr']
  have e536 : proveBuildLoc.trace m = frameAt m' 536 := hfr 536
  have e1824 : proveBuildLoc.witness m = frameAt m' 1824 := hfr 1824
  rw [e536] at htr hlive hreg htsame htab
  obtain ⟨⟨q1, q2, q3, q4, q5⟩, q6⟩ := hQ
  have hmsg : proveCommitLoc.msg m' = Q.2 := by
    show BitVec.ofNat 64 (frameWord m' 1832) = _
    rw [q2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : w.q.toList.length = Q.1.toNat := hsz.len.symm.trans q3
  rw [q1] at hL
  have hblk := hL.block
  have hoff := hL.off
  rw [hmsg] at hblk hoff hne
  -- the `Vec`'s block is new
  have hnew : (Q.2, 8 * Q.1.toNat) ∉ σ.live := by
    have h := (hfresh _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))).2.2
    have e : vecBlock m'.dmem (proveBuildLoc.witness m) 8 = (Q.2, 8 * Q.1.toNat) := by
      rw [e1824]
      unfold vecBlock
      rw [show off (frameAt m' 1824) 8 = frameAt m' 1832 from frameAt_add m' 1824 8, ← q1, ← hmsg]
      rfl
    rwa [← e]
  have hnw := (hla'.2.2 _ hblk).2.1
  have hpos := (hla'.2.2 _ hblk).2.2.2.2.1
  -- the layout's blocks
  have hkeep : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∈ σ'.live ∧
      ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q := fun b hb ↦ by
    obtain ⟨hc, hl⟩ := F.layout_live hb
    exact F.kept hE hl (fun q hq ↦ F.layoutOffTaken q ⟨b, hb, hq⟩)
      (fun q hq hx ↦ F.scratchOff q hx ⟨b, List.mem_cons_of_mem _ hc, hq⟩)
      fun q hq ↦ F.offPool b (List.mem_cons_of_mem _ hc) q hq
  have hmoved : ProverAsm.Contract.Prove.Moved m.dmem m'.dmem (proveBuildLoc.layout m) (frameAt m' 1896) 208 :=
    fun i hi ↦ (congrArg m'.dmem.get? (witness_layout hr' i).symm).trans (hmv i hi)
  have hbytes : ∀ q, InRegions (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) q →
      m'.dmem.get? q = m.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦ (hkeep b hb).2 q hq
  have hlay := layoutAt_move F.args.2.2.2.2 hmoved hbytes
  have hlsame := layoutBlocks_move F.args.2.2.2.2 hmoved hbytes
  -- the tables of powers
  have hgs := gPowBlocks_kept hB hsame
  -- the seed
  have hseed := fun q ↦ F.seed_same (q := q) hE hs
  obtain ⟨hiv, hpi⟩ := F.seed_bytes hE hs
  have eiv : ivAddr m' = reg m .r12 + 184#64 := by
    show reg m' .rbp + 184#64 = _
    rw [show reg m' .rbp = reg m .r12 from hregs (.rbp, fun m ↦ reg m .r12) (by simp [proveBuildLoc])]
  have h472 : ProverAsm.Runtime.WordAt m'.dmem (frameAt m' 472) 8 p.toNat := by
    have := F.slot472 hE
    rwa [hs.slot, hfr] at this
  -- the layout's placements
  obtain ⟨p0, len, hpl⟩ := placements_of_build hB hE (F.layout_live F.place_mem).2 fun hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · have h0 := inRange_self (a := (layoutVec m).1) (F.runtime.2.2.1.2.2 _ (F.layout_live F.place_mem).2).2.2.2.2.1
      exact F.layoutOffTaken _ ⟨_, F.place_mem, h0⟩ ⟨_, hx, h0⟩
    · exact hlt _ F.place_mem hx
  rw [← e536] at hpl
  have ep : p0 = (vecBlock m'.dmem (frameAt m' 1968) 24).1 := by
    unfold vecBlock
    rw [show off (frameAt m' 1968) 8 = frameAt m' 1976 from frameAt_add m' 1968 8, hpl.ptrW.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have en : len = a.layout.placements.length := by
    obtain ⟨-, -, -, ⟨_, ⟨_, -, -, hv, -⟩, -⟩, -⟩ := hlay
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv).2
    rw [show off (off (frameAt m' 1896) 72) 16 = frameAt m' 1984 by
      unfold off
      rw [frameAt_add, frameAt_add]] at this
    exact hpl.lenW.2.symm.trans this
  rw [ep, en, e536] at hpl
  -- the trace's blocks
  have htc : ∀ b ∈ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56), b ∈ callerRegions a m ∧ b ∈ σ.live := fun b hb ↦
    ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)),
      F.arg_live (List.mem_append_right _ hb)⟩
  exact ⟨w, {
    build := ⟨chunk, h0, hw⟩
    rsp := hr'
    regs := hregs
    slots := hslots
    state := hL
    main := congrFun hD.2.2.2.2.2.2.2.1 0
    places := fun hT ↦ (F.places hT).of_dispatchRt hT F.runtime.2.2.1 F.ready hD fun q ⟨b, hb, hx⟩ ↦
      have h := F.offPool b (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ hb)))) q hx
      ⟨fun hx ↦ h (.inl hx), fun j h0 hj hx ↦ h (.inr ⟨hT, .inl (.inl ⟨j, h0, hj, .inl hx⟩)⟩)⟩
    placed := placed_of_build hB F.placed hD hsame
    file := F.file.of_same fun r hr q hq ↦ hR.same q ⟨r, hr, hq⟩
    loader := F.loader.of_same fun r hr q hq ↦ hR.same q ⟨r, hr, hq⟩
    image := fun r hr ↦ by
      obtain ⟨h1, h2⟩ := F.image r hr
      exact ⟨fun i hi ↦ (F.heap_after hE (h1 i hi) (h2 _ (inRange_offset hi))).1,
        fun q hq ↦ (F.heap_after hE (BarFix.mapped h1 hq) (h2 q hq)).2⟩
    tables := hgt
    built := tablesBuilt_kept hB hsame
    tablesSame := hgs
    tablesBytes := fun q hq ↦ tables_kept hB hsame hq
    tablesApart := htab
    msg := hmsg
    msgNe := hne
    msgCap := q1
    msgLen := hlen
    msgStack := ⟨hnw, Fragment.apart_of_disjoint hpos (Nat.succ_pos _) hnw (by
      have h1 := hL.rt.1.1
      have h2 := hL.rt.1.2.1
      unfold NoWrap
      rw [Fragment.sub_toNat h1]
      omega) fun q hq hx ↦ (hoff q hq).1 hx⟩
    msgFrame := Fragment.apart_of_disjoint hpos (by decide) hnw hL.frame.2.1 fun q hq hx ↦
      not_both_of_apart (hL.frame.stackOffLive _ hblk) hnw hL.frame.noWrap hq (rsp_frag hx)
    msgOff := fun q hq ↦ ⟨fun hx ↦ (hoff q hq).2.1 (late_shared hx), fun ⟨r, hr, hx⟩ ↦ by
      rcases List.mem_append.mp hr with hr | hr
      · exact (hoff q hq).2.2 ⟨r, hr, hx⟩
      · have h1 : r ∈ σ.live := by
          rw [hgs] at hr
          exact gPow_live F.tables hr
        exact hnew (live_eq hla' hblk (gPow_live hgt hr) hq hx ▸ h1)⟩
    caps := ⟨q4, q5⟩
    witness := ⟨hW, q6⟩
    witnessOff := fun b hb ↦ by
      obtain ⟨h1, -, h3⟩ := hfresh b hb
      refine ⟨fun hx ↦ h3 (htc b (htsame ▸ hx)).2, fun q hq hx ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      refine (h1.2.2 i hi).2.2 ?_
      unfold scratchRet at hx ⊢
      rwa [hr'] at hx
    witnessPool := fun b hb q hq ↦ (witness_off hB hE hb q hq).2.imp (fun h hx ↦ h (late_shared hx)) id
    layoutFree := fun b hb hx ↦ hlt b hb (htsame ▸ hx)
    layoutPool := fun b hb q hq ↦ by
      obtain ⟨hc, hl⟩ := F.layout_live hb
      have hla := F.runtime.2.2.1
      refine ⟨fun hx ↦ F.frame_off_live hl hq (inRange_le (show scratchRet m S q by unfold scratchRet at hx ⊢; rwa [hr'] at hx) (show S + 8 ≤ S + 2888 by omega)), fun hx ↦ F.offPool b (List.mem_cons_of_mem _ hc) q hq (ProverAsm.Commit.X64.Ood.pool_back hD hx), fun ⟨r, hr, hx⟩ ↦ ?_⟩
      obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
      have hj := List.mem_range.mp hj
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hD.2.2.1.1.2.2.2.1 j hj).2.2.2.2.2.2 _ (.inl hx) _ (hkeep b hb).1 hq
      · obtain rfl := List.mem_singleton.mp hr
        rcases hD.2.2.2.2.1 j hj q hx with (h | h | ⟨i, hi, h⟩) | h
        · exact ProverAsm.Commit.X64.Keep.live_not_own hla hl hq h
        · exact ProverAsm.Runtime.not_none_of_some (ProverAsm.Commit.X64.Keep.live_mapped hla hl hq) h
        · exact F.scratchOff q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, h⟩ ⟨b, List.mem_cons_of_mem _ hc, hq⟩
        · exact F.layoutOffTaken q ⟨b, hb, hq⟩ h
    layoutAt := hlay
    layoutSame := hlsame
    mu := by
      have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hlay.2.2.2.2.1).2
      rwa [show off (frameAt m' 1896) 96 = frameAt m' 1992 from frameAt_add m' 1896 96] at this
    lanes := by
      have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hlay.2.2.2.2.2.1).2
      rwa [show off (frameAt m' 1896) 104 = frameAt m' 2000 from frameAt_add m' 1896 104] at this
    sizes := proveSizes_of_witness hW (hE.slot (k := 136) (by simp [proveBuildLoc]))
    owned := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact (hfresh b hb).2.1
        · rw [hlsame] at hb
          exact (hkeep b hb).1
      · exact gPow_live hgt hb
    held := fun b hb ↦ by
      have hl := hh.live b hb
      have h0 := inRange_self (a := b.1) (F.runtime.2.2.1.2.2 b hl).2.2.2.2.1
      have h1 := F.kept hE hl (fun q hq ⟨c, hc, hx⟩ ↦ hh.freed q ⟨b, hb, hq⟩ ⟨c, List.mem_append_left _ hc, hx⟩)
        (fun q hq hx ↦ hh.scratch q hx ⟨b, hb, hq⟩) fun q hq ↦ hh.offPool b hb q hq
      exact ⟨hl, fun hx ↦ hh.freed _ ⟨b, hb, h0⟩ ⟨b, List.mem_append_right _ (htsame ▸ hx), h0⟩, h1⟩
    seedSlot := h472.2
    seedIv := hiv
    seedPi := hpi
    lateIn := lateIn_of_bytes hC hR (by rw [eiv]; exact hiv) hpi (fun r hr ↦ by
      rw [eiv] at hr
      refine ⟨hs.noWrap r hr, fun q hq ↦ ?_⟩
      have h1 := (hseed q ⟨r, hr, hq⟩).2
      refine ⟨h1.1, h1.2, ?_⟩
      rw [hr']
      exact (hs.off q ⟨r, hr, hq⟩).2.1) hL.rt hL.frame F.eight h472 hlive hpl }, {
    at_ := htr
    now := rfl
    same := htsame.symm
    lend := lendOff_build hB hr' hD hlive (fun b hb ↦ by
        obtain ⟨⟨f1, f2, f3⟩, f4, -⟩ := hfresh b (by rw [e1824, ← hfr]; exact hb)
        exact ⟨⟨f1, f2, fun i hi ↦ ⟨(f3 i hi).1.imp_right fun hx ↦ hx.imp_right False.elim, (f3 i hi).2⟩⟩, f4⟩)
      (by rw [hlen, q1]) htsame
      (fun q ⟨b, hb, hx⟩ ↦
        have h := F.offPool b (List.mem_cons_of_mem _ (htc b hb).1) q hx
        ⟨fun hx ↦ h (.inl hx), fun j h0 hj hx ↦ h (.inr ⟨by omega, .inl (.inl ⟨j, h0, hj, .inl hx⟩)⟩)⟩)
      fun q ⟨b, hb, hx⟩ ↦
        have h := F.live_not_held (htc b hb).1 (htc b hb).2 hx
        ⟨fun hx ↦ h (.inr (.inl (lateStat_flat F.tbs (.inl hx)))),
          fun hx ↦ h (.inr (.inl (lateStat_flat F.tbs (.inr hx))))⟩
    regions := hreg }⟩

/-- **`endAt` from `BuildPostTabs`**, with the runtime's state and the scratches' lines that it leaves. -/
theorem endAt_of_post (hE : BuildPostTabs rt S σ T pool wp cell tb sc proveBuildLoc (onFoot a m) m m')
    {Q : BitVec 64 × BitVec 64} (hQ : StackAt Q m') {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64}
    (hs : SeedIn S σ T pool wp tb sc iv pi p m) (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4)
    {hold : List (BitVec 64 × Nat)} (hh : Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)) :
    ∃ σ' lines w, EndAt rt S σ σ' T pool wp tb tlsOff { sc with lines := lines } a w Q iv pi p hold
        (traceBlocks m'.dmem (frameAt m' 536)) m m' ∧
      TraceEnd S σ' T pool wp cell { sc with lines := lines } a w.q.toList (traceBlocks m'.dmem (frameAt m' 536)) m
          m' :=
  let ⟨σ', lines, h⟩ := BuildPostRtTabs.toEnd hE.1
  ⟨σ', lines, F.endAt h hE.2 hQ hs hrate hh hlt⟩

end WarmStart

end

#guard_axioms WarmStart.byte_same
#guard_axioms WarmStart.heap_after
#guard_axioms WarmStart.kept
#guard_axioms WarmStart.endAt
#guard_axioms WarmStart.endAt_of_post

end ProverAsm.Contract.Prove.EntryImage
