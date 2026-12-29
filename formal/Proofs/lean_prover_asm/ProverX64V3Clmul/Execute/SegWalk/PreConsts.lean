module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.Word
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegRun.Frame

/-!
# `walk::<Segment>`'s entry: `SegOn`'s constant part from `SegWalkPre`

`segOn_of_segWalkPre`: at `walk::<Segment>`'s entry, the read-only data and `TABLE` facts of
`SegOn` and `SegHeld` (`SegOnConsts`), from the walk's precondition (`SegWalkPre`'s `table`,
`hints`, `pools`, `roApart`, `roOff`, `segConsts`). The machine's regions (`segRegions`) are what
the walk writes, the page pointers and the pages (`WalkT`), or the g-power table and its blocks,
which the shared reads hold and which lie off `TABLE`: the walk's proof gives these from its
representation (`WalkKit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverAsm.Model.Segments (Segment SegMem SegOut)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels]

/-- **`SegOn`'s and `SegHeld`'s constant part** at `m`, `TABLE` in the state `tb`: `TABLE` and its
blocks off the machine's regions, the static empty group's facts, the module's constants, the
vtable, the pools (as `SegOn` and `SegHeld` state them). -/
structure SegOnConsts (S : Nat) (σ : RtState) (sa : BitVec 64) (h : SegHdrs) (s : SegMem GPow)
    (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr) (tb : Option GPowHdr)
    (m : MachineData) : Prop where
  table : DlogTableAt σ m.dmem tb
  offTable : OffTable tb (segRegions sa ga pgt n pg h gh s.mem.g)
  empty : ∀ c ∈ emptyCtrls h, NoWrap c 16 ∧ Mapped m.dmem c 16 ∧ NotOwned σ [(c, 16)] ∧
    GotApart c 16 ∧ (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart c 16 r.1 r.2) ∧
    OffTable tb [(c, 16)] ∧ BytesAt m.dmem c (List.replicate 16 0xFF)
  consts : ConstsOff (segRegions sa ga pgt n pg h gh s.mem.g)
  vtable : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g,
    Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  vtableOff : OffTable tb [(addrOf vtableLabel + 32#64, 8)]
  hints : HintsConsts σ m S
  vtableAt : VtableAt m.dmem ∧ VtableOffStack σ m S
  constsOff : ConstsOffTable
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  pools : SegPools σ m S (segRegions sa ga pgt n pg h gh s.mem.g)
  cachePools : HashTable.PoolsAt m.dmem cachePools ∧ Disjoint (HashTable.poolRegions cachePools) ∧
    ∀ r ∈ HashTable.poolRegions cachePools, ConstArea σ m S r.1 r.2 ∧
      ∀ r' ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 r'.1 r'.2
  segConsts : HashTable.PoolsAt m.dmem SegWalk.segConsts ∧
    ∀ r ∈ HashTable.poolRegions SegWalk.segConsts, ConstArea σ m S r.1 r.2 ∧
      ∀ r' ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 r'.1 r'.2
  poolsOff : OffTable tb segPoolRegions

omit [Kraken.Labels] in
/-- Two ranges with no common byte, neither empty, are apart. -/
theorem apart_of_none {a b : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ p, InRange a n p → InRange b n2 p → False) : Apart a n b n2 :=
  apart_of_bytes hn hn2 fun _ hi hin ↦ h _ hin (inRange_of_lt b hi)

section
variable {T : Type} {K : WalkKit T} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan}
  {x : WalkState T × SegOut} {stop : ProverAsm.Model.Segments.Stop} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}

/-- A region of the read-only data the walk's callees read (`walkConsts`). -/
theorem mem_walkConsts_pools {r : Region} (hr : r ∈ segPoolRegions) : r ∈ walkConsts := by
  simp only [walkConsts, List.mem_append]; exact .inl (.inl (.inr hr))

omit [Kraken.Labels] in
/-- **The machine's regions, by kind**: each byte what the walk writes, the page pointers or the
pages (`WalkT`), or a region of the g-power table. -/
theorem segRegions_cases {sa : BitVec 64} {h : SegHdrs} {gh : GPowHdr} {t : GPow}
    (hsa : sa = reg m .rdx) (hbl : ∀ b ∈ h.blocks, b ∈ bl) {r : Region}
    (hr : r ∈ segRegions sa ga pgt n pg h gh t) :
    (∀ p, InRange r.1 r.2 p → WalkT m bl x.2.2.1 pg pgt n p) ∨
      r ∈ (ga, gpowBytes) :: gh.blocks t := by
  simp only [segRegions, List.mem_cons, List.mem_append] at hr
  rcases hr with ((rfl | rfl | rfl | hr) | hr) | hr
  · exact .inl fun p hp ↦ .inl (.inl ⟨(reg m .rdx, segBytes), by simp, by rw [← hsa]; exact hp⟩)
  · exact .inr (List.mem_cons_self ..)
  · exact .inl fun p hp ↦ .inr (.inl hp)
  · simp only [pageRegs, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    exact .inl fun p hp ↦ .inr (.inr ⟨i, hi, hp⟩)
  · exact .inl fun p hp ↦ .inl (.inl ⟨r, by simp [hbl r hr], hp⟩)
  · exact .inr (List.mem_cons_of_mem _ hr)

/-- **`SegOn`'s constant part at `walk::<Segment>`'s entry** (`SegOnConsts`), `TABLE` in some
state: from `SegWalkPre`, the segment at RDX, its blocks among the walk's, the machine's regions
not empty, the g-power table and its blocks among the shared reads and off `TABLE`, the tables of
one bucket at the static empty group. -/
theorem segOn_of_segWalkPre (H : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m)
    {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {gh : GPowHdr}
    (hsa : sa = reg m .rdx) (hbl : ∀ b ∈ h.blocks, b ∈ bl)
    (hpos : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, 0 < r.2)
    (hgr : ∀ r ∈ (ga, gpowBytes) :: gh.blocks s.mem.g, ∀ p, InRange r.1 r.2 p → K.reads p)
    (hgt : ∀ tb, DlogTableAt σ m.dmem tb → OffTable tb ((ga, gpowBytes) :: gh.blocks s.mem.g))
    (hempty : ∀ c ∈ emptyCtrls h, c = addrOf emptyGroupLabel) :
    ∃ tb, SegOnConsts S σ sa h s pg pgt ga n gh tb m := by
  obtain ⟨tb, ht, hts, htb, htpos, hte, htw⟩ := H.table
  obtain ⟨hpl, hun, hcp, hcd, hca, heb, hea, heg⟩ := H.pools
  have hoff := H.roOff.2 tb ht
  have hsz : ∀ z ∈ (walkConsts : List Region).map Prod.snd, 0 < z := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
    rw [walkConsts, List.mem_append] at hr
    rcases hr with hr | hr
    · have h0 : r.2 ∈ [16, 16, 16, 16, 16, 16, 16, 6144, 8, 8, 16, 16, 32, 16, 16, 16, 16, 16, 16, 272, 192, 24,
          32, 8, 8, 8, 8, 8] := List.mem_map_of_mem (f := Prod.snd) hr
      exact (by decide : ∀ z ∈ [16, 16, 16, 16, 16, 16, 16, 6144, 8, 8, 16, 16, 32, 16, 16, 16, 16, 16, 16, 272,
        192, 24, 32, 8, 8, 8, 8, 8], 0 < z) _ h0
    · exact errConstRegion_pos r hr
  -- a region of the read-only data the walk's callees read is apart from the machine's regions
  have ro : ∀ c ∈ walkConsts, ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart c.1 c.2 r.1 r.2 :=
    fun c hc r hr ↦ by
      have hc0 : 0 < c.2 := hsz _ (List.mem_map_of_mem hc)
      refine apart_of_none hc0 (hpos r hr) fun p h1 h2 ↦ ?_
      obtain ⟨hw, hk⟩ := H.roApart c hc p h1
      rcases segRegions_cases (x := x) hsa hbl hr with hr' | hr'
      · exact hw (hr' p h2)
      · exact hk (hgr r hr' p h2)
  -- `TABLE` and its blocks are apart from the machine's regions
  have tab : OffTable tb (segRegions sa ga pgt n pg h gh s.mem.g) := fun r hr ↦ by
    rcases segRegions_cases (x := x) hsa hbl hr with hr' | hr'
    · refine ⟨apart_of_none (hpos r hr) (by decide) fun p h1 h2 ↦ htw p (.inl h2) (hr' p h1),
        fun hb hb' b hbb ↦ apart_of_none (hpos r hr) (htpos hb hb' b hbb) fun p h1 h2 ↦
          htw p (.inr ⟨hb, hb', b, hbb, h2⟩) (hr' p h1)⟩
    · exact hgt tb ht r hr'
  have hpl16 : ∀ l ∈ [overPoolLabel, linkPoolLabel], ((addrOf l, 16) : Region) ∈ poolRegions := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [poolRegions]
  have hun32 : ((addrOf unwrittenLabel, 32) : Region) ∈ poolRegions := by simp [poolRegions]
  have hlk : ∀ l ∈ lookupLabels, ((addrOf l, 16) : Region) ∈ walkConsts := fun l hl ↦ by
    simp only [walkConsts, List.mem_append, List.mem_map]; exact .inl (.inl (.inl (.inl ⟨l, hl, rfl⟩)))
  have hfr : ((addrOf Field.Inv.frobLabel, 6144) : Region) ∈ walkConsts := by
    simp [walkConsts]
  have hEr : ((errnoSlot, 8) : Region) ∈ walkConsts := by simp [walkConsts]
  have hvt : ((addrOf vtableLabel + 32#64, 8) : Region) ∈ walkConsts := by simp [walkConsts]
  have heg' : ((addrOf emptyGroupLabel, 16) : Region) ∈ walkConsts := by simp [walkConsts]
  have hpool : ∀ r ∈ poolRegions, r ∈ walkConsts := fun r hr ↦
    mem_walkConsts_pools (by simp only [segPoolRegions, List.mem_append]; exact .inl (.inl hr))
  refine ⟨tb, ⟨ht, tab, fun c hc ↦ ?_, fun r hr ↦ ⟨fun l hl ↦ ro _ (hlk l hl) r hr,
      ro _ hfr r hr, ro _ hEr r hr⟩, fun r hr ↦ ro _ hvt r hr,
    fun r hr ↦ hoff r (by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
    H.hints.1, H.hints.2, H.roOff.1, ⟨hts, htb⟩,
    ⟨fun l hl ↦ ⟨(hpl l hl).1, (hpl l hl).2, hca _ (List.mem_append_left _ (hpl16 l hl)),
      fun r hr ↦ ro _ (hpool _ (hpl16 l hl)) r hr⟩,
      hun, hca _ (List.mem_append_left _ hun32), fun r hr ↦ ro _ (hpool _ hun32) r hr⟩,
    ⟨hcp, hcd, fun r hr ↦ ⟨hca r (List.mem_append_right _ hr), fun r' hr' ↦ ro r
      (mem_walkConsts_pools (by simp only [segPoolRegions, List.mem_append]; exact .inl (.inr hr)))
      r' hr'⟩⟩,
    ⟨H.segConsts.1, fun r hr ↦ ⟨(H.segConsts.2 r hr).1, fun r' hr' ↦ ro r
      (mem_walkConsts_pools (by simp only [segPoolRegions, List.mem_append]; exact .inr hr))
      r' hr'⟩⟩,
    fun r hr ↦ hoff r (List.mem_cons_of_mem _ hr)⟩⟩
  -- the static empty group
  rw [hempty c hc]
  refine ⟨hea.1, by simpa using Word.mapped_of_bytesAt heb, fun p hp hown ↦ ?_, heg,
    fun r hr ↦ ro _ heg' r hr, hte, heb⟩
  obtain ⟨q, hq, hin⟩ := hp
  rw [List.mem_singleton.mp hq] at hin
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact hea.2.2 i hi hown

end

end

end ProverX64V3Clmul.Execute.SegWalk
