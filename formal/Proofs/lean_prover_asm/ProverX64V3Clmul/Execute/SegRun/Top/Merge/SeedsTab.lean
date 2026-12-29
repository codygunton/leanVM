module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.LinksDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TabBlk
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Stages

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the seeds' table and memory's cells

What the scan (`2462` to `2528`) reads, from `HeadB`:

- `TabF`: a table of a segment's output as the full-bucket iterator (`ExecOnce.MemDrop.It`) takes it
  (`tview`: its mask, items, control bytes, keys, and its values as cells): the header's words, the
  control bytes, the shape, the number of items; its block in the function's own (`tabBlk`), or, for a
  table of one bucket, its 16 control bytes among the kit's read-only data (hashbrown's static empty
  group). `tabF_of`: from the segment's heap's generic table (`GenTableAt`). For the seeds here
  (40-byte buckets) and the overlay after (48);
- `SeedF`: the seeds' table of output `j`, its full buckets' entries, and the `Mem`'s pages and
  `used`, with what comparing the buckets decides (`SeedsOk`);
- `HeadB.seedF`: `HeadB` gives them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut memCell)

open ProverAsm.Runtime.HashTable (RawTable)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes CellAt TableHdrAt PagesAt pageCells)

open ProverX64V3Clmul.Execute.SegWalk (GenTableAt)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs pageBytes)

@[expose] public section

/-- **A segment's table as the iterator's lemmas take it**, its values as the cells `f` gives. -/
def tview {W : Type} (f : W → Cell) (t : ProverAsm.Model.Segments.RawTable W) : RawTable Nat Cell :=
  ⟨t.mask, t.items, 0, t.ctrl, t.key, fun i ↦ f (t.val i)⟩

/-- **The table at `a`** (control bytes at `ctrl`, `size` bytes a bucket) as a scan of its full
buckets reads it: see the module's docstring. -/
structure TabF (ro : List Region) (own : List Region) (d : DataMem) (a ctrl : BitVec 64) (size : Nat)
    (t : RawTable Nat Cell) : Prop where
  ctrlW : WordAt d a 8 ctrl.toNat
  maskW : WordAt d (a + 8#64) 8 t.mask
  itemsW : WordAt d (a + 24#64) 8 t.fullList.length
  align : ctrl.toNat % 16 = 0
  bytes : ∀ i < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 i) = some (t.ctrl i)
  shape : t.Shape
  empty : t.mask = 0 → t.fullList = []
  blk : t.mask ≠ 0 → tabBlk size ctrl t.mask ∈ own
  ro : t.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions ro q

/-- **What the seeds' scan reads**, output `j` at `o`: the seeds' table `t` (`TabF`), each full
bucket's key and cell; the `Mem`'s pages' table, pages and `used`; every full bucket equal to
memory's cell gives `SeedsOk`, one that is not its negation. -/
structure SeedF [Host] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow)
    (bl own : List Region) (d : DataMem) (o ctrl : BitVec 64) (t : RawTable Nat Cell)
    (m : Mem GPow) (hm : MemHdrs) : Prop where
  tab : TabF c.KS.ro own d (o + 376#64) ctrl 40 t
  entry : ∀ i ≤ t.mask, t.Full i →
    WordAt d (ctrl - BitVec.ofNat 64 (40 * (i + 1))) 4 (t.key i) ∧
      CellAt d (ctrl - BitVec.ofNat 64 (40 * (i + 1)) + 8#64) (t.val i)
  pages : PagesAt d c.ma hm.pt hm.pg m.pages m.cells
  used : WordAt d (c.ma + 736#64) 8 m.used
  usedLe : m.used ≤ pageCells * m.pages
  ptIn : hm.pt.block 8 ⊆ bl
  pgIn : ∀ i < m.pages, (hm.pg i, pageBytes) ∈ bl
  good : (∀ i ≤ t.mask, t.Full i → memCell m (t.key i) = t.val i) → SeedsOk c p n j yp
  bad : ∀ i ≤ t.mask, t.Full i → memCell m (t.key i) ≠ t.val i → ¬ SeedsOk c p n j yp

end

public section

/-- **A table of a segment's output** from its header and the generic model (`GenTableAt`). -/
theorem tabF_of {K V W : Type} [DecidableEq K] {size : Nat} {enc : K → V → List UInt8}
    {hash : K → Nat} {key : K → Nat} {d : DataMem} {a ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable W} {val : V → W → Prop}
    (hG : GenTableAt size enc hash key d a ctrl t val) (hH : TableHdrAt d a ctrl t)
    {ro own : List Region} (f : W → Cell) (hblk : t.mask ≠ 0 → tabBlk size ctrl t.mask ∈ own)
    (hro : t.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions ro q) :
    TabF ro own d a ctrl size (tview f t) := by
  obtain ⟨g, hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := hG
  have hs : (tview f t).Shape :=
    ExecOnce.MemDrop.shape_of (t := g) hgm.symm (fun i ↦ (hgc i).symm) hrep.shape
  have hcnt : g.count none = (tview f t).fullList.length := by
    simp only [RawTable.count, RawTable.fullList, RawTable.Full, tview, hgm, hgc]
    congr 1
  refine ⟨hH.ptr, hH.mask, ?_, hRT.align, hH.ctrlBytes, hs, fun h0 ↦ ?_, hblk, hro⟩
  · have h := hH.items
    rw [← hgi, hrep.items, hcnt] at h
    exact h
  · refine List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ ?_
    obtain ⟨hle, hf⟩ := Worker.of_mem_fullList hi
    have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_trans hle (Nat.le_of_eq h0))
    have he := (hrep.empty (hgm.trans h0)).2.2 0 (by decide)
    rw [hgc] at he
    rw [hi0] at hf
    have hf' : (t.ctrl 0).toNat < 0x80 := hf
    rw [he] at hf'
    exact absurd hf' (by decide)

/-- A full control byte past a table's buckets is its bucket's (`Worker.full_and_mask`). -/
theorem gen_full {K V W : Type} [DecidableEq K] {size : Nat} {enc : K → V → List UInt8}
    {hash : K → Nat} {key : K → Nat} {d : DataMem} {a ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable W} {val : V → W → Prop}
    (hG : GenTableAt size enc hash key d a ctrl t val) :
    ∀ i < t.mask + 16, (t.ctrl i).toNat < 0x80 → (t.ctrl (i &&& t.mask)).toNat < 0x80 := by
  obtain ⟨g, -, hgm, -, hgc, -, -, mp, hrep, -⟩ := hG
  intro i hi hf
  have h := Worker.full_and_mask hrep (j := i) (by rw [hgm]; exact hi)
    (show (g.ctrl i).toNat < 0x80 by rw [hgc]; exact hf)
  have h' : (g.ctrl (i &&& g.mask)).toNat < 0x80 := h
  rwa [hgc, hgm] at h'

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem}

/-- **The seeds' scan's facts** from `HeadB`, output `j` at the frame's word `176`. -/
theorem HeadB.seedF [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o : BitVec 64}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) :
    ∃ (ctrl : BitVec 64) (T : RawTable Nat Cell) (m : Mem GPow) (hm : MemHdrs),
      SeedF c p n j yp bl own d o ctrl T m hm := by
  obtain ⟨s', gs, w, g, ob, obl, hrs, -, hgj, hmg, -, hobj, hoth, -, hobl, -, -, -, -, h176'⟩ :=
    hH.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have ho := hoth j g hgj
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨-, hHp, -⟩ := ho
  have hHp' : SegWalk.Kit.HeapAt SegRun.walkConsts d (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) g.1 g.2.1 g.2.2 (obl j) := hHp
  obtain ⟨_, _, _, _, x, h, _, _, -, hseg, hP, -, hE⟩ := hHp'
  obtain ⟨hm, _, _, _, _, _, _, hMH, -, -, -, -, -, -, hble, -⟩ := hobj
  have hmem := hMH.full.mem
  have ea : slot ob j + 288#64 + 88#64 = slot ob j + 376#64 := by
    rw [BitVec.add_assoc]
    rfl
  have hG := hP.seedsGen
  have hS := hseg.seeds
  rw [ea] at hG hS
  -- the table's block is output `j`'s, so the function's
  have hblk : x.seeds.mask ≠ 0 → tabBlk 40 x.seedCtrl x.seeds.mask ∈ own := fun h0 ↦
    hobl.sub j hj ((heap_tabBlk hHp).1 _ _ hS.hdr.ptr (by
      have h1 := hS.hdr.mask
      rw [BitVec.add_assoc] at h1
      exact h1) h0)
  -- a table of one bucket is hashbrown's static one
  have hro : x.seeds.mask = 0 → ∀ q, InRange x.seedCtrl 16 q → InRegions c.KS.ro q := fun h0 ↦ by
    have h1 : x.seedCtrl ∈ SegWalk.emptyCtrls h := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      rw [hP.hx, ite_eq_left h0]
      exact List.mem_singleton.mpr rfl
    exact hE _ h1
  have hT := tabF_of hG hS.hdr (fun v ↦ v) hblk hro
  have hbl8 : ∀ r ∈ hm.blocks (gless w.1), r ∈ bl := fun r hr ↦ by
    rw [hble]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  refine ⟨x.seedCtrl, tview (fun v ↦ v) x.seeds, w.1, hm, hT, fun i hi hf ↦ hS.full i hi hf,
    hmem.pages, hmem.used, hmem.usedLe, fun r hr ↦ hbl8 r ?_, fun i hi ↦ hbl8 _ ?_, fun hall ↦ ?_,
    fun i hi hf hne ↦ ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))
  · exact seedsOk_of hH.fit.2.1 hrs hgj hmg hS.rep (gen_full hG) fun i hi hf ↦ hall i hi hf
  · exact not_seedsOk_of hrs hgj hmg hS.rep hT.shape.pow2 hi hf hne

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
