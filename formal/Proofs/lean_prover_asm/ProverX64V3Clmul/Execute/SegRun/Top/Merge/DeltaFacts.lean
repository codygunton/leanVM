module

public import ProverAsm.Model.Segments.FixupsOk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaWin

/-!
# `merge`'s deltas in `segments::run` (x86-64): what the scan reads

`DeltaF`: the facts the scan of output `j`'s overlay uses, all at the memory `d0` where it starts
(`2698`): the overlay's table (`TabF`, `OverTableAt`), its keys distinct, memory's pages, `held`'s ends,
and what a bucket says of the fifth check (`good`, `bad`). `HeadB.deltaF`: `HeadB` gives them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine memCell Over
  segmentCount inRange)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs pageBytes)

@[expose] public section

/-- **The scan's facts at its start** (memory `d0`), output `j` at `o`, its overlay's table `T` with
control bytes at `ctrl`; memory `mm`, the state the first `j` merges reach. -/
structure DeltaF [Host] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow)
    (bl own : List Region) (d0 : DataMem) (o ctrl : BitVec 64)
    (T : ProverAsm.Model.Segments.RawTable Over) (mm : Mem GPow) (hd : MemHdrs) (held : Nat × Nat) :
    Prop where
  tab : TabF c.KS.ro own d0 (o + 408#64) ctrl 48 (tview (·.cell) T)
  over : ∃ mp, OverTableAt d0 (o + 408#64) ctrl T mp
  uniq : ∀ i ≤ T.mask, ∀ i' ≤ T.mask, (T.ctrl i).toNat < 0x80 → (T.ctrl i').toNat < 0x80 →
    T.key i = T.key i' → i = i'
  pages : PagesAt d0 c.ma hd.pt hd.pg mm.pages mm.cells
  used : WordAt d0 (c.ma + 736#64) 8 mm.used
  usedLe : mm.used ≤ pageCells * mm.pages
  ptIn : hd.pt.block 8 ⊆ bl
  pgIn : ∀ i < mm.pages, (hd.pg i, pageBytes) ∈ bl
  lo : WordAt d0 (c.R + 160#64) 4 held.1
  hi : WordAt d0 (c.R + 36#64) 4 held.2
  good : (∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → inRange held (T.key i) = false →
    (T.val i).init ≤ (memCell mm (T.key i)).count) → DeltaOk c p n j yp
  bad : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → inRange held (T.key i) = false →
    (memCell mm (T.key i)).count < (T.val i).init → ¬ DeltaOk c p n j yp
  /-- The model's segment `j`: its `held`, and every overlay cell in a full bucket. -/
  seg : ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    heldOf g (lastOf j gs.length) = held ∧ OverTableAt d0 (o + 408#64) ctrl T g.2.1.overlay ∧
      ∀ k, (g.2.1.overlay k).isSome → ∃ i ≤ T.mask, (T.ctrl i).toNat < 0x80 ∧ T.key i = k
  mem : ∀ (s' w : WalkState GPow) (gs : List SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w → w.1 = mm

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {tb : Option GPowHdr}
  {σ : RtState} {d : DataMem}

/-- **The scan's facts** from `HeadB`, output `j` at the frame's word `176`, `held`'s ends in the
frame. -/
theorem HeadB.deltaF [ObPin] (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o : BitVec 64}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) (hw : HeldW c p n j yp d) :
    ∃ (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable Over) (mm : Mem GPow) (hd : MemHdrs)
      (held : Nat × Nat), DeltaF c p n j yp bl own d o ctrl T mm hd held := by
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
  have ea : slot ob j + 288#64 + 120#64 = slot ob j + 408#64 := by
    rw [BitVec.add_assoc]
    rfl
  have hG := hP.overGen
  have hS := hseg.overlay
  rw [ea] at hG hS
  -- the table's block is output `j`'s, so the function's
  have hblk : x.over.mask ≠ 0 → tabBlk 48 x.overCtrl x.over.mask ∈ own := fun h0 ↦
    hobl.sub j hj ((heap_tabBlk hHp).2 _ _ hS.hdr.ptr (by
      have h1 := hS.hdr.mask
      rw [BitVec.add_assoc] at h1
      exact h1) h0)
  -- a table of one bucket is hashbrown's static one
  have hro : x.over.mask = 0 → ∀ q, InRange x.overCtrl 16 q → InRegions c.KS.ro q := fun h0 ↦ by
    have h1 : x.overCtrl ∈ SegWalk.emptyCtrls h := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [hP.hx, ite_eq_left h0]
      exact List.mem_singleton.mpr rfl
    exact hE _ h1
  have hT := tabF_of hG hS.hdr (·.cell) hblk hro
  have hp2 : ∃ n, x.over.mask + 1 = 2 ^ n := hT.shape.pow2
  -- every overlay cell has a full bucket, and is listed
  have hbk : ∀ k v, g.2.1.overlay k = some v → ∃ i ≤ x.over.mask, (x.over.ctrl i).toNat < 0x80 ∧
      x.over.key i = k ∧ x.over.val i = v := fun k v h' ↦ rep_bucket hS.rep (gen_full hG) h'
  have hkeys : ∀ k, (g.2.1.overlay k).isSome → k ∈ g.2.1.overlayKeys := by
    obtain ⟨-, -, hrun⟩ := ProverAsm.Model.Segments.runSegs_get hrs
    obtain ⟨_, _, hwk, -⟩ := hrun j g hgj
    exact ProverAsm.Model.Segments.segWalk_overKeys hwk
  obtain ⟨hlo, hhi⟩ := hw.2 s' gs g hrs hgj
  have hbl8 : ∀ r ∈ hm.blocks (gless w.1), r ∈ bl := fun r hr ↦ by
    rw [hble]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  refine ⟨x.overCtrl, x.over, w.1, hm, heldOf g (lastOf j gs.length), hT, ⟨_, hS⟩, ?_, hmem.pages,
    hmem.used, hmem.usedLe, fun r hr ↦ hbl8 r ?_, fun i hi ↦ hbl8 _ ?_, hlo, hhi, fun hall ↦ ?_,
    fun i hi hf hin hlt hok ↦ ?_, fun s2 gs2 g2 hrs2 hg2 ↦ ?_, fun s2 w2 gs2 hrs2 hm2 ↦ ?_⟩
  · -- the keys are distinct
    obtain ⟨g0, -, hgm, -, hgc, hgk, -, mp, hrep, -⟩ := hG
    intro i hi i' hi' hf hf' hk
    refine hrep.uniq i (by rw [hgm]; exact hi) i' (by rw [hgm]; exact hi') ?_ ?_ ?_
    · show (g0.ctrl i).toNat < 0x80
      rw [hgc]; exact hf
    · show (g0.ctrl i').toNat < 0x80
      rw [hgc]; exact hf'
    · exact (hgk i).trans (hk.trans (hgk i').symm)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))))
  · -- every bucket passes: the check does
    refine deltaOk_of_model hrs hgj hmg fun k _ hin o ho ↦ ?_
    obtain ⟨i, hi, hf, rfl, rfl⟩ := hbk k o ho
    exact hall i hi hf hin
  · -- a bucket fails: its cell is listed
    have hov := rep_full hS.rep hp2 hi hf
    exact Nat.not_le.mpr hlt
      (hok s' gs w g hrs hgj hmg _ (hkeys _ (by rw [hov]; rfl)) hin _ hov)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
    obtain rfl := Option.some.inj (hgj.symm.trans hg2)
    refine ⟨rfl, hS, fun k hk ↦ ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨i, hi, hf, hki, -⟩ := hbk k v hv
    exact ⟨i, hi, hf, hki⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
    rw [Option.some.inj (hmg.symm.trans hm2)]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
