module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Worker.SegStep

/-!
# The segment worker (x86-64): past `Prediction::own`

The facts past `Prediction::own` (`Own1`) kept across a leaf that writes only the frame, then the
steps from `postOwn` (25) to `walk::<Segment>`'s call (30).

- `SeedTableAt.keep`: the seeds' table holds while its header's, its control bytes' and its full
  buckets' bytes are unchanged;
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlLen bucketAt)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (SeedTableAt seedEntryAt cellTableBlock emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The seeds' table's bytes -/

/-- **The seeds' table holds** while its header's 32 bytes, its control bytes and its full
buckets' 40 bytes are unchanged. -/
theorem SeedTableAt.keep {d d' : DataMem} {a ctrl : BitVec 64} {t : RawTable Nat Cell}
    {mp : Nat → Option Cell} (h : SeedTableAt d a ctrl t mp)
    (hhdr : ∀ i < 32, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hctrl : ∀ j < ctrlLen t.mask,
      d'.get? (ctrl + BitVec.ofNat 64 j) = d.get? (ctrl + BitVec.ofNat 64 j))
    (hel : ∀ i ≤ t.mask, t.Full i → ∀ o < 40,
      d'.get? (bucketAt ctrl 40 i + BitVec.ofNat 64 o) =
        d.get? (bucketAt ctrl 40 i + BitVec.ofNat 64 o)) :
    SeedTableAt d' a ctrl t mp := by
  obtain ⟨hb, hrep⟩ := h
  have w : ∀ (o : Nat) {v : Nat}, o + 8 ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o _ ho hw ↦
    wordAt_of_same hw fun i hi ↦ by rw [addr_add]; exact hhdr _ (by omega)
  refine ⟨⟨?_, w 8 (by decide) hb.mask, w 16 (by decide) hb.growth, w 24 (by decide) hb.items,
    hb.align, fun j hj ↦ by rw [hctrl j hj]; exact hb.ctrlBytes j hj,
    fun i hi hf ↦ ?_⟩, hrep⟩
  · have := w 0 (by decide) (by rw [BitVec.add_zero]; exact hb.ptr)
    rwa [BitVec.add_zero] at this
  · obtain ⟨hk, hc⟩ := hb.elems i hi hf
    refine ⟨wordAt_of_same hk fun j hj ↦ hel i hi hf j (by omega), cellAt_of_same hc fun j hj ↦ ?_⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hel i hi hf _ (by unfold cellBytes at hj; omega)


/-- A byte of the seeds' table past its header: a control byte or a full bucket's. -/
def TabByte (ctrl : BitVec 64) (t : RawTable Nat Cell) (p : BitVec 64) : Prop :=
  (∃ j < ctrlLen t.mask, p = ctrl + BitVec.ofNat 64 j) ∨
    ∃ i ≤ t.mask, t.Full i ∧ ∃ o < 40, p = bucketAt ctrl 40 i + BitVec.ofNat 64 o

theorem ofNat_add_sub (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 b = x + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- **The seeds' table's bytes past its header**: in its block, or the static empty group's. -/
theorem tab_bytes {ctrl : BitVec 64} {t : RawTable Nat Cell} {mp : Nat → Option Cell}
    {hash : Nat → Nat} (hrep : t.Rep hash mp) {sb : List Region} {eg : BitVec 64}
    (hblk : (t.mask = 0 ∧ sb = [] ∧ ctrl = eg) ∨ sb = [cellTableBlock ctrl t.mask])
    {p : BitVec 64} (hp : TabByte ctrl t p) :
    (∃ q ∈ sb, ∃ o < q.2, p = q.1 + BitVec.ofNat 64 o) ∨ ∃ o < 16, p = eg + BitVec.ofNat 64 o := by
  rcases hblk with ⟨hm, -, rfl⟩ | rfl
  · rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, hf, -⟩
    · exact .inr ⟨j, by unfold ctrlLen at hj; omega, rfl⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      have := (hrep.empty hm).2.2 0 (by decide)
      unfold RawTable.Full at hf
      rw [this] at hf
      exact absurd hf (by decide)
  · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    have hb : ctrl = (ctrl - BitVec.ofNat 64 (40 * (t.mask + 1))) +
        BitVec.ofNat 64 (40 * (t.mask + 1)) := (BitVec.sub_add_cancel _ _).symm
    rcases hp with ⟨j, hj, rfl⟩ | ⟨i, hi, -, o, ho, rfl⟩
    · refine ⟨40 * (t.mask + 1) + j, by unfold cellTableBlock ctrlLen at *; simp only; omega, ?_⟩
      unfold cellTableBlock
      conv => lhs; rw [hb]
      rw [addr_add]
    · refine ⟨40 * (t.mask - i) + o, by unfold cellTableBlock; simp only; omega, ?_⟩
      unfold cellTableBlock HashTable.bucketAt
      conv => lhs; rw [hb]
      rw [show 40 * (t.mask + 1) = 40 * (t.mask - i) + 40 * (i + 1) by
        rw [← Nat.mul_add]; congr 1; omega, ofNat_add_sub, addr_add]


end

public section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- `retain` keeps the buckets. -/
theorem retain_mask (t : RawTable Nat Cell) (q : Nat → Cell → Bool) :
    (t.retain q).mask = t.mask := by
  unfold RawTable.retain
  generalize t.fullList = l
  suffices ∀ t' : RawTable Nat Cell, (l.foldl (fun (t' : RawTable Nat Cell) i ↦
      if q (t'.key i) (t'.val i) then t' else t'.erase i) t').mask = t'.mask from this t
  induction l with
  | nil => intro _; rfl
  | cons i l ih =>
    intro t'
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

omit [GPowTable T] [SharedGPowTable T] in
/-- A seeds' table's block, its `retain`'s. -/
theorem SeedBlk.retain {ctrl : BitVec 64} {t : RawTable Nat Cell} {sb : List Region}
    (h : SeedBlk ctrl t sb) (q : Nat → Cell → Bool) :
    ((t.retain q).mask = 0 ∧ sb = [] ∧ ctrl = addrOf emptyGroupLabel) ∨
      sb = [cellTableBlock ctrl (t.retain q).mask] := by
  rw [retain_mask]
  rcases h with ⟨h1, -, h3, h4⟩ | ⟨-, h⟩
  · exact .inl ⟨h1, h4, h3⟩
  · exact .inr h


/-- The ghosts `Own1` reads. -/
@[expose] def own1Idx : List Nat :=
  [39, 41, 42, 61, 62, 63, 64, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 128,
    140, 141, 142]

omit [GPowTable T] [SharedGPowTable T] in
/-- **`Own1` across a change of memory and ghosts**: the ghosts `own1Idx` kept, the seeds' table's
header's bytes, the segment's blocks `sb ++ cb` (the table's, the cursors') and the static empty
group's bytes unchanged. -/
theorem Own1.keep {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {d d' : MachineData} (h : Own1 c g cc cb sb t0 d)
    (hk : ∀ j ∈ own1Idx, g' j = g j)
    (hhdr : ∀ i < 32, d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      d.dmem.get? (c.seedsA + BitVec.ofNat 64 i))
    (hblk : ∀ q ∈ sb ++ cb, ∀ i < q.2,
      d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i))
    (hgrp : ∀ i < 16, d'.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i)) :
    Own1 c g' cc cb sb t0 d' := by
  have k : ∀ j, j ∈ own1Idx → g' j = g j := hk
  have hcurs : Curs c g' cc cb d'.dmem := by
    rcases h.curs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
    · exact .inl ⟨hn0, (k 41 (by decide)).trans h41, (k 42 (by decide)).trans h42, rfl⟩
    · refine .inr ⟨hpos, by rw [k 41 (by decide)]; exact h41, by rw [k 42 (by decide)]; exact h42,
        by rw [k 41 (by decide), k 42 (by decide)], ?_⟩
      rw [k 41 (by decide)]
      exact hfil.keep fun i hi ↦ hblk (g 41, c.blk) (by simp) i (by simp only [Call.blk]; omega)
  have same : ∀ p, TabByte (g 61) (t0.retain keepSeed) p → d'.dmem.get? p = d.dmem.get? p :=
    fun p hp ↦ by
      rcases tab_bytes h.seeds.2 (h.seeds0.blk.retain _) hp with ⟨q, hq, o, ho, rfl⟩ | ⟨o, ho, rfl⟩
      · exact hblk q (List.mem_append_left _ hq) o ho
      · exact hgrp o ho
  exact
    { pred := ⟨(k 39 (by decide)).trans h.pred.n, h.pred.nlt, (k 108 (by decide)).trans h.pred.nf,
        (k 109 (by decide)).trans h.pred.dnf, (k 110 (by decide)).trans h.pred.fp,
        (k 111 (by decide)).trans h.pred.stride⟩
      spill := ⟨(k 106 (by decide)).trans h.spill.fp, (k 107 (by decide)).trans h.spill.stride⟩
      curs := hcurs
      seeds0 := ⟨(k 62 (by decide)).trans h.seeds0.mask, (k 63 (by decide)).trans h.seeds0.growth,
        (k 64 (by decide)).trans h.seeds0.items, by rw [k 61 (by decide)]; exact h.seeds0.blk⟩
      rep := h.rep
      seeds := by
        rw [k 61 (by decide)]
        exact SeedTableAt.keep h.seeds hhdr (fun j hj ↦ same _ (.inl ⟨j, hj, rfl⟩))
          fun i hi hf o ho ↦ same _ (.inr ⟨i, hi, hf, o, ho, rfl⟩)
      growth := (k 102 (by decide)).trans h.growth
      items := (k 103 (by decide)).trans h.items
      pages := (k 100 (by decide)).trans h.pages
      count := (k 101 (by decide)).trans h.count
      own0 := (k 104 (by decide)).trans h.own0
      own1 := (k 105 (by decide)).trans h.own1
      seg := ⟨(k 140 (by decide)).trans h.seg.next0, (k 141 (by decide)).trans h.seg.next1,
        (k 142 (by decide)).trans h.seg.parLo⟩
      ns := (k 128 (by decide)).trans h.ns }

omit [GPowTable T] [SharedGPowTable T] in
/-- `PpO`'s facts past the segment's own cells. -/
@[expose] def OwnR (c : Call T) (g : Nat → BitVec 64) (cc : Nat) (cb sb : List Region)
    (t0 : RawTable Nat Cell) (d : MachineData) : Prop :=
  PredG c g ∧ SpillG c g ∧ Curs c g cc cb d.dmem ∧ SeedsG g t0 sb ∧
    t0.Rep foldHash (c.args0 cc) ∧
    SeedTableAt d.dmem c.seedsA (g 61) (t0.retain keepSeed)
      (fun k ↦ (c.args0 cc k).filter (keepSeed k)) ∧
    g 102 = BitVec.ofNat 64 (t0.retain keepSeed).growth ∧
    g 103 = BitVec.ofNat 64 (t0.retain keepSeed).items ∧
    g 100 = c.hp.ptr ∧ g 101 = BitVec.ofNat 64 c.n ∧
    g 104 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32])) ∧
    g 105 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]))

/-- `PpO` is `InSeg` and `OwnR`. -/
theorem ppO_iff {g : Nat → BitVec 64} {d : MachineData} :
    PpO c g d ↔ ∃ cc cb sb t0, InSeg c g cc (sb ++ cb) (c.x0 cc).1.1.cells d ∧
      OwnR c g cc cb sb t0 d := Iff.rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- **`Prediction::own`'s facts and the segment's words make `Own1`**: `OwnR` at `g` in `d`, the
segment's words (`SegG`) and the streams' count at `g'`, the other ghosts of `own1Idx` kept, the
bytes `Own1.keep` reads unchanged. -/
theorem Own1.ofOwn {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {d d' : MachineData} (h : OwnR c g cc cb sb t0 d)
    (hseg : SegG c g' cc) (hns : g' 128 = BitVec.ofNat 64 c.ns)
    (hk : ∀ j ∈ own1Idx, j ≠ 128 → j ≠ 140 → j ≠ 141 → j ≠ 142 → g' j = g j)
    (hhdr : ∀ i < 32, d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      d.dmem.get? (c.seedsA + BitVec.ofNat 64 i))
    (hblk : ∀ q ∈ sb ++ cb, ∀ i < q.2,
      d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i))
    (hgrp : ∀ i < 16, d'.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i)) :
    Own1 c g' cc cb sb t0 d' := by
  obtain ⟨hpred, hsp, hcurs, hs0, hrep, hseeds, h102, h103, h100, h101, h104, h105⟩ := h
  -- `g` with the segment's words of `g'`
  let gx : Nat → BitVec 64 := fun j ↦
    if j = 128 ∨ j = 140 ∨ j = 141 ∨ j = 142 then g' j else g j
  have x : ∀ j, ¬(j = 128 ∨ j = 140 ∨ j = 141 ∨ j = 142) → gx j = g j := fun j hj ↦ by
    simp only [gx, hj, ite_false]
  have y : ∀ j, (j = 128 ∨ j = 140 ∨ j = 141 ∨ j = 142) → gx j = g' j := fun j hj ↦ by
    simp only [gx, hj, ite_true]
  have hO : Own1 c gx cc cb sb t0 d :=
    { pred := ⟨(x 39 (by decide)).trans hpred.n, hpred.nlt, (x 108 (by decide)).trans hpred.nf,
        (x 109 (by decide)).trans hpred.dnf, (x 110 (by decide)).trans hpred.fp,
        (x 111 (by decide)).trans hpred.stride⟩
      spill := ⟨(x 106 (by decide)).trans hsp.fp, (x 107 (by decide)).trans hsp.stride⟩
      curs := by
        rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
        · exact .inl ⟨hn0, (x 41 (by decide)).trans h41, (x 42 (by decide)).trans h42, rfl⟩
        · refine .inr ⟨hpos, by rw [x 41 (by decide)]; exact h41,
            by rw [x 42 (by decide)]; exact h42, by rw [x 41 (by decide), x 42 (by decide)], ?_⟩
          rw [x 41 (by decide)]; exact hfil
      seeds0 := ⟨(x 62 (by decide)).trans hs0.mask, (x 63 (by decide)).trans hs0.growth,
        (x 64 (by decide)).trans hs0.items, by rw [x 61 (by decide)]; exact hs0.blk⟩
      rep := hrep
      seeds := by rw [x 61 (by decide)]; exact hseeds
      growth := (x 102 (by decide)).trans h102
      items := (x 103 (by decide)).trans h103
      pages := (x 100 (by decide)).trans h100
      count := (x 101 (by decide)).trans h101
      own0 := (x 104 (by decide)).trans h104
      own1 := (x 105 (by decide)).trans h105
      seg := ⟨(y 140 (by decide)).trans hseg.next0, (y 141 (by decide)).trans hseg.next1,
        (y 142 (by decide)).trans hseg.parLo⟩
      ns := (y 128 (by decide)).trans hns }
  refine hO.keep (fun j hj ↦ ?_) hhdr hblk hgrp
  by_cases hs : j = 128 ∨ j = 140 ∨ j = 141 ∨ j = 142
  · exact (y j hs).symm
  · rw [x j hs]
    exact hk j hj (fun e ↦ hs (.inl e)) (fun e ↦ hs (.inr (.inl e)))
      (fun e ↦ hs (.inr (.inr (.inl e)))) fun e ↦ hs (.inr (.inr (.inr e)))

/-! ## Bytes a leaf or a call keeps -/

omit [GPowTable T] [SharedGPowTable T] in
/-- **A byte off the frame is unchanged** by a leaf that writes only the frame. -/
theorem leaf_off (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {d d' : DataMem}
    (hs : SameOutside d d' (InLim env lim0)) {p : BitVec 64}
    (hp : ¬InRange c.fr.base (workerFrame + 8) p) : d'.get? p = d.get? p :=
  hs p fun hin ↦ hp (frame_write he h0 hin).2

/-- A byte of a block of the segment is off the frame. -/
theorem Mid.blk_off (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    {q : Region} (hq : q ∈ xb) {i : Nat} (hi : i < q.2) :
    ¬InRange c.fr.base (workerFrame + 8) (q.1 + BitVec.ofNat 64 i) := fun hr ↦ by
  obtain ⟨t, ht, hte⟩ := inRange_addr hr
  exact Fr.heapish_not_clean (h.rt.heapish (List.mem_append_left _ hq) i hi) he.ok.frame_clean ht
    hte

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte of a region the worker reads is off the frame. -/
theorem read_off (he : c.Entry) {R : Region} (hR : R ∈ c.reads) {i : Nat} (hi : i < R.2) :
    ¬InRange c.fr.base (workerFrame + 8) (R.1 + BitVec.ofNat 64 i) :=
  Apart.not_inRange (Apart.symm' (he.read_frame hR (by omega))) (he.read_clean hR).1
    he.ok.frame_clean.1 hi

omit [GPowTable T] [SharedGPowTable T] in
/-- **A byte of a clean region is unchanged** by a call into the runtime from the frame's base,
which gives it `G` but not that byte. -/
theorem clean_call (he : c.Entry) {σ' σ'' : RtState} {bl : List Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' bl d1) (hd : rspOf d1 = c.fr.base) (hk : Kept c.m0.dmem d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost c.rt c.S σ' σ'' G d1 d2) {b : BitVec 64} {n : Nat}
    (hcl : c.fr.Clean b n) {i : Nat} (hi : i < n) (hG : ¬G (b + BitVec.ofNat 64 i)) :
    d2.dmem.get? (b + BitVec.ofNat 64 i) = d1.dmem.get? (b + BitVec.ofNat 64 i) :=
  hpost.2.2.2.1 _ fun h ↦ by
    rcases h with h | h | h | h
    · exact Fr.not_own_clean hrt.own hcl hi h
    · exact he.ok.not_scratch_clean hd hcl hi h
    · exact hG h
    · have := hk _ (hcl.2.1 i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- **`Own1` across a leaf that writes only the frame**, its ghosts kept, the seeds' table's
header's bytes unchanged. -/
theorem Own1.leaf (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {d d' : MachineData} (h : Own1 c g cc cb sb t0 d)
    (hk : ∀ j ∈ own1Idx, g' j = g j) {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Nat → Cell} (hmid : Mid c cc σ' bl xb F d) (hsb : ∀ q ∈ sb ++ cb, q ∈ xb) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0))
    (hhdr : ∀ i < 32, d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      d.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) :
    Own1 c g' cc cb sb t0 d' :=
  h.keep hk hhdr (fun q hq _ hi ↦ leaf_off he h0 hs (hmid.blk_off he (hsb q hq) hi))
    fun _ hi ↦ leaf_off he h0 hs (read_off he Call.group_mem hi)

end

public section
variable {T : Type} {c : Call T} [Host] {k : Nat}

/-- **A frame word a cut knows**: its bytes at the cut's state. -/
theorem known_frame {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs.take 1 = [(17, frameSize + 8)])
    {o j : Nat} (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ B.words) {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (g j) i) := by
  have := hB.m.known _ hw i hi
  rwa [Env.base_eq (region0 hrs hB)] at this

/-- The seeds' table's header words: `ctrl` (ghost 61), the mask (62), `growth_left` (102),
`items` (103), at frame 192. -/
@[expose] def hdrWords : List Write :=
  [⟨0, 192, 8, .var 61⟩, ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 102⟩, ⟨0, 216, 8, .var 103⟩]

omit [Host] in
/-- `postOwn` knows the seeds' table's header. -/
theorem hdr_postOwn : ∀ w ∈ hdrWords, w ∈ postOwn.words := by
  intro w hw
  simp only [hdrWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [postOwn]

omit [Host] in
/-- So does a cut whose words extend `postOwn`'s. -/
theorem hdr_post {B : Cut2} {ws : List Write} (h : B.words = postOwn.words ++ ws) :
    ∀ w ∈ hdrWords, w ∈ B.words := fun w hw ↦ by
  rw [h]; exact List.mem_append_left _ (hdr_postOwn w hw)

/-- **The seeds' table's header's bytes are unchanged** between two cuts that know its words with
the same ghosts. -/
theorem hdr_same {A B : Cut2} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize c.Out H A P g st)
    (hB : At2 k c.m0 frameSize c.Out H' B P' g' st')
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) (hB0 : B.rs.take 1 = [(17, frameSize + 8)])
    (hwA : ∀ w ∈ hdrWords, w ∈ A.words) (hwB : ∀ w ∈ hdrWords, w ∈ B.words)
    (hg : ∀ j ∈ [61, 62, 102, 103], g' j = g j) :
    ∀ i < 32, st'.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i) := by
  intro i hi
  have e : ∀ q : Nat, q < 4 → ∀ r < 8, i = 8 * q + r →
      ∀ j, (⟨0, 192 + 8 * q, 8, .var j⟩ : Write) ∈ hdrWords → g' j = g j →
        st'.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i) := by
    intro q _ r hr hi' j hw hj
    have a : c.seedsA + BitVec.ofNat 64 i = c.fr.base + BitVec.ofNat 64 (192 + 8 * q + r) := by
      rw [show c.seedsA = c.fr.base + BitVec.ofNat 64 192 from rfl, addr_add, hi', Nat.add_assoc]
    rw [a, known_frame hB hB0 (hwB _ hw) hr, known_frame hA hA0 (hwA _ hw) hr, hj]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ i = 8 * q + r := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide),
    (Nat.div_add_mod i 8).symm⟩
  have hq : q < 4 := by omega
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl
  · exact e 0 hq r hr rfl 61 (by simp [hdrWords]) (hg 61 (by simp))
  · exact e 1 hq r hr rfl 62 (by simp [hdrWords]) (hg 62 (by simp))
  · exact e 2 hq r hr rfl 102 (by simp [hdrWords]) (hg 102 (by simp))
  · exact e 3 hq r hr rfl 103 (by simp [hdrWords]) (hg 103 (by simp))

end

public section
variable {T : Type} {c : Call T} [Host] {k : Nat}

/-- **A cut's facts once the seeds' table's header is as at `A`**: `B`'s facts `P'` given the
header's bytes unchanged from `st`, both cuts knowing its words with the same ghosts. -/
theorem At2.hdr {A B : Cut2} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize c.Out H A P g st)
    (hB : At2 k c.m0 frameSize c.Out H' B (fun g' d' ↦ (∀ i < 32,
      d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) = st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) →
        P' g' d') g' st')
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) (hB0 : B.rs.take 1 = [(17, frameSize + 8)])
    (hwA : ∀ w ∈ hdrWords, w ∈ A.words) (hwB : ∀ w ∈ hdrWords, w ∈ B.words)
    (hg : ∀ j ∈ [61, 62, 102, 103], g' j = g j) :
    At2 k c.m0 frameSize c.Out H' B P' g' st' :=
  ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born,
    hB.p (hdr_same hA hB hA0 hB0 hwA hwB hg)⟩

end

public section

/-! ## The streams' phase's values -/

theorem toNat_add32 (x y : BitVec 64) :
    (BinOp.apply .add .W32 x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)),
    ← Nat.add_mod]

theorem toNat_mul32 (x y : BitVec 64) :
    (BinOp.apply .mul .W32 x y).toNat = (x.toNat * y.toNat) % 2 ^ 32 := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)),
    ← Nat.mul_mod]

theorem toNat_lo32 (x : BitVec 64) : (UnOp.apply (.bytes 0 4) .W64 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem toNat_trunc32 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem ult32 (x y : BitVec 64) :
    CmpOp.apply .ult .W32 x y = decide (x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth]

/-- `fp + (k - 2) stride` in `u32` arithmetic, `k - 2` a 64-bit value. -/
theorem fp_mod (fp st k : Nat) :
    (fp % 2 ^ 32 + st % 2 ^ 32 * (k % 2 ^ 64 % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
      (fp + k * st) % 2 ^ 32 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mul_comm k st]
  simp [Nat.add_mod, Nat.mul_mod]

theorem wordAt_lt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 := by
  rw [← h.2]
  exact digitSum_lt _ (fun _ ↦ UInt8.toNat_lt _) 4

end

public section
variable [Kraken.Labels]

/-- **`start(b).fp`** (`fpB`) from the spilled `fp` and `stride` and `b`. -/
theorem fpB_val {E : Env} {p : Prediction Arg} {b : Nat} (h2 : 2 ≤ b)
    (h106 : E.vars 106 = BitVec.ofNat 64 p.at2.fp) (h107 : E.vars 107 = BitVec.ofNat 64 p.stride)
    (h31 : E.vars 31 = BitVec.ofNat 64 b) (hfp : p.at2.fp < 2 ^ 32) (hst : p.stride < 2 ^ 32) :
    (fpB.eval E).toNat = fp32 p b := by
  have e : (bm2.eval E) = BitVec.ofNat 64 (b - 2) := by
    show BinOp.apply .add .W64 (E.vars 31) (BitVec.ofNat 64 18446744073709551614) = _
    simp only [BinOp.apply, low_W64, ext_W64, h31]
    exact sub2_val h2
  show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (E.vars 106))
    (BinOp.apply .mul .W32 (UnOp.apply (.bytes 0 4) .W64 (E.vars 107))
      (UnOp.apply (.bytes 0 4) .W64 (bm2.eval E)))).toNat = _
  rw [toNat_add32, toNat_mul32, toNat_lo32, toNat_lo32, toNat_lo32, e, h106, h107,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.at2.fp < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : p.stride < 2 ^ 64), fp_mod]
  rfl

end

/-! ## Windows into the segment's blocks -/

public section

/-- **Sub-ranges of apart ranges are apart.** -/
theorem apart_sub {a b : BitVec 64} {n m o o' s s' : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (ho : o + s ≤ n) (ho' : o' + s' ≤ m) (hs : 0 < s) (hs' : 0 < s') :
    Apart (a + BitVec.ofNat 64 o) s (b + BitVec.ofNat 64 o') s' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

variable {T : Type} [Kraken.Labels] {c : Call T}

/-- **A window into a block of the segment**: data memory, not wrapping, heapish. -/
theorem blk_sub {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {d : MachineData} (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) {q : Region}
    (hq : q ∈ xb) {o sz : Nat} (hle : o + sz ≤ q.2) (hpos : 0 < sz) :
    Mapped d.dmem (q.1 + BitVec.ofNat 64 o) sz ∧ NoWrap (q.1 + BitVec.ofNat 64 o) sz ∧
      ∀ i < sz, c.fr.Heapish (q.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hq' : q ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  obtain ⟨hmap, hnw, -⟩ := hrt.handed _ hq'
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨fun i hi ↦ by rw [addr_add]; exact hmap _ (by omega), by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ by rw [addr_add]; exact hrt.heapish hq' _ (by omega)⟩

variable [GPowTable T] [SharedGPowTable T]

/-- **`Mid` after a leaf** that writes the frame and a window (region 17, `sz` bytes) into the
segment's block `q`. -/
theorem Mid.leaf_blk (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h1 : c.lo ≤ cc) (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {q : Region} {o sz : Nat}
    (hq : q ∈ xb) (hle : o + sz ≤ q.2)
    (h17 : env.regions[17]? = some (q.1 + BitVec.ofNat 64 o, sz))
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (17, 0, sz)])) :
    Mid c cc σ' bl xb F d' := by
  have hq' : q ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  -- a byte of the window is one of the block's
  have blkB : ∀ a, (∃ b n, env.regions[17]? = some (b, n) ∧ ∃ i < sz, a = b + BitVec.ofNat 64 i) →
      ∃ j < q.2, a = q.1 + BitVec.ofNat 64 j := fun a ⟨b, n, hb, i, hi, ha⟩ ↦ by
    rw [h17] at hb
    cases hb
    exact ⟨o + i, by omega, ha.trans (addr_add _ _ _)⟩
  refine h.keep he h1 h2 hk hs (fun a ha ↦ ?_) (fun a ha hf ↦ ?_)
    (h.rt.keep hs hk (fun a ha ↦ ?_) fun a ha ↦ (inLim_win ha).elim
      (fun ha ↦ he.ok.mapped_scratchRet h.kept.toRel (scratch_ret (frame_write he h0 ha).1))
      fun ha ↦ by
        obtain ⟨j, hj, rfl⟩ := blkB a ha
        exact (h.rt.handed _ hq').1 j hj)
    h.xbFoot h.xbDisj
  · rcases inLim_win ha with ha | ha
    · exact .inr (frame_write he h0 ha).1
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact .inl (h.rt.heapish hq' j hj)
  · rcases inLim_win ha with ha | ha
    · exact (foot_facts he h2.le h.rt h.kept hf).2.2 (scratch_ret (frame_write he h0 ha).1)
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact h.xbFoot _ hq j hj hf
  · rcases inLim_win ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := inRange_addr (frame_write he h0 ha).2
      exact he.ok.safe_frame h.rt.own hi
    · obtain ⟨j, hj, rfl⟩ := blkB a ha
      exact h.rt.safe hq' hj

omit [GPowTable T] [SharedGPowTable T] in
/-- **A byte outside a window** is unchanged by a leaf that writes the frame and the window
(region 17, `sz` bytes at `w`), the byte off the frame and off the window. -/
theorem leaf_off_win (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {w : BitVec 64} {sz : Nat}
    (h17 : env.regions[17]? = some (w, sz)) {d d' : DataMem}
    (hs : SameOutside d d' (InLim env [(0, 0, frameSize), (17, 0, sz)])) {p : BitVec 64}
    (hp : ¬InRange c.fr.base (workerFrame + 8) p) (hw : ∀ i < sz, p ≠ w + BitVec.ofNat 64 i) :
    d'.get? p = d.get? p :=
  hs p fun hin ↦ by
    rcases inLim_win hin with h | ⟨b, n, hb, i, hi, rfl⟩
    · exact hp (frame_write he h0 h).2
    · rw [h17] at hb; cases hb; exact hw i hi rfl

end

end ProverX64V3Clmul.Execute.SegRun.Worker
