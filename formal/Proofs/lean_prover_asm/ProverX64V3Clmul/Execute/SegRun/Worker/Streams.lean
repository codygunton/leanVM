module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ArgsStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopB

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
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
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

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The seeds' table stays** across a leaf that writes only the frame, its header's bytes
unchanged: its control bytes and buckets are in its block, one of the segment's, or the static
empty group's. -/
theorem seeds_frame (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    {sb : List Region} (hsb : ∀ q ∈ sb, q ∈ xb) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) {ctrl : BitVec 64} {t : RawTable Nat Cell}
    {mp : Nat → Option Cell} (hT : SeedTableAt d.dmem c.seedsA ctrl t mp)
    (hblk : (t.mask = 0 ∧ sb = [] ∧ ctrl = addrOf emptyGroupLabel) ∨
      sb = [cellTableBlock ctrl t.mask])
    (hhdr : ∀ i < 32, d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      d.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) :
    SeedTableAt d'.dmem c.seedsA ctrl t mp := by
  have same : ∀ p, TabByte ctrl t p → d'.dmem.get? p = d.dmem.get? p := fun p hp ↦
    hs p fun hin ↦ by
      obtain ⟨-, hr⟩ := frame_write he h0 hin
      rcases tab_bytes hT.2 hblk hp with ⟨q, hq, o, ho, rfl⟩ | ⟨o, ho, rfl⟩
      · obtain ⟨t', ht, hte⟩ := inRange_addr hr
        exact Fr.heapish_not_clean
          (h.rt.heapish (List.mem_append_left _ (hsb q hq)) o ho) he.ok.frame_clean ht hte
      · have hap := he.read_frame Call.group_mem (show 0 < 16 by decide)
        have hcl := he.read_clean Call.group_mem
        exact Apart.not_inRange (Apart.symm' hap) hcl.1 he.ok.frame_clean.1 ho hr
  exact SeedTableAt.keep hT hhdr (fun j hj ↦ same _ (.inl ⟨j, hj, rfl⟩))
    fun i hi hf o ho ↦ same _ (.inr ⟨i, hi, hf, o, ho, rfl⟩)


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
  rcases h with ⟨h1, -, h3, h4⟩ | h
  · exact .inl ⟨h1, h4, h3⟩
  · exact .inr h


/-- The ghosts `Own1` reads. -/
def own1Idx : List Nat :=
  [39, 41, 42, 61, 62, 63, 64, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 128,
    140, 141, 142]

/-- **`Own1` across a leaf that writes only the frame**, its ghosts kept, the seeds' table's
header's bytes unchanged. -/
theorem Own1.leaf (he : c.Entry) {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {d d' : MachineData} (h : Own1 c g cc cb sb t0 d)
    (hk : ∀ j ∈ own1Idx, g' j = g j) {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Nat → Cell} (hmid : Mid c cc σ' bl xb F d) (hsb : ∀ q ∈ sb, q ∈ xb)
    (hcb : ∀ q ∈ cb, q ∈ xb) {env : Env} (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0))
    (hhdr : ∀ i < 32, d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
      d.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) :
    Own1 c g' cc cb sb t0 d' := by
  have k : ∀ j, j ∈ own1Idx → g' j = g j := hk
  have hcurs : Curs c g' cc cb d'.dmem := by
    rcases h.curs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
    · exact .inl ⟨hn0, (k 41 (by decide)).trans h41, (k 42 (by decide)).trans h42, rfl⟩
    · refine .inr ⟨hpos, by rw [k 41 (by decide)]; exact h41, by rw [k 42 (by decide)]; exact h42,
        by rw [k 41 (by decide), k 42 (by decide)], ?_⟩
      rw [k 41 (by decide)]
      exact filled_frame he hmid (hcb _ (by simp)) h0 hs le_rfl hfil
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
        exact seeds_frame he hmid hsb h0 hs h.seeds (h.seeds0.blk.retain _) hhdr
      growth := (k 102 (by decide)).trans h.growth
      items := (k 103 (by decide)).trans h.items
      pages := (k 100 (by decide)).trans h.pages
      count := (k 101 (by decide)).trans h.count
      own0 := (k 104 (by decide)).trans h.own0
      own1 := (k 105 (by decide)).trans h.own1
      seg := ⟨(k 140 (by decide)).trans h.seg.next0, (k 141 (by decide)).trans h.seg.next1,
        (k 142 (by decide)).trans h.seg.parLo⟩
      ns := (k 128 (by decide)).trans h.ns }


end

section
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
def hdrWords : List Write :=
  [⟨0, 192, 8, .var 61⟩, ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 102⟩, ⟨0, 216, 8, .var 103⟩]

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

end ProverX64V3Clmul.Execute.SegRun.Worker
