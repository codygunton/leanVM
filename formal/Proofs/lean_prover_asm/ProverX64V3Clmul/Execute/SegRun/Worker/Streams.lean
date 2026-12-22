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

end

end ProverX64V3Clmul.Execute.SegRun.Worker
