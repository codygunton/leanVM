module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryImage

-- `SegRun.segJtTargets`' labels (`s!".LSegmentsSegment_{n}"`), reduced by the kernel.
import all Init.Data.Repr

/-!
# The relative jump tables a contract reads, from the loaded image

`relJt_of_image`: a relative jump table of the image (`proverRelro`, `ls.map .rel32`), near its targets, in the
form the contracts ask: `ProverX64V3Clmul.Shim.RelJtAt`'s conjuncts, which `HintsJtAt` (`.LJTI11_0`) and
`JumpTableAt` (`.LJTI32_0`, its targets as directives of the code) share. Its place at an entry is `inRo_relJt`
with `EntryCtx.place` and `offTable_of_ro`.

Its instances here: the table of the NTT's `GatheredPass::run`'s task on its tag (`.LJTI627_0`, 16 bytes, which
the commitment's fragment of `prove_execution` reaches), the hint map's drop's (`.LJTI11_0`), the fixups' (`.LJTI506_0`), and
`walk::<Segment>`'s two (`SegRun.SegJtAt`, `.LJTI520_0` and `.LJTI520_1`).

Each takes its targets near the table (`Rel32Near`), which `RelroNear.jt` gives. `ImageData` does not: its
`.rel32` word is the offset truncated to 32 bits.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)

@[expose] public section

theorem toUInt8_mod (x : Nat) : (x % 256).toUInt8 = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp
  show (UInt8.ofNat (x % 256)).toNat = (UInt8.ofNat x).toNat
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem rel32_size (ls : List Label) :
    ((ls.map RelroItem.rel32).map RelroItem.size).sum = 4 * ls.length := by
  have h := rel32_sum ls ls.length le_rfl
  have e : (ls.map RelroItem.rel32).take ls.length = ls.map RelroItem.rel32 :=
    List.take_of_length_le (by simp)
  rwa [e] at h

/-- A relative jump table's bytes are a region of the image's relocated tables. -/
theorem inRo_relJt [Kraken.Labels] {l : Label} {ls : List Label}
    (h : (l, ls.map RelroItem.rel32) ∈ proverRelro) (hpos : 0 < ls.length) :
    InRo (addrOf l, 4 * ls.length) :=
  inRo_relro h (rel32_size ls) le_rfl (by omega)

/-- **A relative jump table of the image** in the form of `RelJtAt`: data memory, not wrapping around, its
`j`th `i32` the offset of target `j`'s address from the table. -/
theorem relJt_of_image [Kraken.Labels] {σ : RtState} {m : MachineData} (hI : ImageData m)
    (hS : ImageSafe σ m.dmem) {l : Label} {ls : List Label}
    (h : (l, ls.map RelroItem.rel32) ∈ proverRelro) (hnear : ∀ s ∈ ls, Rel32Near l s) :
    Mapped m.dmem (addrOf l) (4 * ls.length) ∧ NoWrap (addrOf l) (4 * ls.length) ∧
      ∀ j (hj : j < ls.length), ∃ v : BitVec 32,
        BytesAt m.dmem (addrOf l + BitVec.ofNat 64 (4 * j))
            ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
          addrOf l + v.signExtend 64 = addrOf ls[j] := by
  have hr : (addrOf l, 4 * ls.length) ∈ relroRegions proverRelro := by
    rw [← rel32_size ls]
    exact List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) h
  obtain ⟨hmap, hnw, -⟩ := hS.1 _ (ro_sub_image (List.mem_append_right _ hr))
  refine ⟨hmap, hnw, fun j hj ↦ ?_⟩
  have hw := rel32_word (hI.2 _ h) hj
  have hn : ((addrOf ls[j] - addrOf l).setWidth 32).signExtend 64 = addrOf ls[j] - addrOf l :=
    hnear _ (List.getElem_mem hj)
  refine ⟨(addrOf ls[j] - addrOf l).setWidth 32, fun i hi ↦ ?_, ?_⟩
  · have hi' : i < 4 := by rwa [List.length_map, List.length_range] at hi
    rw [ProverAsm.Runtime.WordAt.byte hw hi', List.getElem_map, List.getElem_range, toUInt8_mod]
  · rw [hn, BitVec.add_comm]
    exact BitVec.sub_add_cancel _ _

/-! ## Instances -/

/-- `.LJTI627_0`'s targets, on the tag `0` to `3` (the ingested labels of `.LBB627_<n>`). -/
def gatheredJt : List Label :=
  [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"]

/-- `.LJTI627_0`, 16 bytes. -/
theorem gatheredJt_relro : (".LJTI627_0", gatheredJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 23) (L := proverRelro0) rfl rfl

/-- `.LJTI11_0`'s targets, by an `RHint`'s tag (`ProverX64V3Clmul.Shim.hintsJtTargets`). -/
def hintsDropJt : List Label :=
  [".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11",
    ".LIsaRHintHashMap_9", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_9", ".LIsaRHintHashMap_9",
    ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11",
    ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_11", ".LIsaRHintHashMap_8"]

/-- `.LJTI11_0`, 64 bytes. -/
theorem hintsDropJt_relro : (".LJTI11_0", hintsDropJt.map RelroItem.rel32) ∈ proverRelro :=
  mem_relro (i := 0) (j := 3) (L := proverRelro0) rfl rfl

/-- `.LJTI520_0`'s and `.LJTI520_1`'s targets, literal. -/
def segJtLit : Nat → List Label
  | 0 =>
    [".LSegmentsSegment_32", ".LSegmentsSegment_125", ".LSegmentsSegment_76", ".LSegmentsSegment_87",
      ".LSegmentsSegment_52", ".LSegmentsSegment_132", ".LSegmentsSegment_146",
      ".LSegmentsSegment_92", ".LSegmentsSegment_180", ".LSegmentsSegment_68",
      ".LSegmentsSegment_173", ".LSegmentsSegment_45", ".LSegmentsSegment_60",
      ".LSegmentsSegment_138", ".LSegmentsSegment_38", ".LSegmentsSegment_77"]
  | _ => [".LSegmentsSegment_809", ".LSegmentsSegment_809", ".LSegmentsSegment_838",
      ".LSegmentsSegment_829", ".LSegmentsSegment_855", ".LSegmentsSegment_845"]

theorem segJtTargets_lit : ∀ t < 2, SegRun.segJtTargets t = segJtLit t := by decide +kernel

theorem segJt_relro : ∀ t < 2,
    (SegRun.segJtLabel t, (SegRun.segJtTargets t).map RelroItem.rel32) ∈ proverRelro
  | 0, h => by
    rw [segJtTargets_lit 0 h]
    exact mem_relro (i := 0) (j := 21) (L := proverRelro0) rfl rfl
  | 1, h => by
    rw [segJtTargets_lit 1 h]
    exact mem_relro (i := 0) (j := 22) (L := proverRelro0) rfl rfl
  | _ + 2, h => absurd h (by omega)

/-- **`walk::<Segment>`'s jump tables** (`WorkerPre.jt`'s first half), near the code. -/
theorem segJtAt_of_image [Kraken.Labels] {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t)
    (hnear : ∀ t < 2, ∀ l ∈ SegRun.segJtTargets t, Rel32Near (SegRun.segJtLabel t) l) :
    SegRun.SegJtAt d := by
  intro t ht j hj
  have hn : ((addrOf (SegRun.segJtTargets t)[j] - addrOf (SegRun.segJtLabel t)).setWidth 32).signExtend 64 =
      addrOf (SegRun.segJtTargets t)[j] - addrOf (SegRun.segJtLabel t) :=
    hnear t ht _ (List.getElem_mem hj)
  refine ⟨_, rel32_word (h _ (segJt_relro t ht)) hj, ?_⟩
  rw [hn, BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

/-- `walk::<Segment>`'s jump tables, from the image's relative words near their tables. -/
theorem segJtAt_of_near [Kraken.Labels] {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t)
    (hnear : RelroNear) : SegRun.SegJtAt d :=
  segJtAt_of_image h fun t ht ↦ hnear.jt (segJt_relro t ht)

end

end ProverX64V3Clmul.Execute.ExecOnce
