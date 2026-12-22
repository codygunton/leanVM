module

public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# The memory image's dispatch on the machine

`layout::build`'s memory image (`parallel::for_each_chunk(cells / 1024, …)`, directive `2231`) publishes
`memoryImageJob` and calls `drain`. Under the pool's contract and the closure's (`MemoryImageJobSpec`),
`memoryImage_site` gives `wordsEff_site`'s post: word `i < 1024·⌊cells / 1024⌋` of column `c` is the model's value
of cell `i` (`memVal`, `cellValues` through the cell's page), every other byte outside `DrainFrame` as it was.
`memoryImage_site_model`: on `build`'s branch, those words are the four image columns of `build`'s
`Witness::columns` (`cellValues_eq`, `build_columns`).

The invariant `MemoryImageInv` reads only `memoryImageReads`, apart from the columns, so it survives the claims'
writes (`memoryImage_invFrame`).
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64

@[expose] public section

/-- The memory image's words: column `c`'s word `i` is the `F64` of cell `i`'s value `c`. -/
def memVal (mem : Memory) (gpow : Array K) (c i : Nat) : BitVec 64 :=
  kWord ((cellValues gpow (mem.page (i >>> pageLog)) i).toArray.getD c 0)

end

public section

/-- A byte `o + i` into a region of `n ≤ 2 ^ 64` bytes, `o + i < n`, is in it. -/
theorem inRange_add_add (b : BitVec 64) {o i n : Nat} (h : o + i < n) (hn : n ≤ 2 ^ 64) :
    InRange b n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [InRange, BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem inRange_add (b : BitVec 64) {i n : Nat} (h : i < n) (hn : n ≤ 2 ^ 64) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  have := inRange_add_add b (o := 0) (i := i) (by omega) hn
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem bytesAt_of_agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (he : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (he i hi).trans (h i hi)

theorem kBytes_length (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, K.toBytes,
      LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    omega

/-- **The invariant reads no byte of the columns**: it survives a change of memory confined to the columns that
keeps mapped memory mapped. -/
theorem memoryImage_invFrame [Kraken.Labels] (y : MemoryImageEnv) (mem : Memory) (gpow : Array K) (cells : Nat)
    (d d' : DataMem) (h : MemoryImageInv y mem gpow cells d) (hk : Kept d d')
    (hs : SameOutside d d' (InColumns y.cols cells)) : MemoryImageInv y mem gpow cells d' := by
  obtain ⟨h0, h1, h2, h3, hpl, hq0, hq8, hlen, hcp, hcells, hvec, hks, hunw, hco⟩ := h
  obtain ⟨hcm, hpw, hra, hrw⟩ := hco
  -- A byte of a region apart from the columns keeps its value.
  have hR : ∀ r ∈ memoryImageReads y mem gpow, ∀ p, InRange r.1 r.2 p →
      d'.get? p = d.get? p := fun r hr p hp ↦ hs p fun ⟨c, hc, hin⟩ ↦ by
    have hcol : InRegions (y.cols.map fun c ↦ (c, 8 * cells)) p := ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hin⟩
    exact hra p hcol ⟨r, hr, hp⟩
  have hNW : ∀ r ∈ memoryImageReads y mem gpow, r.2 ≤ 2 ^ 64 := fun r hr ↦ by
    have := hrw r hr; unfold NoWrap at this; omega
  -- The bytes `o + i`, `i < n`, of a region `(b, sz)` of those, `o + n ≤ sz`.
  have hreg : ∀ {b : BitVec 64} {sz o n : Nat}, (b, sz) ∈ memoryImageReads y mem gpow →
      o + n ≤ sz → ∀ i < n, d'.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun hb hn i hi ↦
    hR _ hb _ (inRange_add_add _ (by simp only; omega) (hNW _ hb))
  have hreg0 : ∀ {b : BitVec 64} {sz n : Nat}, (b, sz) ∈ memoryImageReads y mem gpow →
      n ≤ sz → ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i) := fun hb hn i hi ↦
    hR _ hb _ (inRange_add _ (by simp only; omega) (hNW _ hb))
  have mem_r : ∀ r ∈ memoryImageReads y mem gpow, r ∈ memoryImageReads y mem gpow := fun _ h ↦ h
  have rData : (y.data, 32) ∈ memoryImageReads y mem gpow := mem_r _ (by simp [memoryImageReads])
  have rPl : (y.pl, 1) ∈ memoryImageReads y mem gpow := mem_r _ (by simp [memoryImageReads])
  have rQ : (y.q, 16) ∈ memoryImageReads y mem gpow := mem_r _ (by simp [memoryImageReads])
  have rCp : (y.cp, 32) ∈ memoryImageReads y mem gpow := mem_r _ (by simp [memoryImageReads])
  have rPb : (y.pb, 8 * mem.pages.size) ∈ memoryImageReads y mem gpow :=
    mem_r _ (by simp [memoryImageReads])
  have rGb : (y.gb, 8 * gpow.size) ∈ memoryImageReads y mem gpow :=
    mem_r _ (by simp [memoryImageReads])
  have rUnw : (addrOf unwrittenCellLabel, 32) ∈ memoryImageReads y mem gpow :=
    mem_r _ (by simp [memoryImageReads])
  have rPage : ∀ p < mem.pages.size,
      (y.pages p, 32 * 2 ^ pageLog) ∈ memoryImageReads y mem gpow :=
    fun p hp ↦ List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
  have rX : (y.x, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rGp : (y.gp, 24) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have w0 : ∀ {b : BitVec 64} {sz o n v : Nat}, (b, sz) ∈ memoryImageReads y mem gpow →
      o + n ≤ sz → ProverAsm.Runtime.WordAt d (b + BitVec.ofNat 64 o) n v → ProverAsm.Runtime.WordAt d' (b + BitVec.ofNat 64 o) n v :=
    fun hb hn hw ↦ hw.of_agree (hreg hb hn)
  have wb : ∀ {b : BitVec 64} {sz n v : Nat}, (b, sz) ∈ memoryImageReads y mem gpow →
      n ≤ sz → ProverAsm.Runtime.WordAt d b n v → ProverAsm.Runtime.WordAt d' b n v := fun hb hn hw ↦ hw.of_agree (hreg0 hb hn)
  have bytes : ∀ {b : BitVec 64} {sz o : Nat} {bs : List UInt8}, (b, sz) ∈ memoryImageReads y mem gpow →
      o + bs.length ≤ sz → BytesAt d (b + BitVec.ofNat 64 o) bs → BytesAt d' (b + BitVec.ofNat 64 o) bs :=
    fun hb hn h ↦ bytesAt_of_agree h (hreg hb hn)
  have usize : ∀ {b : BitVec 64} {sz o v : Nat}, (b, sz) ∈ memoryImageReads y mem gpow →
      o + 8 ≤ sz → UsizeAt d (b + BitVec.ofNat 64 o) v → UsizeAt d' (b + BitVec.ofNat 64 o) v :=
    fun hb hn h ↦ ⟨h.1, bytes hb (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hn) h.2⟩
  have vec : ∀ {a ptr : BitVec 64} {sz len : Nat}, (a, sz) ∈ memoryImageReads y mem gpow → 24 ≤ sz →
      VecAt d a ptr len → VecAt d' a ptr len := by
    intro a ptr sz len ha hsz ⟨cap, hc, hp, hl, h1, h2, h3, h4⟩
    have hc' := usize (o := 0) ha (by omega) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hc'
    exact ⟨cap, hc', usize ha (by omega) hp, usize ha (by omega) hl, h1, h2, h3, h4⟩
  have hks' : KsAt d' y.gb gpow.toList := ⟨hks.1, bytesAt_of_agree hks.2 fun i hi ↦
    hreg0 rGb (by rw [kBytes_length, Array.length_toList]) i hi⟩
  have hunw' : BytesAt d' (addrOf unwrittenCellLabel) (List.replicate 32 0) :=
    bytesAt_of_agree hunw (hreg0 rUnw (by simp))
  -- The memory's cells.
  obtain ⟨hml, hmv, hpg⟩ := hcells
  have hcells' : CellsAt d' y.x mem y.pages y.pb := by
    refine ⟨usize rX (by decide) hml, vec rX (by decide) hmv, fun p hp ↦ ?_⟩
    obtain ⟨hsz, hpa, hnz, hcl⟩ := hpg p hp
    refine ⟨hsz, ?_, hnz, fun i hi ↦ ?_⟩
    · have := usize (b := y.pb) (o := 8 * p) rPb (by omega) hpa
      exact this
    · obtain ⟨hb, hc⟩ := hcl i hi
      have hlen : (mem.pages[p].getD i Cell.unwritten).word.toBytes.length = 24 := by
        simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      refine ⟨bytes (o := 32 * i) (rPage p hp) (by rw [hlen]; simp only [pageLog]; omega) hb, ?_⟩
      refine ProverAsm.Runtime.WordAt.of_agree hc fun j hj ↦ ?_
      have := hreg (o := 32 * i) (n := 32) (rPage p hp) (by simp only [pageLog]; omega) (24 + j) (by omega)
      show d'.get? (y.pages p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) =
        d.get? (y.pages p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 24 + BitVec.ofNat 64 j)
      rwa [BitVec.add_assoc (y.pages p + _), ← BitVec.ofNat_add]
  exact ⟨wb rData (by decide) h0, w0 rData (by decide) h1, w0 rData (by decide) h2, w0 rData (by decide) h3,
    wb rPl (by decide) hpl, wb rQ (by decide) hq0, w0 rQ (by decide) hq8, hlen,
    fun c hc ↦ w0 rCp (by omega) (hcp c hc), hcells', vec rGp (by decide) hvec, hks', hunw',
    ⟨fun c hc ↦ ⟨fun i hi ↦ hk _ ((hcm c hc).1 i hi), (hcm c hc).2⟩, hpw, hra, hrw⟩⟩

/-- **The memory image's dispatch**: under the pool's contract for race-free jobs and the closure's
(`MemoryImageJobSpec`), `drain`, entered with the memory image's job published, the counter at `0`, the invariant
(`MemoryImageInv`), the runtime's state and the workers' scratches in place, the job's bytes and its stack off them,
and its stack apart from the job's bytes, writes the columns' first `1024·⌊cells / 1024⌋` words, cell `i`'s values
(`memVal`), every other byte as it was outside `DrainFrame` (`WordsPost`). The columns hold no byte of
`WORKER_ID` (at `cell`). -/
theorem memoryImage_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hj : MemoryImageJobSpec rt S off cell) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T w0 : Nat} {y : MemoryImageEnv} {vt : BitVec 64}
    {mem : Memory} {gpow : Array K} {cells : Nat}
    (hcell : ∀ c ∈ y.cols, ∀ i < 8, ¬ InRange c (8 * cells) (cell + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (memoryImageJob y.data vt cells) cell 0 w0 m ∧
        MemoryImageInv y mem gpow cells m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, MemoryImageJ y mem gpow cells p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ MemoryImageJ y mem gpow cells p)
      (WordsPost y.cols 1024 cells (cells / 1024) (memVal mem gpow) S σ T lines) := by
  intro m hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hco⟩ := hP.2.1
  have hjob := hj T tbs y vt mem gpow cells (fun _ _ ↦ True)
  exact wordsEff_site hd (memVal mem gpow) (fun c hc ↦ (hco.1 c hc).2)
    hco.2.1 hcell (memoryImage_invFrame y mem gpow cells) hjob m hP

/-- **The memory image is the model's**: with `build`'s run `r` (`RunAgrees`) at `2 ^ κ` cells, word `i` of image
column `c < 4` written by the dispatch (`WordsPost`) is word `i` of column `c` of `build`'s `Witness::columns`. -/
theorem memoryImage_site_model {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
    {L : Protocol.Verifier.Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode) {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill) {chunk : Nat} (hchunk : 0 < chunk)
    {w : StackWitness} (hw : build chunk fill r (StackLayout.ofLayout L) = some w) {i c : Nat} (hi : i < 2 ^ κ)
    (hc : c < 4) :
    memVal r.mem (gPowers r.span) c i = kWord (((w.columns (StackLayout.ofLayout L)).getD c #[]).getD i 0) := by
  rw [(build_columns hL hmem hbc hr hfill hchunk hw).1, ← cellValues_eq img acc r hr _ hi hc]
  unfold memVal memValue
  simp [Vector.getElem_toArray, Array.getD_eq_getD_getElem?, hc]

end

end ProverAsm.Layout.Jobs.MemoryImage
