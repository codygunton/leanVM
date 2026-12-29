module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.State
public import ProverX64V3Clmul.Execute.ExecOnce.Disp
public import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.ColdTopology
public import ProverAsm.Contract.Prove.ImageProject
public import ProverAsm.Contract.Prove.LayoutWarm
public import ProverAsm.Contract.Prove.ImageReturn
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure03
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
import ProverAsm.Commit.X64.StandardFrob
import ProverAsm.Heavy
-- `segJtTargets`' labels (`s!".LSegmentsSegment_{n}"`), reduced by the kernel.
import all Init.Data.Repr

/-!
# The image that the executor reads (x86-64): one interface

`ExecLoaded` is the one fact of the linked and loaded library that `execute_once` and its callees take. It is a proof-side interface: the image
`execImage` is loaded at the entry of `prove`. `execImage` is `proveImage` (`ImageLists.lean`) with `execOnly`: the objects that the executor reads
and that those lists do not have (the strings and templates of its errors, the hints' names, the Keccak cells, the vtables of the trace's jobs, one
group of the hash tables). Its suppliers (P.02, P.03: the checked
ELF file and its load, `verifyX64Elf`'s accepted layout, the bias and the captured bindings), or OPEN where none proves it for a process yet:

| field | supplier |
| --- | --- |
| `link.link` | P.03: the accepted layout and the bias (alignments, no wrap, apartness) |
| the same for the `tls_index` labels | P.02: the layout's extension, which chooses their places: the process has none, its accesses are relaxed |
| `link.cells…` | P.03: the thread-locals' offsets in the layout; for the block at `tb`, the captured thread pointer |
| `link.path` | P.03: the accepted layout |
| `file`, `mapped` | P.03 for the file's bytes. OPEN: that memory at `prove`'s entry still holds them (P.03's `Observed`, no capture at that point yet) |
| `loader.got`, `.weak`, `.cxa`, `.scratch` | P.03: the captured bias and bindings, at the process's start; to `prove`'s entry as for `file` |
| `loader.tls` | P.02: the extension's words (its `joint_memory`), with the proposal H4 there. OPEN until that is accepted |
| `off` | OPEN: the entry's contract for `σ0` and `Z`; the layout says nothing of the runtime |
| `hole` | the entry's precondition (`EntryPre`'s clause `HoleUnmapped`) |
| `tableAt`, `tablePos` | P.03: `TABLE`'s address, evaluated on the accepted layout (the checker asks alignment 1), at a page-aligned base (E39) |
| `code` | P.02: the five functions are in the checked specification (E40) |

P.02 and P.03 are proved at another base than this file, and not yet for `execImage`.

The rest is derived here. `Cov r`: the region `r` is in one of the image's read-only objects, which `covered` decides by the lists.
`SegConsts`, `OnceConsts`, `LoopConsts` and `PlanConsts`: the places from `Cov`, the bytes and alignments from the same lists.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.WalkMem (roData constRegs JtAt)

@[expose] public section

/-- **The five bodies of the segment workers' walk that `workerCode` does not list** (E40), at their places. -/
structure WorkerPlaced [Host] : Prop where
  insert : ∃ k, Placed ExecuteFoldInsert.code k
  fold : ∃ k, Placed ExecuteFoldClosure03.code k
  closure : ∃ k, Placed SegmentClosure17.code k
  heapBase : ∃ k, Placed SegmentsSegment2.code k
  grow : ∃ k, Placed Std.RawVecGrowOne4.code k

/-- **What the executor reads and `proveImage` does not list.** -/
def execOnly : Image where
  parts := [(unknownFnLabel, 0, [60, 117, 110, 107, 110, 111, 119, 110, 32, 102, 110, 62]),
    (lineTemplateLabel, 0, [0xc0, 0x07, 32, 40, 108, 105, 110, 101, 32, 0xc0, 0x01, 41, 0]),
    (popMissingLabel, 0, [19, 110, 111, 32, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96, 192, 1, 96, 0]),
    (popExhaustedLabel, 0, [16, 119, 105, 116, 110, 101, 115, 115, 32, 115, 116, 114, 101, 97, 109, 32, 96, 192, 25, 96, 32, 101, 120, 104, 97, 117,
      115, 116, 101, 100, 32, 40, 110, 101, 101, 100, 115, 32, 101, 110, 116, 114, 121, 32, 192, 6, 44, 32, 104, 97, 115, 32, 192, 1, 41, 0]),
    (popLengthLabel, 0, [9, 119, 105, 116, 110, 101, 115, 115, 32, 96, 192, 8, 96, 32, 101, 110, 116, 114, 121, 32, 192, 7, 32, 104, 111, 108, 100,
      115, 32, 192, 25, 32, 118, 97, 108, 117, 101, 115, 44, 32, 116, 104, 101, 32, 100, 101, 115, 116, 105, 110, 97, 116, 105, 111, 110, 32, 192, 0]),
    (twiceTemplateLabel, 0, twiceTemplateBytes), (HashTable.linksPoolLabel, 0, List.replicate 16 HashTable.ctrlDeleted),
    (profKeyLabel, 0, [68, 66, 71, 95, 80, 82, 79, 70]),
    (WalkMem.cellPartsLabel, 0, ProverAsm.Model.Execute.keccakCells.flatMap fun c ↦ wordLE c.1 ++ wordLE c.2),
    (WalkMem.zeroWordLabel, 0, List.replicate 24 0), (SegRun.segWorkerVt, 0, wordLE 0 ++ wordLE 8 ++ wordLE 8),
    (strWriteVtLabel, 8, wordLE 24 ++ wordLE 8)]
  reads := [(WalkMem.hintNamesLabel, 16), (WalkMem.hintNamesRelLabel, 64), (SegRun.segWorkerVt, 48), (strWriteVtLabel, 32), (fixVt, 48), (cntVt, 48),
    (Disp.eoVt, 48)] ++
    appendVts.map fun v ↦ (v.1, vtableCall + 8)
  aligns := [(HashTable.linksPoolLabel, 16)]
  slots := [(strWriteVtLabel, 0, stringDropLabel), (strWriteVtLabel, 24, writeStrLabel)] ++ appendVts.map fun v ↦ (v.1, vtableCall, v.2.trampoline)

/-- **The image that the executor reads.** -/
def execImage : Image := proveImage.add execOnly

/-- **The executor's image is loaded** at the entry `m0` of `prove` with the runtime at `σ0`; `Z`: the bytes that the run may write. -/
structure ExecLoaded [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (tb : BitVec 64) (off : Nat) : Prop where
  link : ImageLink execImage tb
  file : FileAt execImage m0.dmem
  mapped : ∀ r ∈ execImage.fixed, Mapped m0.dmem r.1 r.2
  loader : LoaderAt execImage off m0
  off : ∀ q, InRegions execImage.fixed q → ¬ HeapByte Z σ0 m0 q
  hole : HoleUnmapped m0.dmem
  tableAt : (addrOf Hints.tableLabel).toNat % 8 = 0
  tablePos : 0 < (addrOf Hints.tableLabel).toNat
  code : WorkerPlaced

/-- **The bytes `o` to `o + n` from the label `l` are in one read-only object of the image**, by its lists. -/
def covered (I : Image) (l : Label) (o n : Nat) : Bool :=
  decide (0 < n) && (I.tables.any (fun t ↦ t.1 == l && o + n ≤ t.2.length) || I.parts.any (fun p ↦ p.1 == l && p.2.1 ≤ o && o + n ≤ p.2.1 + p.2.2.length) ||
    I.slots.any (fun s ↦ s.1 == l && s.2.1 ≤ o && o + n ≤ s.2.1 + 8) || I.jumps.any (fun j ↦ j.1 == l && o + n ≤ 4 * j.2.length) ||
    I.reads.any (fun r ↦ r.1 == l && o + n ≤ r.2) || I.tls.any fun t ↦ t == l && o + n ≤ 16)

/-- **The region `r` is in one read-only object of the image.** -/
def Cov [Kraken.Labels] (r : Region) : Prop := 0 < r.2 ∧ ∃ g ∈ execImage.fixed, ∃ k, r.1 = g.1 + BitVec.ofNat 64 k ∧ k + r.2 ≤ g.2

end

public section

section
variable [Kraken.Labels] {l : Label} {o n : Nat}

theorem cov_of (h : covered execImage l o n = true) : Cov (addrOf l + BitVec.ofNat 64 o, n) := by
  rw [covered, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  have at0 : ∀ {m : Nat}, (addrOf l, m) ∈ execImage.fixed → o + n ≤ m → Cov (addrOf l + BitVec.ofNat 64 o, n) := fun hg hn ↦ ⟨h0, _, hg, o, rfl, hn⟩
  have at' : ∀ {a m : Nat}, (addrOf l + BitVec.ofNat 64 a, m) ∈ execImage.fixed → a ≤ o → o + n ≤ a + m → Cov (addrOf l + BitVec.ofNat 64 o, n) :=
    fun {a m} hg h1 h2 ↦ ⟨h0, _, hg, o - a, by
      show _ = addrOf l + BitVec.ofNat 64 a + BitVec.ofNat 64 (o - a)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1], by dsimp only; omega⟩
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((((⟨t, ht, rfl, h⟩ | ⟨p, hp, ⟨rfl, h1⟩, h2⟩) | ⟨s, hs, ⟨rfl, h1⟩, h2⟩) | ⟨j, hj, rfl, h⟩) | ⟨r, hr, rfl, h⟩) | ⟨t, ht, rfl, h⟩
  · exact at0 (table_fixed ht) h
  · exact at' (part_fixed hp) h1 h2
  · exact at' (slot_fixed hs) h1 h2
  · exact at0 (jump_fixed hj) h
  · exact at0 (reads_fixed hr) h
  · exact at0 (tls_fixed ht) h

omit [Kraken.Labels] in
/-- An object that the executor adds is one of its image: the check reads the short lists only. -/
theorem covered_only (h : covered execOnly l o n = true) : covered execImage l o n = true := by
  simp only [covered, execImage, Image.add, List.any_append, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ((((h | h) | h) | h) | h) | h <;> simp only [h, or_true, true_or]

theorem cov_label (h : covered execImage l 0 n = true) : Cov (addrOf l, n) := by
  have := cov_of h
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem cov_got (h : l ∈ execImage.got) : Cov (gotAddr l, 8) := ⟨Nat.succ_pos _, _, got_fixed h, 0, (BitVec.add_zero _).symm, Nat.le_of_eq (Nat.zero_add _)⟩

theorem Cov.byte {r : Region} (h : Cov r) {q : BitVec 64} (hq : InRange r.1 r.2 q) : InRegions execImage.fixed q := by
  obtain ⟨h0, g, hg, k, e, hk⟩ := h
  refine ⟨g, hg, ?_⟩
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

theorem Cov.got {r : Region} {tb : BitVec 64} (h : Cov r) (hL : ImageLink execImage tb) : GotApart r.1 r.2 := fun l hl i hi hin ↦ by
  obtain ⟨g, hg, hq⟩ := h.byte hin
  exact hL.got (fixed_region hg) l hl i hi hq

theorem Cov.noWrap {r : Region} {tb : BitVec 64} (h : Cov r) (hL : ImageLink execImage tb) : NoWrap r.1 r.2 := by
  obtain ⟨h0, g, hg, k, e, hk⟩ := h
  have hw : g.1.toNat + g.2 ≤ 2 ^ 64 := hL.noWrap (fixed_region hg)
  show r.1.toNat + r.2 ≤ 2 ^ 64
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end

/-! ## The regions of the executor -/

section
variable [Kraken.Labels]

theorem cov_ro : ∀ r ∈ (roData : List Region), Cov r := by
  unfold roData
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
  refine ⟨⟨fun t ht ↦ cov_label ?_, cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel),
    cov_label (by decide +kernel), cov_label (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩, fun q hq ↦ cov_label ?_⟩
  · exact (show ∀ t ∈ List.range 3, covered execImage (WalkMem.jtLabel t) 0 (4 * WalkMem.jtSize t) = true by decide +kernel) t ht
  · exact (show ∀ q ∈ WalkMem.keccakRoLabels, covered execImage q.1 0 q.2 = true by decide +kernel) q hq

theorem cov_const : ∀ r ∈ (constRegs : List Region), Cov r := by
  unfold constRegs
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
  exact ⟨fun l hl ↦ cov_label ((show ∀ l ∈ Hints.lookupLabels, covered execImage l 0 16 = true by decide +kernel) l hl), cov_label (by decide +kernel),
    cov_of (o := 32) (by decide +kernel), cov_got (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩

theorem cov_err : ∀ r ∈ (errConstRegions : List Region), Cov r := by
  unfold errConstRegions
  simp only [errConsts, List.map_cons, List.map_nil, List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel),
    cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (n := 32) (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩

theorem cov_run : ∀ r ∈ (ProverAsm.Statement.tableRegions runRoData : List Region), Cov r := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  exact cov_label ((show ∀ t ∈ runRoData, covered execImage t.1 0 t.2.length = true by decide +kernel) t ht)

theorem cov_append : ∀ r ∈ (appendRoRegions : List Region), Cov r := by
  unfold appendRoRegions
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons]
  exact ⟨fun v hv ↦ cov_of (covered_only ((show ∀ v ∈ appendVts, covered execOnly v.1 vtableCall 8 = true by decide +kernel) v hv)), cov_label (by decide +kernel),
    fun _ h ↦ absurd h List.not_mem_nil⟩

theorem cov_args : ∀ q ∈ SegRun.Args.argsConsts, Cov (addrOf q.1, 16) := fun q hq ↦
  cov_label ((show ∀ q ∈ SegRun.Args.argsConsts, covered execImage q.1 0 16 = true by decide +kernel) q hq)

theorem cov_vts : ∀ r ∈ ([(addrOf SegRun.segWorkerVt, vtableCall + 8), ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8),
    ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8)] : List Region), Cov r := by
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (covered_only (by decide +kernel)), cov_of (covered_only (by decide +kernel)), cov_of (covered_only (by decide +kernel)),
    fun _ h ↦ absurd h List.not_mem_nil⟩

theorem cov_words : Cov (addrOf SegRun.Args.emptyTableLabel, 32) ∧ Cov (addrOf SegRun.ownLowLabel, 4) :=
  ⟨cov_label (by decide +kernel), cov_label (by decide +kernel)⟩

theorem cov_jts : Cov (addrOf fixupsJT, 24) ∧ Cov (addrOf (SegRun.segJtLabel 0), 4 * (SegRun.segJtTargets 0).length) ∧
    Cov (addrOf (SegRun.segJtLabel 1), 4 * (SegRun.segJtTargets 1).length) :=
  ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel)⟩

theorem cov_segRo : ∀ r ∈ (segRunRoRegions : List Region), Cov r := by
  have h := cov_vts
  unfold segRunRoRegions
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons] at h ⊢
  exact ⟨⟨h.1, cov_words.1, cov_words.2, h.2.1, h.2.2.1, cov_jts.1, cov_jts.2.1, cov_jts.2.2, fun _ h ↦ absurd h List.not_mem_nil⟩, cov_append, cov_args⟩

theorem cov_pool : ∀ r ∈ (SegWalk.segPoolRegions : List Region), Cov r := by
  have tab : ∀ {ps : List (Label × List UInt8)}, (∀ p ∈ ps, covered execImage p.1 0 p.2.length = true) →
      ∀ r ∈ (HashTable.poolRegions ps : List Region), Cov r := fun h r hr ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact cov_label (h p hp)
  unfold SegWalk.segPoolRegions
  simp only [List.forall_mem_append]
  refine ⟨⟨?_, tab (by decide +kernel)⟩, tab (by decide +kernel)⟩
  unfold SegWalk.poolRegions
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩

/-- **Each region that `segments::run`'s precondition names is in the image.** -/
theorem cov_segImage : ∀ r ∈ (segRunImageRegions : List Region), Cov r := by
  unfold segRunImageRegions
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨cov_ro, cov_const⟩, cov_err⟩, cov_run⟩, cov_segRo, cov_pool⟩

theorem cov_once : ∀ r ∈ (onceConstRegions : List Region), Cov r := by
  unfold onceConstRegions
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), cov_err⟩

theorem cov_loop : ∀ r ∈ (loopConstRegions : List Region), Cov r := by
  unfold loopConstRegions
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), fun _ h ↦ absurd h List.not_mem_nil⟩

theorem cov_plan : ∀ r ∈ (PlanJob.planConstRegions : List Region), Cov r := by
  unfold PlanJob.planConstRegions
  simp only [List.forall_mem_cons]
  exact ⟨cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel), cov_label (by decide +kernel),
    fun _ h ↦ absurd h List.not_mem_nil⟩

end

/-! ## What the executor takes -/

section
variable [Host] {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat}

theorem ExecLoaded.place (h : ExecLoaded Z σ0 m0 tb off) {r : Region} (hr : Cov r) :
    Mapped m0.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ HeapByte Z σ0 m0 q := by
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ h.off q (hr.byte hq)⟩
  obtain ⟨g, hg, hq⟩ := hr.byte (ProverAsm.Runtime.inRange_add hi)
  exact BarFix.mapped (h.mapped g hg) hq

omit [Host] in
/-- **A part of a list of bytes.** -/
theorem bytes_sub {d : DataMem} {a : BitVec 64} {cs bs : List UInt8} {k : Nat} (h : BytesAt d a cs) (hk : k + bs.length ≤ cs.length)
    (hs : (cs.drop k).take bs.length = bs) : BytesAt d (a + BitVec.ofNat 64 k) bs := fun i hi ↦ by
  have e : cs[k + i]? = bs[i]? := by
    conv_rhs => rw [← hs]
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop]
  have h1 : k + i < cs.length := by omega
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi] at e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ h1, e]

/-- The bytes `bs` are at the label `l`, `o` bytes on, in one constant of the lists. -/
@[expose] def bytesIn (I : Image) (l : Label) (o : Nat) (bs : List UInt8) : Bool :=
  I.tables.any (fun t ↦ t.1 == l && (decide (o + bs.length ≤ t.2.length) && (t.2.drop o).take bs.length == bs)) ||
    I.parts.any fun p ↦ p.1 == l && (decide (p.2.1 ≤ o ∧ o - p.2.1 + bs.length ≤ p.2.2.length) && (p.2.2.drop (o - p.2.1)).take bs.length == bs)

theorem ExecLoaded.bytesAt (h : ExecLoaded Z σ0 m0 tb off) {l : Label} {o : Nat} {bs : List UInt8} (hb : bytesIn execImage l o bs = true) :
    BytesAt m0.dmem (addrOf l + BitVec.ofNat 64 o) bs := by
  simp only [bytesIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  rcases hb with ⟨t, ht, rfl, h1, h2⟩ | ⟨p, hp, rfl, ⟨h0, h1⟩, h2⟩
  · exact bytes_sub (h.file.table _ ht).1 h1 h2
  · have := bytes_sub (h.file.part _ hp) h1 h2
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h0] at this

/-- A constant of the lists has its bytes. -/
theorem ExecLoaded.bytes (h : ExecLoaded Z σ0 m0 tb off) {l : Label} {bs : List UInt8} (hb : bytesIn execImage l 0 bs = true) :
    BytesAt m0.dmem (addrOf l) bs := by
  have := h.bytesAt hb
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The `n` bytes of the number `v`. -/
@[expose] def leBytes (n v : Nat) : List UInt8 := (List.range n).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

omit [Host] in
theorem wordAt_leBytes {d : DataMem} {a : BitVec 64} {n v : Nat} (hv : v < 256 ^ n) (h : BytesAt d a (leBytes n v)) : WordAt d a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    rw [h i (by simpa [leBytes] using hi)]
    simp [leBytes]

theorem ExecLoaded.word (h : ExecLoaded Z σ0 m0 tb off) {l : Label} {o n v : Nat} (hv : v < 256 ^ n)
    (hb : bytesIn execImage l o (leBytes n v) = true) : WordAt m0.dmem (addrOf l + BitVec.ofNat 64 o) n v := wordAt_leBytes hv (h.bytesAt hb)

/-- A relocated word. -/
theorem ExecLoaded.slot (h : ExecLoaded Z σ0 m0 tb off) {l l' : Label} {o : Nat} (hb : (l, o, l') ∈ execImage.slots) :
    WordAt m0.dmem (addrOf l + BitVec.ofNat 64 o) 8 (addrOf l').toNat := h.file.slot (l, o, l') hb

/-- **`errConsts`'s bytes.** The vtable of `String`'s `Write` has two relocated words. -/
theorem ExecLoaded.errBytes (h : ExecLoaded Z σ0 m0 tb off) : ErrBytesAt m0.dmem := by
  unfold ErrBytesAt errConsts
  simp only [List.forall_mem_cons]
  refine ⟨h.bytes (by decide +kernel), h.bytes (by decide +kernel), h.bytes (by decide +kernel), h.bytes (by decide +kernel), h.bytes (by decide +kernel),
    h.bytes (by decide +kernel), ?_, fun _ h ↦ absurd h List.not_mem_nil⟩
  have w0 : WordAt m0.dmem (addrOf strWriteVtLabel + BitVec.ofNat 64 0) 8 (addrOf stringDropLabel).toNat := h.slot (by decide +kernel)
  have w3 : WordAt m0.dmem (addrOf strWriteVtLabel + BitVec.ofNat 64 24) 8 (addrOf writeStrLabel).toNat := h.slot (by decide +kernel)
  have b1 : BytesAt m0.dmem (addrOf strWriteVtLabel + BitVec.ofNat 64 8) ([24, 0, 0, 0, 0, 0, 0, 0] ++ [8, 0, 0, 0, 0, 0, 0, 0]) :=
    h.bytesAt (by decide +kernel)
  intro i hi
  have hi : i < 32 := hi
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 24 ∨ 24 ≤ i) with h1 | h1 | h1
  · have := w0.byte h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add] at this
    refine this.trans (congrArg some ?_)
    simp [strWriteVtBytes, labelBytes, h1]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
    have := b1 j (by simp; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    refine this.trans (congrArg some ?_)
    have hj : j < 16 := by omega
    interval_cases j <;> simp [strWriteVtBytes, labelBytes]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 24 + j := ⟨i - 24, by omega⟩
    have := w3.byte (show j < 8 by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    refine this.trans (congrArg some ?_)
    simp only [strWriteVtBytes]
    rw [List.getElem_append_right (by simp [labelBytes])]
    simp [labelBytes]

/-- The label `l` is at a multiple of `n`: by the list of alignments, or as a table of the trusted text (`tableAlign`). -/
@[expose] def aligned (l : Label) (n : Nat) : Bool :=
  decide ((l, n) ∈ execImage.aligns) || execImage.tables.any fun t ↦ t.1 == l && ProverAsm.Statement.tableAlign l == n

/-- An aligned constant of the lists. -/
theorem ExecLoaded.align (h : ExecLoaded Z σ0 m0 tb off) {l : Label} {n : Nat} (hb : aligned l n = true) : (addrOf l).toNat % n = 0 := by
  simp only [aligned, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with hb | ⟨t, ht, rfl, e⟩
  · exact h.link.link.align _ hb
  · have := (h.file.table t ht).2
    rwa [e] at this

omit [Host] in
/-- **Two aligned groups whose first bytes differ are apart.** -/
theorem groups_apart {d : DataMem} {a b : BitVec 64} {x y : UInt8} (ha : d.get? (a + BitVec.ofNat 64 0) = some x)
    (hb : d.get? (b + BitVec.ofNat 64 0) = some y) (a0 : a.toNat % 16 = 0) (b0 : b.toNat % 16 = 0) (hxy : x ≠ y) : Apart a 16 b 16 := by
  unfold Apart
  by_contra hc
  obtain rfl : a = b := BitVec.eq_of_toNat_eq (by omega)
  rw [ha] at hb
  exact hxy (Option.some.inj hb)

/-- **`OnceConsts` from the image.** -/
theorem ExecLoaded.once (h : ExecLoaded Z σ0 m0 tb off) : OnceConsts Z σ0 m0 where
  mapped r hr := (h.place (cov_once r hr)).1
  noWrap r hr := (cov_once r hr).noWrap h.link
  off r hr := (h.place (cov_once r hr)).2
  tmpl := h.bytes (by decide +kernel)
  err := h.errBytes
  tls := h.loader.tls _ (by decide +kernel)

/-- **`LoopConsts` from the image.** -/
theorem ExecLoaded.loop (h : ExecLoaded Z σ0 m0 tb off) : LoopConsts Z σ0 m0 where
  mapped r hr := (h.place (cov_loop r hr)).1
  noWrap r hr := (cov_loop r hr).noWrap h.link
  off r hr := (h.place (cov_loop r hr)).2
  al r hr := by
    simp only [loopConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.align (by decide +kernel)
    · exact h.align (by decide +kernel)
  grpB := h.bytes (by decide +kernel)
  poolB := h.bytes (by decide +kernel)
  apart := groups_apart (h.bytes (l := anon14) (bs := List.replicate 16 HashTable.ctrlEmpty) (by decide +kernel) 0 (by decide))
    (h.bytes (l := ".LCPI273_0") (bs := List.replicate 16 HashTable.ctrlDeleted) (by decide +kernel) 0 (by decide))
    (h.align (by decide +kernel)) (h.align (by decide +kernel)) (by decide)
  hole := h.hole

omit [Host] in
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · exact h b ((ProverX64V3Clmul.Runtime.inRange_iff ha).2 (by omega)) ((ProverX64V3Clmul.Runtime.inRange_iff hb).2 (by omega))
  · exact h a ((ProverX64V3Clmul.Runtime.inRange_iff ha).2 (by omega)) ((ProverX64V3Clmul.Runtime.inRange_iff hb).2 (by omega))

/-- **A constant of the image is off `TABLE`.** -/
theorem ExecLoaded.offTable (h : ExecLoaded Z σ0 m0 tb off) {r : Region} (hr : Cov r) :
    Apart r.1 r.2 (addrOf Hints.tableLabel) Hints.tableBytes := by
  have ho : Obj.In execImage (.static (Hints.tableLabel, Hints.tableBytes)) :=
    show (Hints.tableLabel, Hints.tableBytes) ∈ execImage.statics by decide +kernel
  refine apart_of_bytes (hr.noWrap h.link) (h.link.noWrap (Obj.region (tb := tb) ho)) hr.1 (by decide) fun q h1 h2 ↦ ?_
  obtain ⟨g, hg, hin⟩ := hr.byte h1
  exact obj_fixed h.link ho hg hin h2

/-- **`TABLE` is off `__errno_location`'s GOT slot** (`hte` of `seed_run`). -/
theorem ExecLoaded.errno (h : ExecLoaded Z σ0 m0 tb off) :
    Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8 := by
  have ho : Obj.In execImage (.static (Hints.tableLabel, Hints.tableBytes)) :=
    show (Hints.tableLabel, Hints.tableBytes) ∈ execImage.statics by decide +kernel
  have hg : (gotAddr "__errno_location", 8) ∈ execImage.fixed := got_fixed (by decide +kernel)
  have n1 : (addrOf Hints.tableLabel).toNat + Hints.tableBytes ≤ 2 ^ 64 := h.link.noWrap (Obj.region (tb := tb) ho)
  have n2 : (gotAddr "__errno_location").toNat + 8 ≤ 2 ^ 64 := h.link.noWrap (fixed_region hg)
  have hd : ∀ q, InRange (addrOf Hints.tableLabel) Hints.tableBytes q → ¬ InRange (gotAddr "__errno_location") 8 q := fun q h1 h2 ↦
    obj_fixed h.link ho hg h2 h1
  have h0 : 0 < Hints.tableBytes := by decide
  exact apart_of_bytes n1 n2 h0 (by decide) hd

/-- The pools of a list. -/
theorem ExecLoaded.pools (h : ExecLoaded Z σ0 m0 tb off) {ps : List (Label × List UInt8)}
    (hp : ∀ p ∈ ps, bytesIn execImage p.1 0 p.2 = true ∧ aligned p.1 16 = true) : HashTable.PoolsAt m0.dmem ps := fun p hm ↦
  ⟨h.bytes (hp p hm).1, h.align (hp p hm).2⟩

/-- The trace's vtables do not wrap around. -/
theorem appendVt_noWrap (h : ExecLoaded Z σ0 m0 tb off) {v : Label × RowKind} (hv : v ∈ appendVts) :
    NoWrap (Kraken.label! v.1).toBitVec (vtableCall + 8) :=
  (cov_label ((show ∀ v ∈ appendVts, covered execImage v.1 0 (vtableCall + 8) = true by decide +kernel) v hv)).noWrap h.link

/-- A jump table's targets in the lists. -/
def jumpsOf (l : Label) : List Label := ((execImage.jumps.find? fun j ↦ j.1 == l).map (·.2)).getD []

/-- The code `F` has the label `l` at its directive `i`. -/
def labelAt (F : List Directive) (i : Nat) (l : Label) : Bool :=
  match F[i]? with
  | some (.label l') => l' == l
  | _ => false

omit [Host] in
theorem labelAt_eq {F : List Directive} {i : Nat} {l : Label} (h : labelAt F i l = true) : F[i]? = some (.label l) := by
  unfold labelAt at h
  split at h
  · rename_i l' e
    rw [e, beq_iff_eq.1 h]
  · exact absurd h (by decide)

/-- The interpreter's jump tables. -/
theorem ExecLoaded.jt (h : ExecLoaded Z σ0 m0 tb off) {k : Nat} (hp : Placed ExecuteMem.code k) : JtAt m0.dmem k := fun t ht ↦ by
  obtain ⟨k1, k2, k3⟩ := (show ∀ t < 3, (WalkMem.jtLabel t, jumpsOf (WalkMem.jtLabel t)) ∈ execImage.jumps ∧
    (jumpsOf (WalkMem.jtLabel t)).length = WalkMem.jtSize t ∧
    ∀ j < WalkMem.jtSize t, labelAt ExecuteMem.code (WalkMem.jtTarget t j) ((jumpsOf (WalkMem.jtLabel t)).getD j "") = true by decide +kernel) t ht
  have hc : Cov (addrOf (WalkMem.jtLabel t), 4 * WalkMem.jtSize t) :=
    cov_ro _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)))
  refine ⟨(h.place hc).1, hc.noWrap h.link, fun j hj ↦ ?_⟩
  have hj' : j < (jumpsOf (WalkMem.jtLabel t)).length := k2.symm ▸ hj
  obtain ⟨v, w1, w2⟩ := h.file.jump _ k1 j hj'
  refine ⟨v, w1, w2.trans ?_⟩
  have e := labelAt_eq (k3 j hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at e
  exact congrArg Int64.toBitVec (hp.label e)

/-- The segment workers' vtable. -/
theorem ExecLoaded.workerVt (h : ExecLoaded Z σ0 m0 tb off) : SegWorkerVtAt m0.dmem := by
  refine ⟨?_, h.word (o := 8) (by decide) (by decide +kernel), h.word (o := 16) (by decide) (by decide +kernel), h.slot (o := 24) (by decide +kernel),
    h.slot (o := 32) (by decide +kernel), h.slot (by decide +kernel)⟩
  have := h.word (l := SegRun.segWorkerVt) (o := 0) (n := 8) (v := 0) (by decide) (by decide +kernel)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The empty table of the workers' arguments. -/
theorem ExecLoaded.emptyTable (h : ExecLoaded Z σ0 m0 tb off) : EmptyRawTableAt m0.dmem := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := h.slot (l := SegRun.Args.emptyTableLabel) (o := 0) (l' := SegRun.Args.emptyGroupLabel) (by decide +kernel)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact h.word (by decide) ((show ∀ i < 3, bytesIn execImage SegRun.Args.emptyTableLabel (8 * (i + 1)) (leBytes 8 0) = true by decide +kernel) i hi)

/-- What the merge's finish reads. -/
theorem ExecLoaded.finishRo (h : ExecLoaded Z σ0 m0 tb off) : FinishRoAt m0.dmem := by
  refine ⟨h.slot (by decide +kernel), (cov_label (by decide +kernel)).noWrap h.link, h.slot (by decide +kernel), (cov_label (by decide +kernel)).noWrap h.link,
    fun i hi ↦ ?_, (cov_label (by decide +kernel)).noWrap h.link⟩
  have k1 : (fixupsJT, (List.range 6).map fixupsArm) ∈ execImage.jumps := by decide +kernel
  obtain ⟨v, w1, w2⟩ := h.file.jump _ k1 i (by simpa using hi)
  refine ⟨v.toNat, w1, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  simpa using w2

/-- What the trace's append reads. -/
theorem ExecLoaded.appendRo (h : ExecLoaded Z σ0 m0 tb off) : AppendRoAt m0.dmem :=
  ⟨fun v hv ↦ ⟨h.slot ((show ∀ v ∈ appendVts, (v.1, vtableCall, v.2.trampoline) ∈ execImage.slots by decide +kernel) v hv), appendVt_noWrap h hv⟩,
    (cov_label (by decide +kernel)).noWrap h.link, h.loader.tls _ (by decide +kernel)⟩

/-- The read-only data of `segments::run` itself. -/
theorem ExecLoaded.segRo (h : ExecLoaded Z σ0 m0 tb off) : SegRunRoAt m0.dmem := by
  refine ⟨h.workerVt, h.emptyTable, fun q hq ↦ ?_, h.bytes (by decide +kernel), h.finishRo, h.appendRo, fun t ht j hj ↦ ?_⟩
  · obtain ⟨p1, p2⟩ := (show ∀ q ∈ SegRun.Args.argsConsts, bytesIn execImage q.1 0 q.2 = true ∧ aligned q.1 16 = true by decide +kernel) q hq
    exact ⟨h.bytes p1, h.align p2⟩
  · exact h.file.jump _ ((show ∀ t < 2, (SegRun.segJtLabel t, SegRun.segJtTargets t) ∈ execImage.jumps by decide +kernel) t ht) j hj

/-- **The bytes that `segments::run` and its callees read, from the image.** -/
theorem ExecLoaded.segImage (h : ExecLoaded Z σ0 m0 tb off) : SegRunImage m0.dmem where
  jt k hp := h.jt hp
  wconsts := by
    refine ⟨h.bytes (by decide +kernel), h.align (by decide +kernel), h.bytes (by decide +kernel), h.align (by decide +kernel),
      ⟨fun c hc ↦ ?_, ?_, fun i hi ↦ ?_,
      fun t ht ↦ h.file.table t ((show ∀ t ∈ SegWalk.placeValueTables, t ∈ execImage.tables by decide +kernel) t ht)⟩, fun p hp ↦ ?_⟩
    · have key := (show ∀ c (hc : c < ProverAsm.Model.Execute.keccakCells.length),
        bytesIn execImage WalkMem.cellPartsLabel (16 * c) (leBytes 8 ProverAsm.Model.Execute.keccakCells[c].1) = true ∧
        bytesIn execImage WalkMem.cellPartsLabel (16 * c + 8) (leBytes 8 ProverAsm.Model.Execute.keccakCells[c].2) = true ∧
        ProverAsm.Model.Execute.keccakCells[c].1 < 256 ^ 8 ∧ ProverAsm.Model.Execute.keccakCells[c].2 < 256 ^ 8 by decide +kernel) c hc
      exact ⟨h.word key.2.2.1 key.1, h.word key.2.2.2 key.2.1⟩
    · exact h.bytes (l := ProverAsm.Statement.Keccak.rcLabel) (by decide +kernel)
    · exact h.word (by decide) ((show ∀ i < 3, bytesIn execImage WalkMem.zeroWordLabel (8 * i) (leBytes 8 0) = true by decide +kernel) i hi)
    · obtain ⟨p1, p2⟩ := (show ∀ p ∈ WalkMem.memLinkPools, bytesIn execImage p.1 0 p.2 = true ∧ aligned p.1 16 = true by
        decide +kernel) p hp
      exact ⟨h.bytes p1, h.align p2⟩
  lookups l hl := by
    obtain ⟨p1, p2⟩ := (show ∀ l ∈ Hints.lookupLabels, bytesIn execImage l 0 Field.Inv.spillBytes = true ∧ aligned l 16 = true by
      decide +kernel) l hl
    exact ⟨h.bytes p1, h.align p2⟩
  frob := ProverAsm.Commit.X64.Standard.frobeniusAt_of_bytes
    (h.file.table (ProverAsm.Statement.Commit.X64.frobeniusLabel, ProverAsm.Statement.Commit.X64.frobeniusBytes) (by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))).1
  vtable := ⟨h.slot (o := 32) (by decide +kernel), (cov_of (o := 32) (n := 8) (by decide +kernel)).noWrap h.link⟩
  constsOffTable :=
    { lookups := fun l hl ↦ h.offTable (cov_const _ (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)))
      frob := h.offTable (cov_label (by decide +kernel))
      vtable := h.offTable (cov_of (o := 32) (n := 8) (by decide +kernel))
      linked := h.tablePos }
  errBytes := h.errBytes
  runRo t ht := h.file.table t ((show ∀ t ∈ runRoData, t ∈ execImage.tables by decide +kernel) t ht)
  segRo := h.segRo
  groupPool := groups_apart (h.bytes (l := SegRun.Args.emptyGroupLabel) (bs := List.replicate 16 HashTable.ctrlEmpty) (by decide +kernel) 0 (by decide))
    (h.bytes (l := SegRun.Args.seedsPoolLabel) (bs := List.replicate 16 HashTable.ctrlDeleted) (by decide +kernel) 0 (by decide))
    (h.align (by decide +kernel)) (h.align (by decide +kernel)) (by decide)
  segPools :=
    { lookups := fun l hl ↦ by
        obtain ⟨p1, p2⟩ := (show ∀ l ∈ [SegWalk.overPoolLabel, SegWalk.linkPoolLabel], bytesIn execImage l 0 SegWalk.poolBytes = true ∧
          aligned l 16 = true by decide +kernel) l hl
        exact ⟨h.bytes p1, h.align p2⟩
      unwritten := h.bytes (by decide +kernel)
      cache := h.pools (by decide +kernel)
      cacheDisj := by
        refine ⟨fun r hr ↦ ?_, List.pairwise_pair.2 ?_⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
          exact (cov_label ((show ∀ p ∈ SegWalk.cachePools, covered execImage p.1 0 p.2.length = true by decide +kernel) p hp)).noWrap h.link
        have c := h.pools (ps := SegWalk.cachePools) (by decide +kernel)
        have c1 := c _ (List.mem_cons_self)
        have c2 := c _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact groups_apart (c1.1 0 (by decide)) (c2.1 0 (by decide)) c1.2 c2.2 (by decide)
      seg := h.pools (by decide +kernel) }

/-- **`SegConsts` from the image.** -/
theorem ExecLoaded.seg (h : ExecLoaded Z σ0 m0 tb off) : SegConsts Z σ0 m0 where
  mapped r hr := (h.place (cov_segImage r hr)).1
  noWrap r hr := (cov_segImage r hr).noWrap h.link
  off r hr := (h.place (cov_segImage r hr)).2
  got r hr := (cov_segImage r hr).got h.link
  image := h.segImage

/-- **The caller's `Vec<Lanes>` is none of the image's** (`hvi` of `seed_run`): the run may write it. -/
theorem ExecLoaded.vec (h : ExecLoaded Z σ0 m0 tb off) {V : ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {rt : Runtime} {S : Nat} {σ : RtState}
    {H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {p : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {seg : Bool}
    {m : MachineData} (hp : ExecuteOncePre V Z σ0 m0 PR rt S σ H x p bl seg m) : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions execImage.fixed q :=
  fun q hq hf ↦ h.off q hf (hp.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩))

end

end

#guard_axioms cov_segImage
#guard_axioms cov_plan
#guard_axioms ExecLoaded.segImage
#guard_axioms ExecLoaded.seg
#guard_axioms ExecLoaded.once
#guard_axioms ExecLoaded.loop
#guard_axioms ExecLoaded.errno
#guard_axioms ExecLoaded.vec

end ProverX64V3Clmul.Execute.ExecOnce
