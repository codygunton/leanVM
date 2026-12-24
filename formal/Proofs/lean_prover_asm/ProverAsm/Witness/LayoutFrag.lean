module

public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Witness.Commit
public import ProverAsm.Witness.LayoutBuild
public import ProverAsm.Bus.X64.LayoutTables.Kit
import Mathlib.Tactic.IntervalCases

/-!
# The witness build's fragments' preconditions hold

One memory `dmL` and one entry state per fragment of `ProverAsm.Contract.Layout.X64` on which all the fragment's
hypotheses on the entry state hold at once, at `prove_execution`'s location (`proveLayoutOfLoc`), its frame of
`2888` bytes:

- `layoutOfFrag_pre`: `LayoutOfFragPre` of a program of one instruction and a memory of one cell, every table
  empty.

The runtime is one whose invariant always holds, owning nothing, with no live block; no worker (the fragment does
not dispatch). The labels (`labelsF`) are `ProverAsm.Witness.Commit`'s (the runtime's GOT slots the 13 words from
`0`, `TOPOLOGY` at `0x2000`) but for what `layout_of` reads of the image (`LayoutOfImage`): its read-only tables
(`imgTabs`, `layoutOfRodata` without repeats) from `0x400000`, `0x100` apart; `E::ONE` and `E::GEN` at `0x480000`
and `0x480020`; `KECCAK_HEAD` at `0x481000` and `JUMP_COLUMNS` at `0x482000`, each name's address and length;
`offset_coords`' jump table at `0x4A0000`, each entry `-0x4A0000` (every arm's label is `0`); the tables' vtables from `0x490000`, `0x40` apart, each `56` zero bytes (every function's label is `0`). The memory is
the bytes of a list of apart regions (`storeAll`).
-/

@[expose] public section

namespace ProverAsm.Witness.LayoutFrag

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Bus ProverAsm.Statement.Build.X64
open ProverAsm.Statement (TablesAt TableAt TableDataAt BufAt tableAlign tableRegions vtableRegions stackOf)
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_of mapped_at noWrap_of
  regionsApart_of OffStackD rt w z gotSlots_at gotWords_of gotApart_at wordOf_at staticLay statics_in
  sharedApart_regions)
open ProverAsm.Witness.LayoutBuild (length_ws usz_ws wordAt_z)
open ProverAsm.Bus.X64.LayoutTables (ConstsAt RefTableAt strRefs E_toBytes_length)

set_option maxRecDepth 100000

/-! ## The labels -/

/-- What `layout_of` reads as bytes, each label once. -/
def imgTabs : List (Label × List UInt8) := layoutOfRodata.eraseDups

/-- The tables' vtables' labels. -/
def tableVtLabelsF : List Label :=
  [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel]

/-- `ProverAsm.Witness.Commit`'s labels, but for what `layout_of` reads of the image (see the module's
docstring). -/
@[irreducible] def labF (l : Label) : Int64 :=
    if l ∈ imgTabs.map (·.1) then Int64.ofNat (0x400000 + 0x100 * (imgTabs.map (·.1)).idxOf l)
    else if l ∈ tableVtLabelsF then Int64.ofNat (0x490000 + 0x40 * tableVtLabelsF.idxOf l)
    else if l = oneLabel then 0x480000
    else if l = genLabel then 0x480020
    else if l = keccakHeadLabel then 0x481000
    else if l = jumpColumnsLabel then 0x482000
    else if l = offsetCoordsJT then 0x4A0000
    else (ProverAsm.Witness.Commit.labels.label? l).getD 0

/-- The labels: `labF`, irreducible so that elaboration never evaluates it (the kernel's checks do). -/
instance (priority := high) labelsF : Kraken.Labels where
  label? l := some (labF l)

theorem gotAddr_F : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) := by
  decide +kernel

theorem gotLabel_F : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0 := by decide +kernel

theorem addr_topology : addrOf topologyLabel = (0x2000 : BitVec 64) := by decide +kernel
theorem addr_pool : addrOf poolLabel = (0x3000 : BitVec 64) := by decide +kernel
theorem addr_panic : addrOf globalPanicCountLabel = (0x6008 : BitVec 64) := by decide +kernel

/-- Every table of `layoutOfRodata` is one of `imgTabs`. -/
theorem imgTabs_all : ∀ t ∈ layoutOfRodata, t ∈ imgTabs := by decide +kernel

/-- Table `i` at `0x400000 + 0x100 i`, at most `0x100` bytes, aligned. -/
theorem tab_ok : ∀ i (h : i < imgTabs.length),
    (Kraken.label! imgTabs[i].1).toBitVec = BitVec.ofNat 64 (0x400000 + 0x100 * i) ∧ i < 0x800 ∧
      imgTabs[i].2.length ≤ 0x100 ∧ (0x400000 + 0x100 * i) % tableAlign imgTabs[i].1 = 0 := by
  decide +kernel

theorem tableVt_ok : ∀ v ∈ tableVtables, tableVtLabelsF.idxOf v.vtable < 5 ∧
    addrOf v.vtable = BitVec.ofNat 64 (0x490000 + 0x40 * tableVtLabelsF.idxOf v.vtable) ∧
    Kraken.label! v.countColumns = 0 := by
  decide +kernel

theorem vtSizes_ok : ∀ v ∈ tableVtableSizes, tableVtLabelsF.idxOf v.1 < 5 ∧
    addrOf v.1 = BitVec.ofNat 64 (0x490000 + 0x40 * tableVtLabelsF.idxOf v.1) ∧ v.2 = 56 := by
  decide +kernel

theorem addr_one : (Kraken.Labels.label! oneLabel).toBitVec = BitVec.ofNat 64 0x480000 := by decide +kernel
theorem addr_gen : (Kraken.Labels.label! genLabel).toBitVec = BitVec.ofNat 64 0x480020 := by decide +kernel
theorem addr_kh : addrOf keccakHeadLabel = BitVec.ofNat 64 0x481000 := by decide +kernel
theorem addr_jc : addrOf jumpColumnsLabel = BitVec.ofNat 64 0x482000 := by decide +kernel

/-- `offset_coords`' jump table at `0x4A0000`, its region 24 bytes. -/
theorem jtRegion_eq : offsetCoordsJTRegion = ((0x4A0000 : BitVec 64), 24) := by decide +kernel

/-- Every arm of `offset_coords`' jump table at `0`. -/
theorem arms_zero : ∀ l ∈ offsetCoordsArms, (Kraken.label! l).toBitVec = 0 := by decide +kernel

/-- The jump table's entries: each `-0x4A0000` as an `i32`, the arms' offset from the table. -/
def jtBytes : List UInt8 := (List.replicate 6 ([0, 0, 0xB6, 0xFF] : List UInt8)).flatten

/-- What `layout_of` reads of the image lies in `[0x400000, 0x500000)`. -/
theorem img_bound : ∀ r ∈ layoutOfImageRegions, 0x400000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x500000 := by
  decide +kernel

/-- A slice table's words: each slice's address, then its length. -/
def refWs (refs : List (Label × Nat)) : List Nat := refs.flatMap fun r ↦ [(addrOf r.1).toNat, r.2]

theorem length_refWs : ∀ refs : List (Label × Nat), (refWs refs).length = 2 * refs.length
  | [] => rfl
  | r :: refs => by
    simp only [refWs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    have := length_refWs refs
    simp only [refWs] at this
    omega

theorem refWs_get : ∀ (refs : List (Label × Nat)) (i : Nat) (hi : i < refs.length),
    (refWs refs)[2 * i]? = some (addrOf refs[i].1).toNat ∧ (refWs refs)[2 * i + 1]? = some refs[i].2
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | r :: refs, 0, _ => by simp [refWs]
  | r :: refs, i + 1, hi => by
    have h := refWs_get refs i (by simp at hi; omega)
    simp only [refWs, List.flatMap_cons] at h ⊢
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
    simpa using h

/-- The runtime owns nothing and has handed out no block. -/
def σL : RtState := ⟨fun _ ↦ False, []⟩

/-- No worker's scratch. -/
def scL : Scratches := ⟨fun _ ↦ 0, 0, fun _ ↦ (0, 0)⟩

/-- The pool's parameters `FragmentFrame` places the frame against: a pool at `0x30000000`, no worker, the
dispatcher's `WORKER_ID` at `0x6000`. -/
abbrev poolL : BitVec 64 := 0x30000000

/-- The pool's memory: the `Pool` alone (no worker). -/
theorem poolMemL_in {d : DataMem} {q : BitVec 64} (h : PoolMem poolL 0 0 d q) : InRegions [(poolL, 640)] q := by
  rcases h with h | h | ⟨j, hj, -⟩
  · exact ⟨_, List.mem_singleton_self _, h⟩
  · simp [InRange, workerBytes] at h
  · omega

/-- `prove_execution`'s frame (RSP `0` modulo `16`), the program, the execution, the result. -/
abbrev rspL : BitVec 64 := 0x100000
abbrev progL : BitVec 64 := 0x200000
abbrev execL : BitVec 64 := 0x210000
abbrev resL : BitVec 64 := 0x220000

/-- The regions: the runtime's 13 GOT slots, each holding `0`; the frame, `exec`'s address at `192`; the program,
its instructions' count `1` at `16`; the execution, its memory's length `1` at `24` and every table empty; the
result. -/
def entsLit : List Ent := [
  (0, 104, z 104),
  (rspL, 2888, z 192 ++ w execL.toNat ++ z 2688),
  (progL, 24, z 16 ++ w 1),
  (execL, 296, z 24 ++ w 1 ++ z 264),
  (resL, 16, z 16),
  (0x480000, 24, (ProverAsm.Model.Layout.Verifier.eNew 1 0 0).toBytes),
  (0x480020, 24, ProverAsm.Model.Layout.Verifier.eGen.toBytes),
  (0x481000, 16 * keccakHeadNames.length, (refWs (strRefs keccakHeadNames)).flatMap w),
  (0x482000, 16 * jumpColumnNames.length, (refWs (strRefs jumpColumnNames)).flatMap w),
  (0x4A0000, 24, jtBytes)]

/-- The regions: `entsLit`, the tables' vtables, the read-only tables. -/
def entsL : List Ent := entsLit ++
  (List.range 5).map (fun j ↦ (BitVec.ofNat 64 (0x490000 + 0x40 * j), 56, z 56)) ++
  (List.range imgTabs.length).map fun i ↦
    (BitVec.ofNat 64 (0x400000 + 0x100 * i), (imgTabs.getD i default).2.length, (imgTabs.getD i default).2)

theorem layOkL : LayOk (entsL.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem entsL_len : ∀ e ∈ entsL, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory; irreducible so that elaboration never evaluates it (`holdIn` states what it holds). -/
@[irreducible] def dmL : DataMem := storeAll {} entsL

theorem holdIn {e : Ent} (he : e ∈ entsL) : HoldsAt dmL e.1 e.2.2 := by
  unfold dmL; exact holdsAt_storeAll entsL {} entsL_len layOkL e he

theorem holdL (i : Nat) (h : i < entsLit.length) : HoldsAt dmL entsLit[i].1 entsLit[i].2.2 :=
  holdIn (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem h)))

theorem tabHold (i : Nat) (hi : i < imgTabs.length) :
    HoldsAt dmL (BitVec.ofNat 64 (0x400000 + 0x100 * i)) imgTabs[i].2 := by
  have h : HoldsAt dmL (BitVec.ofNat 64 (0x400000 + 0x100 * i)) (imgTabs.getD i default).2 :=
    holdIn (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  have hg : imgTabs.getD i default = imgTabs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  rwa [hg] at h

theorem vtHold (j : Nat) (hj : j < 5) : HoldsAt dmL (BitVec.ofNat 64 (0x490000 + 0x40 * j)) (z 56) :=
  holdIn (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))

/-- The entry state of the `layout_of` fragment: `program` in RSI, the result in R14. -/
def sL : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspL, rsi := UInt64.ofBitVec progL, r14 := UInt64.ofBitVec resL },
    dmem := dmL }

theorem rsp_sL : rspOf sL = rspL := rfl

theorem execAt_sL : execAt sL = execL := by
  have h : wordOf dmL (rspL + BitVec.ofNat 64 192) 8 = _ := wordOf_at (holdL 1 (by decide)) 192 8 (by decide)
  simp only [execAt, frameWord, off, rsp_sL]
  rw [show sL.dmem = dmL from rfl, h]
  decide

theorem gotSlotsL : GotSlots σL dmL :=
  gotSlots_at (g := 0) (v := 0) gotAddr_F gotLabel_F
    (gotWords_of (holdL 0 (by decide) : HoldsAt dmL (BitVec.ofNat 64 0) (z 104)) (by decide) (by decide))
    (by decide) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)

/-- `Regions` of regions off the stack, pairwise apart, above the GOT. -/
theorem regionsF (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat))
    (h1 : ∀ r ∈ rs, OffStackD m S r.1 r.2)
    (h2 : rs.Pairwise fun r r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)
    (h3 : ∀ r ∈ rs, 104 ≤ r.1.toNat) :
    Regions σL m S rs :=
  ⟨fun r hr ↦ ⟨h1 r hr, fun _ _ h ↦ h, gotApart_at gotAddr_F (h1 r hr).1 (by decide) (Or.inl (h3 r hr))⟩, h2⟩

/-! ## What `layout_of` reads of the image -/

theorem toNat_img {i : Nat} (hi : i < 0x800) : (BitVec.ofNat 64 (0x400000 + 0x100 * i)).toNat = 0x400000 + 0x100 * i := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A slice table at `a`, of the names `names`, held at `a`. -/
theorem refTableL {l : Label} {names : List (Label × List UInt8)} {A : Nat} (ha : addrOf l = BitVec.ofNat 64 A)
    (hA : A + 16 * names.length ≤ 0x500000) (hA0 : 0x400000 ≤ A) (hA8 : A % 8 = 0)
    (hh : HoldsAt dmL (BitVec.ofNat 64 A) ((refWs (strRefs names)).flatMap w))
    (hlen : ∀ r ∈ strRefs names, r.2 < 2 ^ 64) :
    RefTableAt σL 0 l (strRefs names) sL := by
  have hn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hl : ((refWs (strRefs names)).flatMap w).length = 16 * (strRefs names).length := by
    rw [length_ws, length_refWs]; omega
  have hsl : (strRefs names).length = names.length := by simp [strRefs]
  show RefTableAt σL 0 l (strRefs names) sL
  unfold RefTableAt
  rw [show (Kraken.label! l).toBitVec = addrOf l from rfl, ha]
  refine ⟨⟨mapped_of hh _ (by rw [hl]), ?_, ?_⟩, by rw [hn]; exact hA8, fun _ _ h ↦ h, fun i hi ↦ ?_⟩
  · unfold NoWrap; rw [hn, hsl]; omega
  · unfold Apart stackOf; rw [hn, rsp_sL, hsl]
    have h0 : (rspL - BitVec.ofNat 64 0).toNat = 0x100000 := by decide
    rw [h0]; omega
  · obtain ⟨g1, g2⟩ := refWs_get (strRefs names) i hi
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 g1
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 g2
    have hlt := (addrOf (strRefs names)[i].1).isLt
    have hr2 : (strRefs names)[i].2 < 2 ^ 64 := hlen _ (List.getElem_mem hi)
    exact ⟨usz_ws hh (2 * i) _ h1 (by rw [show 8 * (2 * i) = 16 * i by omega]) e1 hlt,
      usz_ws hh (2 * i + 1) _ h2 (by rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega]) e2 hr2⟩

/-- The regions `layout_of`'s call reads and writes, the result and the words read, at `sL`. -/
theorem regionsL_eq : [(proveLayoutOfLoc.layout sL, 208), (proveLayoutOfLoc.rowsArg sL, 48),
      (proveLayoutOfLoc.result sL, 16)] ++ proveLayoutOfLoc.reads sL =
    [(0x100980, 208), (0x1001E0, 48), (0x220000, 16), (0x200010, 8), (0x210018, 224)] := by
  simp only [proveLayoutOfLoc, execReads, execAt_sL, frameAt, off, rsp_sL]
  decide

theorem frameL_eq : proveLayoutOfLoc.frame sL = [(0x100000, 144), (0x100098, 40), (0x1000C8, 2688)] := by
  simp only [proveLayoutOfLoc, frameAt, off, rsp_sL]
  decide

/-- **What `layout_of` reads of the image** at `sL`, apart from the `Layout`'s and the row counts' slots. -/
theorem imageL : LayoutOfImage σL 0 [(proveLayoutOfLoc.layout sL, 208), (proveLayoutOfLoc.rowsArg sL, 48)] sL := by
  have hlay : proveLayoutOfLoc.layout sL = 0x100980 := by
    simp only [proveLayoutOfLoc, frameAt, off, rsp_sL]; decide
  have hrows : proveLayoutOfLoc.rowsArg sL = 0x1001E0 := by
    simp only [proveLayoutOfLoc, frameAt, off, rsp_sL]; decide
  rw [hlay, hrows]
  refine ⟨fun t ht ↦ ?_, fun _ _ _ _ h ↦ h, fun c hc ↦ ?_, ?_, ?_, fun v hv ↦ ?_, ?_, fun v hv ↦ ?_⟩
  · -- a table: at `0x400000 + 0x100 i`
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (imgTabs_all t ht)
    obtain ⟨ha, hi8, hlen, hal⟩ := tab_ok i hi
    have hh := tabHold i hi
    have hn := toNat_img hi8
    rw [TableAt, TableDataAt, BufAt, show sL.dmem = dmL from rfl, ha]
    refine ⟨⟨hh, by rw [hn]; exact hal⟩, mapped_of hh _ (le_refl _), ?_, ?_⟩
    · unfold NoWrap; rw [hn]; omega
    · unfold Apart stackOf; rw [hn, rsp_sL]
      have : (rspL - BitVec.ofNat 64 0).toNat = 0x100000 := by decide
      rw [this]; omega
  · -- `E::ONE` and `E::GEN`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have e1 : (0x100980 : BitVec 64).toNat = 0x100980 := rfl
    have e2 : (0x1001E0 : BitVec 64).toNat = 0x1001E0 := rfl
    have hb : ∀ (l : Label) (x : E) (A : Nat), (Kraken.Labels.label! l).toBitVec = BitVec.ofNat 64 A →
        A + 24 ≤ 0x500000 → 0x400000 ≤ A → HoldsAt dmL (BitVec.ofNat 64 A) x.toBytes →
        let a := (Kraken.Labels.label! l).toBitVec
        EsAt sL.dmem a [x] ∧ OffStack sL 0 a 24 ∧
          (∀ r ∈ [((0x100980 : BitVec 64), 208), ((0x1001E0 : BitVec 64), 48)], Apart a 24 r.1 r.2) ∧
          ∀ i < 24, ¬ σL.own (off a i) := by
      intro l x A ha h1 h2 hh
      simp only
      rw [ha]
      have hn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by unfold NoWrap; simp only [List.length_singleton]; rw [hn]; omega,
        by show BytesAt dmL _ _; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact fun i hi => hh i hi⟩, ⟨by unfold NoWrap; rw [hn]; omega, ?_⟩, fun r hr ↦ ?_, fun _ _ h ↦ h⟩
      · unfold Apart; rw [hn, rsp_sL]
        have : (rspL - BitVec.ofNat 64 0).toNat = 0x100000 := by decide
        rw [this]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (unfold Apart; rw [hn]; simp only [e1, e2]; omega)
    rcases hc with rfl | rfl
    · exact hb oneLabel (ProverAsm.Model.Layout.Verifier.eNew 1 0 0) 0x480000 addr_one (by decide) (by decide) (holdL 5 (by decide))
    · exact hb genLabel ProverAsm.Model.Layout.Verifier.eGen 0x480020 addr_gen (by decide) (by decide) (holdL 6 (by decide))
  · exact refTableL addr_kh (by decide) (by decide) (by decide) (holdL 7 (by decide)) (by decide +kernel)
  · exact refTableL addr_jc (by decide) (by decide) (by decide) (holdL 8 (by decide)) (by decide +kernel)
  · -- a vtable's `count_columns` slot: `0`, every function's label
    obtain ⟨hj, ha, hc⟩ := tableVt_ok v hv
    rw [ha, hc]
    have hw : WordAt dmL (BitVec.ofNat 64 (0x490000 + 0x40 * tableVtLabelsF.idxOf v.vtable) +
        BitVec.ofNat 64 tableCountColumns) 8 0 := wordAt_z (vtHold _ hj) tableCountColumns 8 (by decide) rfl
    refine ⟨by rw [Int64.toBitVec_zero, BitVec.toNat_zero]; exact hw, ?_⟩
    unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show tableCountColumns = 32 from rfl]
    omega
  · -- `offset_coords`' jump table: each entry `-0x4A0000`, every arm at `0`
    have hh : HoldsAt dmL (0x4A0000 : BitVec 64) jtBytes := holdL 9 (by decide)
    unfold OffsetCoordsJTAt
    rw [jtRegion_eq]
    refine ⟨fun j hj ↦ ⟨0xFFB60000#32, ?_, ?_⟩, ⟨noWrap_of (by decide), ?_⟩, fun r hr ↦ ?_, fun _ _ h ↦ h⟩
    · have hj6 : j < 6 := by simpa [offsetCoordsArms] using hj
      have ha : addrOf offsetCoordsJT = (0x4A0000 : BitVec 64) := congrArg Prod.fst jtRegion_eq
      rw [ha]
      refine ⟨mapped_at hh (4 * j) 4 (by simp [jtBytes]; omega), ?_⟩
      rw [show sL.dmem = dmL from rfl, wordOf_at hh (4 * j) 4 (by simp [jtBytes]; omega)]
      interval_cases j <;> decide
    · have ha : addrOf offsetCoordsJT = (0x4A0000 : BitVec 64) := congrArg Prod.fst jtRegion_eq
      rw [ha, arms_zero _ (List.getElem_mem hj)]
      decide
    · unfold Apart; rw [rsp_sL]
      have : (rspL - BitVec.ofNat 64 0).toNat = 0x100000 := by decide
      rw [this]; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold Apart; decide)
  · -- a vtable: data memory, off the stack, none of the runtime's
    obtain ⟨hj, ha, h56⟩ := vtSizes_ok v hv
    rw [ha, h56]
    have hn : (BitVec.ofNat 64 (0x490000 + 0x40 * tableVtLabelsF.idxOf v.1)).toNat =
        0x490000 + 0x40 * tableVtLabelsF.idxOf v.1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨mapped_of (vtHold _ hj) 56 (by simp), ⟨by unfold NoWrap; rw [hn]; omega, ?_⟩, fun _ _ h ↦ h⟩
    unfold Apart; rw [hn, rsp_sL]
    have : (rspL - BitVec.ofNat 64 0).toNat = 0x100000 := by decide
    rw [this]; omega

/-- What `layout_of` reads of the image is apart from the frame and its callees' return slot. -/
theorem imageApartL : RegionsApart layoutOfImageRegions [(rspOf sL - BitVec.ofNat 64 8, 2888 + 8)] := by
  rintro p ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
  obtain ⟨hlo, hhi⟩ := img_bound r hr
  simp only [List.mem_singleton] at hr'
  subst hr'
  rw [rsp_sL] at h2
  have hw : r.1.toNat + r.2 ≤ 2 ^ 64 := by omega
  have := ProverAsm.Witness.LayoutBuild.inRange_bound rfl h1 hw
  have := ProverAsm.Witness.LayoutBuild.inRange_bound (A := 0x0FFFF8) (by decide) h2 (by decide)
  omega

/-- **The `layout_of` fragment's preconditions hold** at `prove_execution`'s location. -/
theorem layoutOfFrag_pre : LayoutOfFragPre rt 0 σL poolL 0 0x6000 0 scL proveLayoutOfLoc sL := by
  have hm : Mapped dmL rspL 2888 := mapped_of (holdL 1 (by decide)) 2888 (by decide)
  have h3 : HoldsAt dmL execL (z 24 ++ w 1 ++ z 264) := holdL 3 (by decide)
  refine ⟨rfl, by decide, ⟨by decide, noWrap_of (by decide), hm, fun i hi ↦ ⟨fun h ↦ h, ?_⟩, ?_,
    gotApart_at gotAddr_F (by decide) (by decide) (Or.inl (by decide)),
    fun _ hr ↦ by simp [Scratches.regions] at hr, fun _ h ↦ absurd h List.not_mem_nil⟩,
    ⟨⟨Nat.zero_le _, by decide, by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact mapped_of (holdL 1 (by decide)) 8
        (by decide)⟩, trivial, ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil,
        fun _ h ↦ absurd h List.not_mem_nil⟩, fun _ _ h ↦ h, gotSlotsL,
      gotApart_at gotAddr_F (by decide) (by decide) (Or.inl (by decide))⟩, ?_, mapped_of (holdL 4 (by decide)) 16 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr, -⟩; simp [Scratches.regions] at hr
  · rw [frameL_eq, show proveLayoutOfLoc.result sL = 0x220000 from rfl]
    exact sharedApart_regions [(poolL, 640)] staticLay (fun _ ↦ poolMemL_in)
      (fun _ ↦ statics_in addr_topology addr_pool addr_panic)
      (by rw [addr_topology]; exact noWrap_of (by decide)) (by rw [addr_pool]; exact noWrap_of (by decide))
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (fun _ _ h ↦ h) gotAddr_F (by decide) (by decide)
  · intro r hr
    simp only [proveLayoutOfLoc, execReads, execAt_sL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact mapped_at (holdL 2 (by decide)) 16 8 (by decide)
    · exact mapped_at h3 24 224 (by decide)
  · rw [regionsL_eq]
    exact regionsF sL 0 _ (by decide) (by decide) (by decide)
  · rw [show proveLayoutOfLoc.result sL = 0x220000 from rfl, rsp_sL]
    have := congrArg List.tail (congrArg List.tail (congrArg List.tail regionsL_eq))
    simp only [List.cons_append, List.tail_cons, List.nil_append] at this
    rw [this]
    exact regionsApart_of _ _ (by decide)
  · show (wordOf dmL (off progL 16) 8).log2 ≤ 32
    have hp2 : HoldsAt dmL progL (z 16 ++ w 1) := holdL 2 (by decide)
    rw [wordOf_at hp2 16 8 (by decide)]
    decide
  · show (wordOf dmL (off (execAt sL) 24) 8).log2 ≤ 32
    rw [execAt_sL, wordOf_at h3 24 8 (by decide)]
    decide
  · refine ⟨fun i hi ↦ ?_, ?_, ?_, imageL, imageApartL⟩
    rotate_left
    · have hv : proveLayoutOfLoc.progLen sL = 1 := by
        show wordOf dmL (off progL 16) 8 = 1
        have hp2 : HoldsAt dmL progL (z 16 ++ w 1) := holdL 2 (by decide)
        rw [wordOf_at hp2 16 8 (by decide)]
        decide
      rw [hv]; rfl
    · have hv : proveLayoutOfLoc.memLen sL = 1 := by
        show wordOf dmL (off (execAt sL) 24) 8 = 1
        rw [execAt_sL, wordOf_at h3 24 8 (by decide)]
        decide
      rw [hv]; rfl
    simp only [proveLayoutOfLoc, Vector.getElem_ofFn]
    show wordOf dmL (off (execAt sL) (80 + 32 * i)) 8 ≤ 2 ^ 30
    rw [execAt_sL]
    interval_cases i <;> (rw [wordOf_at h3 _ 8 (by decide)]; decide)

end ProverAsm.Witness.LayoutFrag

end
