module

public import Bridge.ProverAsm.StatementX64.Prove
public import ProverX64V3Clmul.Execute.ExecOnce.EntryImage
public import ProverX64V3Clmul.Execute.ExecOnce.EntryJumpTables
public import ProverX64V3Clmul.Execute.ExecOnce.EntryPools

/-!
# `execute_once`'s statics at the entries, from the loaded image

`ExecOnceStatics` at an entry's state, for the entry's whole stack and any objects inside the call's objects,
from the end statements' premises (`ProveCorrectOn` and `ExecuteCorrectOn`: `ImageData`, and `EntryPre` with
`EntryImg`). Everything here holds for both entries: `unit` is `1` for `leanvm_prover_prove`, `8` for
`leanvm_prover_execute`. `ExecOnceStatics.frame` then carries it to `execute_once`'s call.

- `execOnceRo_of_entry`: `execute_once`'s own part (`ExecOnceRo`), the "given twice" template's, the key
  `DBG_PROF`'s and `.LCPI475_0`'s bytes and their places, with no further premise;
- `execOnceStatics_of_entry`: the whole, from the image, `EntryRoOpen` and `ErrnoSlotAt`, the facts the image's
  premises do not give;
- `execOnceStatics_of_entryPre`: both, from `EntryPre`.

## What the image's premises do not give (`EntryRoOpen`)

Each field is a fact about the linked layout or the loader. None follows from `ImageData` and `EntryImg` as
stated, and none is a change of the trusted statement:

- `near`: `ImageData`'s `.rel32` word is the offset truncated to 32 bits, and no premise bounds the distance
  of the code from the jump tables. `RelroNear` holds on every accepted layout below `2^31`
  (`relroNear_of_layout`, `EntryLink.lean`);
- `tlsWord`: `IN_TASK`'s `tls_index`'s offset word is the loader's, not part of `ImageData`: `LoaderTls`'s first
  clause with `AllPlaced`, once the end statements take `LoaderTls`;
- `tlsStatics`: `ImageSectionsApart` does not name the `tls_index` words. On a linked ELF the linker has removed
  them, so DecoderExt piece 5 (lane A), which gives them an address in the model (the phantom windows), owes it;
- `statics`: no premise places a static off the address `0`, which `TABLE`'s closure needs
  (`ConstsOffTable.linked`). Producer: the end premise `LinkedPlaces.statics`, the same clause (LinkedPlaces-1r4),
  which the checker's `x64DataAlignCheck` gives on a linked file.

`ErrnoSlotAt` is open too: `__errno_location`'s GOT slot, which `Once::call` loads, mapped, not wrapping around,
off the entry's stack and `TABLE`. Its label and its word are the loader's (`OnceErrnoSlot.of_loader`); its place
off the stack is none of the premises'. Owner: EntryFacts (`SLOTS-END`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-! ## The open facts -/

/-- The labels whose 16 bytes the code reads by `vmovdqa`. -/
def roAlign16 : List Label :=
  [".LCPI484_0", ".LCPI484_1", ".LCPI480_0", ".LCPI498_0", ".LCPI540_0", ".LCPI546_0", ".LCPI551_0",
    ".LCPI747_0", ".LCPI520_0", ".LCPI502_0", ".LCPI502_1", ".LCPI502_2", ".LCPI276_0",
    ".Lanon.607ba1a7bd7acfc380732952602b524f.14", ".LCPI475_0", ".LCPI557_0", ".LCPI273_0"]

/-- The image aligns them to 16 (`tableAlign`). -/
theorem roAlign16_table : ∀ l ∈ roAlign16, ProverAsm.Statement.tableAlign l = 16 := by
  decide +kernel

theorem align16 [Kraken.Labels] {d : DataMem} {t : Label × List UInt8}
    (h : ProverAsm.Statement.TableDataAt d t) (hl : t.1 ∈ roAlign16) : (addrOf t.1).toNat % 16 = 0 := by
  have h2 := h.2
  rwa [roAlign16_table _ hl] at h2

/-- **The `tls_index` words are apart from the statics**: a fact about the model's labels
(`ImageSectionsApart` states the read-only and relocated tables' only).

OPEN, owner: lane A, DecoderExt piece 5, which gives these labels their addresses on a linked host. A
proof-side obligation only: no entry or end statement takes it, and a host that does not place the labels does
not discharge it. -/
def TlsOffStatics [Kraken.Labels] : Prop :=
  ∀ l ∈ tlsIndexSyms, ∀ r ∈ relroRegions proverData, Apart (addrOf l) 16 r.1 r.2

/-- **The facts about the image that the end statements' premises do not give** (the module's docstring says
what gives each): the relative words near their tables, `IN_TASK`'s `tls_index`'s offset word, the
`tls_index`es' place against the statics, and the statics off the address `0`. -/
structure EntryRoOpen [Kraken.Labels] (d : DataMem) : Prop where
  near : RelroNear
  tlsWord : WordAt d (addrOf inTaskTlsld + 8#64) 8 0
  tlsStatics : TlsOffStatics
  statics : ∀ t ∈ proverData, 0 < (Kraken.label! t.1).toBitVec.toNat

private theorem lookups_align : ∀ l ∈ lookupLabels, l ∈ roAlign16 := by
  decide +kernel

private theorem argsConsts_align : ∀ t ∈ SegRun.Args.argsConsts, t.1 ∈ roAlign16 := by
  decide +kernel

private theorem insertPool_align : insertPoolLabel ∈ roAlign16 := by
  decide +kernel

private theorem planPools_align : ∀ p ∈ planPools, p.1 ∈ roAlign16 := by
  decide +kernel

private theorem emptyGroup_align : SegRun.Args.emptyGroupLabel ∈ roAlign16 := by
  decide +kernel

private theorem lcpi_align : lcpi0Label ∈ roAlign16 ∧ lcpi1Label ∈ roAlign16 := by
  decide +kernel

/-! ## The regions -/

section Regions

variable [Kraken.Labels]

theorem jt_ro : ∀ t < 3, InRo (addrOf (jtLabel t), 4 * jtSize t)
  | 0, h => inRo_relro (N := 64) (memJt_relro 0 h) rfl (by decide) (by decide)
  | 1, h => inRo_relro (N := 16) (memJt_relro 1 h) rfl (by decide) (by decide)
  | 2, h => inRo_relro (N := 24) (memJt_relro 2 h) rfl (by decide) (by decide)
  | _ + 3, h => absurd h (by omega)

theorem lookup_ro {l : Label} (hl : l ∈ lookupLabels) : InRo (addrOf l, 16) :=
  inRo_table (lookup_mem hl) rfl (by decide)

theorem frob_ro : InRo (addrOf Field.Inv.frobLabel, 6144) :=
  inRo_table frob_mem ProverAsm.Contract.Commit.Standard.length_frobeniusBytes (by decide)

theorem tableVt_ro : InRo (addrOf vtableLabel + 32#64, 8) := by
  obtain ⟨once, h⟩ := tableVt_relro
  exact inRo_relroAt (N := 40) h rfl (by decide) (by decide)

theorem fixupsJT_ro : InRo (addrOf fixupsJT, 24) :=
  inRo_relro (N := 24) fixupsJT_relro rfl (by decide) (by decide)

theorem roData_ro {r : Region} (hr : r ∈ roData) : InRo r := by
  unfold roData at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact jt_ro t (List.mem_range.mp ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact inRo_table hintNames_mem rfl (by decide)
      · obtain ⟨items, h, hn⟩ := hintNamesRel_relro
        exact inRo_relro h hn (by decide) (by decide)
      · exact inRo_table lcpi0_mem rfl (by decide)
      · exact inRo_table lcpi1_mem rfl (by decide)
      · exact inRo_table (memLinkPool_mem List.mem_cons_self) rfl (by decide)
      · exact inRo_table (memLinkPool_mem (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (by decide)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    unfold keccakRoLabels at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [keccakOwnRoLabels, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact inRo_table cellParts_mem keccakCellBytes_length (by decide)
      · exact inRo_table rc_mem rcBytes_length (by decide)
      · exact inRo_table zeroWord_mem List.length_replicate (by decide)
    · unfold placeValueRoLabels at hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      exact inRo_table (placeValue_mem ht).1 rfl (placeValue_mem ht).2

theorem constRegs_ro {r : Region} (hr : r ∈ constRegs) : InRo r := by
  unfold constRegs at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact lookup_ro hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact frob_ro
    · exact tableVt_ro

theorem errConstRegions_ro {r : Region} (hr : r ∈ errConstRegions) : InRo r := by
  unfold errConstRegions at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  rcases errConst_cases ht with h | rfl
  · exact inRo_table h.1 rfl h.2
  · rw [strWriteVtBytes_length]
    exact inRo_relro (N := 48) strWriteVt_relro rfl (by decide) (by decide)

theorem runRoData_ro {r : Region} (hr : r ∈ ProverAsm.Statement.tableRegions runRoData) : InRo r := by
  unfold ProverAsm.Statement.tableRegions at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact inRo_table (runRoData_mem ht).1 rfl (runRoData_mem ht).2

theorem argsConst_ro {t : Label × List UInt8} (ht : t ∈ SegRun.Args.argsConsts) :
    InRo (addrOf t.1, 16) :=
  inRo_table (argsConst_mem ht).1 (argsConst_mem ht).2 (by decide)

theorem segRunRo_cases {r : Region} (hr : r ∈ segRunRoRegions) :
    InRo r ∨ r = (addrOf inTaskTlsld, 16) := by
  unfold segRunRoRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (vt_ro segWorkerVt_relro)
    · exact .inl (inRo_relro (N := 32) emptyTable_relro rfl (by decide) (by decide))
    · exact .inl (inRo_table ownLow_mem rfl (by decide))
    · exact .inl (vtCall_ro fixVt_relro)
    · exact .inl (vtCall_ro cntVt_relro)
    · exact .inl fixupsJT_ro
    · exact .inl (inRo_relJt (segJt_relro 0 (by decide)) (by decide +kernel))
    · exact .inl (inRo_relJt (segJt_relro 1 (by decide)) (by decide +kernel))
  · rcases List.mem_append.mp hr with hr | hr
    · unfold appendRoRegions at hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        exact .inl (vtCall_ro (appendVts_relro hv))
      · exact .inr (List.mem_singleton.mp hr)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact .inl (argsConst_ro ht)

/-- The segment workers' pools (`SegRun.walkConsts` holds them). -/
theorem segPool_ro {r : Region} (hr : r ∈ SegWalk.segPoolRegions) : InRo r := by
  unfold SegWalk.segPoolRegions SegWalk.poolRegions HashTable.poolRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · have h := segPool_mem (List.mem_append_left _ List.mem_cons_self)
        exact inRo_table h.1 h.2 (by decide)
      · have h := segPool_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact inRo_table h.1 h.2 (by decide)
      · exact inRo_table unwritten_mem List.length_replicate (by decide)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have h := segPool_mem (List.mem_append_right _ (List.mem_append_left _ ht))
      exact inRo_table h.1 rfl (by rw [h.2]; decide)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have h := segPool_mem (List.mem_append_right _ (List.mem_append_right _ ht))
    exact inRo_table h.1 rfl (by rw [h.2]; decide)

/-- **Each region of `segRunImageRegions`** lies in a read-only or relocated table of the image, or is
`IN_TASK`'s `tls_index`. -/
theorem segRunImage_cases {r : Region} (hr : r ∈ segRunImageRegions) :
    InRo r ∨ r = (addrOf inTaskTlsld, 16) := by
  unfold segRunImageRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inl (roData_ro hr)
        · exact .inl (constRegs_ro hr)
      · exact .inl (errConstRegions_ro hr)
    · exact .inl (runRoData_ro hr)
  · rcases List.mem_append.mp hr with hr | hr
    · exact segRunRo_cases hr
    · exact .inl (segPool_ro hr)

/-- Each region of `execute_once`'s own read-only data is a table of the image. -/
theorem execOnceRo_ro {r : Region} (hr : r ∈ execOnceRoRegions) : InRo r := by
  simp only [execOnceRoRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact inRo_table twiceTemplate_mem rfl (by decide +kernel)
  · exact inRo_table dbgProfKey_mem rfl (by decide)
  · exact inRo_table insertPool_mem rfl (by decide)
  · exact inRo_table (planPools_mem _ List.mem_cons_self) rfl (by decide)
  · exact inRo_table (planPools_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (by decide)

end Regions

/-- No byte of regions placed (`ImgPlace`) is the runtime's. -/
theorem notOwned_of_place [Kraken.Labels] {σ : RtState} {d : DataMem} {stk : Region}
    {objs rs : List Region} (h : ∀ r ∈ rs, ImgPlace σ d stk objs r) : NotOwned σ rs := by
  rintro p ⟨r, hr, hin⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
  exact (h r hr).own i hi

/-! ## The contents -/

section Contents

variable {σ : RtState} {d : DataMem} {stk : Region} {objs : List Region}

/-- A placed `dyn Fn` vtable: its `call` word, and its bytes not wrapping. -/
private theorem vt_placed [Kraken.Labels] (hW : ∀ t ∈ proverRelro, RelroAt d t)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) {l once call : Label}
    (h : (l, vtItems once call) ∈ proverRelro) :
    WordAt d (addrOf l + BitVec.ofNat 64 vtableCall) 8 (addrOf call).toNat ∧
      NoWrap (addrOf l) (vtableCall + 8) :=
  ⟨vt_call (hW _ h), (hplace (vt_ro h)).noWrap⟩

/-- `finish`'s read-only objects. -/
private theorem finishRo_of_image [Kraken.Labels] (hW : ∀ t ∈ proverRelro, RelroAt d t) (hN : RelroNear)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) : FinishRoAt d := by
  have hf := vt_placed hW hplace fixVt_relro
  have hc := vt_placed hW hplace cntVt_relro
  exact ⟨hf.1, hf.2, hc.1, hc.2, fixupsJT_of_image hW (hN.jt fixupsJT_relro), (hplace fixupsJT_ro).noWrap⟩

/-- `RowSet::append`'s read-only objects. -/
private theorem appendRo_of_image [Kraken.Labels] (hW : ∀ t ∈ proverRelro, RelroAt d t)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r)
    (htls : ImgPlace σ d stk objs (addrOf inTaskTlsld, 16))
    (hw : WordAt d (addrOf inTaskTlsld + 8#64) 8 0) : AppendRoAt d :=
  ⟨fun _ hv ↦ vt_placed hW hplace (appendVts_relro hv), htls.noWrap, hw⟩

/-- `walk::<Mem>`'s constants. -/
private theorem walkConsts_of_image [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) : WalkConsts d := by
  have h0 := hR _ lcpi0_mem
  have h1 := hR _ lcpi1_mem
  exact ⟨h1.1, align16 h1 lcpi_align.2, h0.1, align16 h0 lcpi_align.1, keccakConsts_of_image hR,
    memLinkPools_of_image hR⟩

/-- The hints' callees' lookups. -/
private theorem lookups_of_image [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) :
    ∀ l ∈ lookupLabels, BytesAt d (addrOf l) Field.Inv.spillBytes ∧ (addrOf l).toNat % 16 = 0 := by
  intro l hl
  have h := hR _ (lookup_mem hl)
  exact ⟨h.1, align16 h (lookups_align l hl)⟩

/-- `Prediction::args`' and the worker's constants. -/
private theorem argsConsts_of_image [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) :
    ∀ q ∈ SegRun.Args.argsConsts, BytesAt d (addrOf q.1) q.2 ∧ (addrOf q.1).toNat % 16 = 0 := by
  intro q hq
  have h := hR _ (argsConst_mem hq).1
  exact ⟨h.1, align16 h (argsConsts_align q hq)⟩

/-- `TABLE`'s closure's vtable. -/
private theorem tableVt_of_image [Kraken.Labels] (hW : ∀ t ∈ proverRelro, RelroAt d t)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) : VtableAt d := by
  obtain ⟨once, h⟩ := tableVt_relro
  exact ⟨relro_sym (k := 2) (hW _ h) rfl rfl, (hplace tableVt_ro).noWrap⟩

/-- A label's word, by its bytes (`labelBytes`). -/
private theorem labelBytes_at [Kraken.Labels] {a : BitVec 64} {l : Label} (h : WordAt d a 8 (addrOf l).toNat) :
    BytesAt d a (labelBytes l) := by
  intro i hi
  have hi8 : i < 8 := by simpa [labelBytes] using hi
  simp only [labelBytes, List.getElem_map, List.getElem_range]
  exact ProverAsm.Runtime.WordAt.byte h hi8

private theorem bytes_append {a : BitVec 64} {xs ys : List UInt8} (h₁ : BytesAt d a xs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hx : j < xs.length
  · rw [List.getElem_append_left hx]
    exact h₁ j hx
  · have h := h₂ (j - xs.length) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hx)] at h
    rw [List.getElem_append_right (Nat.le_of_not_lt hx)]
    exact h

/-- The first 32 bytes of `String`'s `fmt::Write` table: two label words and the 16 bytes between them. -/
private theorem strWriteVt_of_image [Kraken.Labels] (hW : ∀ t ∈ proverRelro, RelroAt d t) :
    BytesAt d (addrOf strWriteVtLabel) strWriteVtBytes := by
  have h := hW _ strWriteVt_relro
  have h0 := labelBytes_at (relro_sym (k := 0) (o := 0) h rfl rfl)
  have h1 := relro_bytes (k := 1) (o := 8) h rfl rfl
  have h2 := labelBytes_at (relro_sym (k := 2) (o := 24) h rfl rfl)
  rw [BitVec.add_zero] at h0
  have hl : (labelBytes stringDropLabel).length = 8 := by simp [labelBytes]
  have e : strWriteVtBytes = labelBytes stringDropLabel ++
      ([24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0] ++ labelBytes writeStrLabel) := by
    simp only [strWriteVtBytes, List.append_assoc, List.cons_append, List.nil_append]
  rw [e]
  refine bytes_append h0 ?_
  rw [hl]
  refine bytes_append h1 ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h2

/-- `ExecError::new`'s strings and `format_inner`'s constants. -/
private theorem errBytes_of_image [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) (hW : ∀ t ∈ proverRelro, RelroAt d t) :
    ErrBytesAt d := fun _ ht ↦ by
  rcases errConst_cases ht with h | rfl
  · exact (hR _ h.1).1
  · exact strWriteVt_of_image hW

/-- `segments::run`'s own read-only objects. -/
private theorem segRunRo_of_image [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t) (hW : ∀ t ∈ proverRelro, RelroAt d t)
    (hN : RelroNear) (hfin : FinishRoAt d) (happ : AppendRoAt d) : SegRunRoAt d :=
  ⟨segWorkerVt_of_image hW, emptyRawTable_of_image hW, argsConsts_of_image hR, (hR _ ownLow_mem).1, hfin, happ,
    segJtAt_of_near hW hN⟩

/-- The static empty group is apart from the seeds' pool. -/
private theorem groupPool_placed [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) :
    Apart (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16 :=
  groupPool_of_image hR (hplace (inRo_table emptyGroup_mem List.length_replicate (by decide))).noWrap
    (hplace (inRo_table seedsPool_mem List.length_replicate (by decide))).noWrap

/-- The segment workers' constant pools. -/
private theorem segPools_placed [Kraken.Labels]
    (hR : ∀ t ∈ proverRodata, ProverAsm.Statement.TableDataAt d t)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) : SegWalk.SegPoolsAt d := by
  have hc : ∀ t ∈ SegWalk.cachePools, NoWrap (addrOf t.1) 16 := fun t ht ↦ by
    have h := segPool_mem (List.mem_append_right _ (List.mem_append_left _ ht))
    exact (hplace (inRo_table h.1 h.2 (by decide))).noWrap
  exact segPoolsAt_of_image hR (hc _ List.mem_cons_self) (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- `walk::<Mem>`'s jump tables. -/
private theorem jt_placed [Host] (hW : ∀ t ∈ proverRelro, RelroAt d t) (hN : RelroNear)
    (hplace : ∀ {r}, InRo r → ImgPlace σ d stk objs r) : ∀ k, Placed ExecuteMem.code k → JtAt d k :=
  fun _ hp ↦ jtAt_of_image hW (fun t ht ↦ ⟨(hplace (jt_ro t ht)).mapped, (hplace (jt_ro t ht)).noWrap⟩)
    (fun t ht ↦ hN.jt (memJt_relro t ht)) hp

/-- **What the image's read-only data hold** (`SegRunImage`), from `ImageData` and the open facts, the regions
placed (`hplace`, `htab`). -/
theorem segRunImage_of_image [Host] {m : MachineData} (hI : ImageData m) (hO : EntryRoOpen m.dmem)
    (hplace : ∀ {r}, InRo r → ImgPlace σ m.dmem stk objs r)
    (htls : ImgPlace σ m.dmem stk objs (addrOf inTaskTlsld, 16))
    (htab : ∀ {r}, InRo r → Apart r.1 r.2 (addrOf tableLabel) tableBytes) :
    SegRunImage m.dmem := by
  obtain ⟨hR, hW⟩ := hI
  exact
    { jt := jt_placed hW hO.near hplace
      wconsts := walkConsts_of_image hR
      lookups := lookups_of_image hR
      frob := ProverAsm.Commit.X64.Standard.frobeniusAt_of_bytes (hR _ frob_mem).1
      vtable := tableVt_of_image hW hplace
      constsOffTable := ⟨fun l hl ↦ htab (lookup_ro hl), htab frob_ro, htab tableVt_ro, by
        obtain ⟨t, ht, e⟩ := List.mem_map.mp table_data
        rw [show addrOf tableLabel = addrOf t.1 from (congrArg Prod.fst e).symm]
        exact hO.statics t ht⟩
      errBytes := errBytes_of_image hR hW
      runRo := fun t ht ↦ hR _ (runRoData_mem ht).1
      segRo := segRunRo_of_image hR hW hO.near (finishRo_of_image hW hO.near hplace)
        (appendRo_of_image hW hplace htls hO.tlsWord)
      groupPool := groupPool_placed hR hplace
      segPools := segPools_placed hR hplace }

end Contents

/-! ## The statics at an entry -/

section Entry

variable {σ : RtState} {m : MachineData} {stackSize unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {objs : List Region}

/-- Two tables of 16 bytes at multiples of 16 whose first bytes differ are apart. -/
private theorem apart16 {d : DataMem} {a b : BitVec 64} {xs ys : List UInt8} (ha : a.toNat % 16 = 0)
    (hb : b.toNat % 16 = 0) (hx : BytesAt d a xs) (hy : BytesAt d b ys) (h1 : 0 < xs.length) (h2 : 0 < ys.length)
    (hne : xs[0] ≠ ys[0]) : Apart a 16 b 16 := by
  have hab : a.toNat ≠ b.toNat := fun e ↦ by
    have h := hx 0 h1
    rw [BitVec.eq_of_toNat_eq e, hy 0 h2, Option.some.injEq] at h
    exact hne h.symm
  unfold Apart
  omega

/-- hashbrown's empty table, a relocated one, is apart from a read-only table (`ImageSectionsApart`). -/
private theorem emptyTable_apart [Kraken.Labels] {σ : RtState} {d : DataMem} (hS : ImageSafe σ d) {l : Label}
    {bs : List UInt8} (hl : (l, bs) ∈ proverRodata) (h0 : 0 < bs.length)
    (hw : NoWrap (addrOf SegRun.Args.emptyTableLabel) 32) (hw' : NoWrap (addrOf l) bs.length) :
    Apart (addrOf SegRun.Args.emptyTableLabel) 32 (addrOf l) bs.length := by
  refine apart_of_disjoint hw hw' (by decide) h0 fun i hi hin ↦ ?_
  have hT : (addrOf SegRun.Args.emptyTableLabel, 32) ∈ relroRegions proverRelro :=
    List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) emptyTable_relro
  have hL : (addrOf l, bs.length) ∈ ProverAsm.Statement.tableRegions proverRodata :=
    List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) hl
  exact hS.2.1 _ ⟨_, hL, hin⟩ ⟨_, List.mem_append_left _ hT, ProverAsm.Runtime.inRange_add hi⟩

/-- **What `Plan::new`'s closure reads is pairwise apart**: the empty table by its section, the three constants of 16
bytes by their alignment and their first bytes. -/
theorem planRegions_disjoint [Kraken.Labels] (hI : ImageData m) (h : EntryCtx σ m stackSize unit R buf cap objs) :
    Disjoint planRegions := by
  have hw : ∀ {r}, InRo r → NoWrap r.1 r.2 := fun hr ↦ (h.place hr.image).noWrap
  have p1 := planPools_mem _ List.mem_cons_self
  have p2 := planPools_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have wt := hw (inRo_relro (N := 32) (w := 32) emptyTable_relro rfl (by decide) (by decide))
  have wg := hw (inRo_table (n := 16) emptyGroup_mem rfl (by decide))
  have w1 := hw (inRo_table (n := 16) p1 rfl (by decide))
  have w2 := hw (inRo_table (n := 16) p2 rfl (by decide))
  have bg := hI.1 _ emptyGroup_mem
  have b1 := hI.1 _ p1
  have b2 := hI.1 _ p2
  have ag := align16 bg emptyGroup_align
  have a1 := align16 b1 (planPools_align _ List.mem_cons_self)
  have a2 := align16 b2 (planPools_align _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have tg := emptyTable_apart h.img.1 emptyGroup_mem (by decide) wt wg
  have t1 := emptyTable_apart h.img.1 p1 (by decide) wt w1
  have t2 := emptyTable_apart h.img.1 p2 (by decide) wt w2
  have g1 := apart16 ag a1 bg.1 b1.1 (by decide) (by decide) (by decide)
  have g2 := apart16 ag a2 bg.1 b2.1 (by decide) (by decide) (by decide)
  have h12 := apart16 a1 a2 b1.1 b2.1 (by decide) (by decide) (by decide)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · simp only [planRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact wt
    · exact wg
    · exact w1
    · exact w2
  · refine .cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact tg
      · exact t1
      · exact t2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact g1
      · exact g2
    · rw [List.mem_singleton] at hr
      subst hr
      exact h12

/-- **`execute_once`'s own read-only data at an entry**: the template's, the key `DBG_PROF`'s and
`.LCPI475_0`'s bytes, `Plan::new`'s constants, where they lie, and the constants' alignment. -/
theorem execOnceRo_of_entry [Kraken.Labels] (hI : ImageData m)
    (h : EntryCtx σ m stackSize unit R buf cap objs) :
    ExecOnceRo σ m.dmem (stackRegion m stackSize) objs := by
  have hP : ∀ r ∈ execOnceRoRegions, ImgPlace σ m.dmem (stackRegion m stackSize) objs r :=
    fun r hr ↦ h.place (execOnceRo_ro hr).image
  exact
    { tmpl := (hI.1 _ twiceTemplate_mem).1
      key := (hI.1 _ dbgProfKey_mem).1
      pool := ⟨(hI.1 _ insertPool_mem).1, align16 (hI.1 _ insertPool_mem) insertPool_align⟩
      plan := fun p hp ↦ ⟨(hI.1 _ (planPools_mem p hp)).1, align16 (hI.1 _ (planPools_mem p hp)) (planPools_align p hp)⟩
      planDisj := planRegions_disjoint hI h
      noWrap := fun r hr ↦ (hP r hr).noWrap
      notOwned := notOwned_of_place hP
      offStack := fun r hr ↦ (hP r hr).offStack
      offObjs := fun r hr ↦ (hP r hr).offObjs
      offLive := fun r hr ↦ (hP r hr).offLive }

/-- **`execute_once`'s statics at an entry**, from the loaded image and the open facts. -/
theorem execOnceStatics_of_entry [Host] (hI : ImageData m)
    (h : EntryCtx σ m stackSize unit R buf cap objs)
    (hO : EntryRoOpen m.dmem) (hE : ErrnoSlotAt m.dmem (stackRegion m stackSize)) :
    ExecOnceStatics σ m.dmem (stackRegion m stackSize) objs := by
  have hplace : ∀ {r}, InRo r → ImgPlace σ m.dmem (stackRegion m stackSize) objs r :=
    fun hr ↦ h.place hr.image
  have htab : ∀ {r}, InRo r → Apart r.1 r.2 (addrOf tableLabel) tableBytes :=
    fun hr ↦ offTable_of_ro h.img.1 hr
  have htls := h.place inTask_image
  have hP : ∀ r ∈ segRunImageRegions, ImgPlace σ m.dmem (stackRegion m stackSize) objs r := by
    intro r hr
    rcases segRunImage_cases hr with hr | rfl
    · exact hplace hr
    · exact htls
  exact
    { image := segRunImage_of_image hI hO hplace htls htab
      mapped := fun r hr ↦ (hP r hr).mapped
      noWrap := fun r hr ↦ (hP r hr).noWrap
      got := fun r hr ↦ (hP r hr).got
      notOwned := notOwned_of_place hP
      offStack := fun r hr ↦ (hP r hr).offStack
      offObjs := fun r hr ↦ (hP r hr).offObjs
      offLive := fun r hr ↦ (hP r hr).offLive
      offTable := fun r hr ↦ by
        rcases segRunImage_cases hr with hr | rfl
        · exact htab hr
        · exact hO.tlsStatics _ inTaskTlsld_mem _ table_data
      errno := hE
      ro := execOnceRo_of_entry hI h }

/-- **Both, from the end statements' premises** at an entry (`ProveCorrectOn`'s with `unit` `1`,
`ExecuteCorrectOn`'s with `unit` `8`): for the runtime state `σ` the premises give, and any objects inside the
call's objects, `execute_once`'s own read-only data, and with the open facts the whole of
`ExecOnceStatics`. -/
theorem execOnceStatics_of_entryPre [Host] {S Sw : Nat} {rt : Runtime} {tb cell : BitVec 64} {off : Nat}
    {L : ScratchList} {M Lv own : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {retAddr : Int64} (hI : ImageData m)
    (hPre : ProverAsm.Statement.EntryPre S Sw stackSize unit rt tb cell off
      (EntryImg tb cell off L M Lv stackSize unit R buf cap) x R own buf cap m retAddr) :
    ∃ σ, RtPre rt S σ m ∧ own = σ.own ∧ EntryImg tb cell off L M Lv stackSize unit R buf cap σ m ∧
      ∀ objs : List Region, (∀ q ∈ objs, 0 < q.2 ∧ NoWrap q.1 q.2 ∧
          ∀ p, InRange q.1 q.2 p → CallObjects m stackSize unit R buf cap p) →
        ExecOnceRo σ m.dmem (stackRegion m stackSize) objs ∧
          (EntryRoOpen m.dmem → ErrnoSlotAt m.dmem (stackRegion m stackSize) →
            ExecOnceStatics σ m.dmem (stackRegion m stackSize) objs) := by
  unfold ProverAsm.Statement.EntryPre at hPre
  obtain ⟨-, -, hst, -, -, -, hrt, -⟩ := hPre
  unfold ProverAsm.Statement.RuntimeOk at hrt
  obtain ⟨-, σ, hσ, hown, hE⟩ := hrt
  refine ⟨σ, hσ, hown, hE, fun objs hobjs ↦ ?_⟩
  have hC : EntryCtx σ m stackSize unit R buf cap objs := ⟨hE.1, hσ.2.2.1, hst, hobjs⟩
  exact ⟨execOnceRo_of_entry hI hC, execOnceStatics_of_entry hI hC⟩

end Entry

end

end ProverX64V3Clmul.Execute.ExecOnce
