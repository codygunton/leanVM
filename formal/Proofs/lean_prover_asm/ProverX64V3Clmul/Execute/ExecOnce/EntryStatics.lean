module

public import Bridge.ProverAsm.StatementX64.Prove
public import ProverX64V3Clmul.Execute.ExecOnce.EntryImage

/-!
# `execute_once`'s statics at the entries, from the loaded image

`ExecOnceStatics` at an entry's state, for the entry's whole stack and any objects inside the call's objects,
from the end statements' premises (`ProveCorrectOn` and `ExecuteCorrectOn`: `ImageData`, and `EntryPre` with
`EntryImg`). Everything here holds for both entries: `unit` is `1` for `leanvm_prover_prove`, `8` for
`leanvm_prover_execute`. `ExecOnceStatics.frame` then carries it to `execute_once`'s call.

- `execOnceRo_of_entry`: `execute_once`'s own part (`ExecOnceRo`), the "given twice" template's, the key
  `DBG_PROF`'s and `.LCPI475_0`'s bytes and their places, with no further premise;
- `execOnceStatics_of_entry`: the whole, from the image and `EntryRoOpen`, the facts the image's premises do
  not give;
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
  them, so DecoderExt piece 5 (lane A), which gives them an address in the model (the phantom windows), owes it.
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
    ".Lanon.607ba1a7bd7acfc380732952602b524f.14", ".LCPI475_0"]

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
what gives each): the relative words near their tables, `IN_TASK`'s `tls_index`'s offset word, and the
`tls_index`es' place against the statics. -/
structure EntryRoOpen [Kraken.Labels] (d : DataMem) : Prop where
  near : RelroNear
  tlsWord : WordAt d (addrOf inTaskTlsld + 8#64) 8 0
  tlsStatics : TlsOffStatics

private theorem lookups_align : ∀ l ∈ lookupLabels, l ∈ roAlign16 := by
  decide +kernel

private theorem argsConsts_align : ∀ t ∈ SegRun.Args.argsConsts, t.1 ∈ roAlign16 := by
  decide +kernel

private theorem insertPool_align : insertPoolLabel ∈ roAlign16 := by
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
      rcases hr with rfl | rfl | rfl | rfl
      · exact inRo_table hintNames_mem rfl (by decide)
      · obtain ⟨items, h, hn⟩ := hintNamesRel_relro
        exact inRo_relro h hn (by decide) (by decide)
      · exact inRo_table lcpi0_mem rfl (by decide)
      · exact inRo_table lcpi1_mem rfl (by decide)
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
  exact inRo_table (errConst_mem ht).1 rfl (errConst_mem ht).2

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
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (vt_ro segWorkerVt_relro)
    · exact .inl (inRo_relro (N := 32) emptyTable_relro rfl (by decide) (by decide))
    · exact .inl (inRo_table ownLow_mem rfl (by decide))
    · exact .inl (vtCall_ro fixVt_relro)
    · exact .inl (vtCall_ro cntVt_relro)
    · exact .inl fixupsJT_ro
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
  rcases hr with rfl | rfl | rfl
  · exact inRo_table twiceTemplate_mem rfl (by decide +kernel)
  · exact inRo_table dbgProfKey_mem rfl (by decide)
  · exact inRo_table insertPool_mem rfl (by decide)

end Regions

/-- No byte of regions placed (`ImgPlace`) is the runtime's. -/
theorem notOwned_of_place [Kraken.Labels] {σ : RtState} {d : DataMem} {stk : Region}
    {objs rs : List Region} (h : ∀ r ∈ rs, ImgPlace σ d stk objs r) : NotOwned σ rs := by
  rintro p ⟨r, hr, hin⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
  exact (h r hr).own i hi

/-! ## The contents -/

/-- **What the image's read-only data hold** (`SegRunImage`), from `ImageData` and the open facts, the regions
placed (`hplace`, `htab`). -/
theorem segRunImage_of_image [Host] {σ : RtState} {m : MachineData} {stk : Region} {objs : List Region}
    (hI : ImageData m) (hO : EntryRoOpen m.dmem)
    (hplace : ∀ {r}, InRo r → ImgPlace σ m.dmem stk objs r)
    (htls : ImgPlace σ m.dmem stk objs (addrOf inTaskTlsld, 16))
    (htab : ∀ {r}, InRo r → Apart r.1 r.2 (addrOf tableLabel) tableBytes) :
    SegRunImage m.dmem := by
  obtain ⟨hR, hW⟩ := hI
  have hvt : ∀ {l once call : Label}, (l, vtItems once call) ∈ proverRelro →
      WordAt m.dmem (addrOf l + BitVec.ofNat 64 vtableCall) 8 (addrOf call).toNat ∧
        NoWrap (addrOf l) (vtableCall + 8) := fun h ↦ ⟨vt_call (hW _ h), (hplace (vt_ro h)).noWrap⟩
  have hfin : FinishRoAt m.dmem :=
    ⟨(hvt fixVt_relro).1, (hvt fixVt_relro).2, (hvt cntVt_relro).1, (hvt cntVt_relro).2,
      fixupsJT_of_image hW (hO.near.jt fixupsJT_relro), (hplace fixupsJT_ro).noWrap⟩
  have happ : AppendRoAt m.dmem :=
    ⟨fun v hv ↦ hvt (appendVts_relro hv), htls.noWrap, hO.tlsWord⟩
  exact
    { jt := fun _ hp ↦ jtAt_of_image hW
        (fun t ht ↦ ⟨(hplace (jt_ro t ht)).mapped, (hplace (jt_ro t ht)).noWrap⟩)
        (fun t ht ↦ hO.near.jt (memJt_relro t ht)) hp
      wconsts := ⟨(hR _ lcpi1_mem).1, align16 (hR _ lcpi1_mem) lcpi_align.2, (hR _ lcpi0_mem).1,
        align16 (hR _ lcpi0_mem) lcpi_align.1, keccakConsts_of_image hR⟩
      lookups := fun l hl ↦ ⟨(hR _ (lookup_mem hl)).1, align16 (hR _ (lookup_mem hl)) (lookups_align l hl)⟩
      frob := ProverAsm.Commit.X64.Standard.frobeniusAt_of_bytes (hR _ frob_mem).1
      vtable := by
        obtain ⟨once, h⟩ := tableVt_relro
        exact ⟨relro_sym (k := 2) (hW _ h) rfl rfl, (hplace tableVt_ro).noWrap⟩
      constsOffTable := ⟨fun l hl ↦ htab (lookup_ro hl), htab frob_ro⟩
      errBytes := fun t ht ↦ (hR _ (errConst_mem ht).1).1
      runRo := fun t ht ↦ hR _ (runRoData_mem ht).1
      segRo := ⟨segWorkerVt_of_image hW, emptyRawTable_of_image hW,
        fun t ht ↦ ⟨(hR _ (argsConst_mem ht).1).1, align16 (hR _ (argsConst_mem ht).1) (argsConsts_align t ht)⟩,
        (hR _ ownLow_mem).1, hfin, happ⟩
      groupPool := groupPool_of_image hR
        (hplace (inRo_table emptyGroup_mem List.length_replicate (by decide))).noWrap
        (hplace (inRo_table seedsPool_mem List.length_replicate (by decide))).noWrap }

/-! ## The statics at an entry -/

section Entry

variable {σ : RtState} {m : MachineData} {stackSize unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {objs : List Region}

/-- **`execute_once`'s own read-only data at an entry**: the template's, the key `DBG_PROF`'s and
`.LCPI475_0`'s bytes, where they lie, and the constant's alignment. -/
theorem execOnceRo_of_entry [Kraken.Labels] (hI : ImageData m)
    (h : EntryCtx σ m stackSize unit R buf cap objs) :
    ExecOnceRo σ m.dmem (stackRegion m stackSize) objs := by
  have hP : ∀ r ∈ execOnceRoRegions, ImgPlace σ m.dmem (stackRegion m stackSize) objs r :=
    fun r hr ↦ h.place (execOnceRo_ro hr).image
  exact
    { tmpl := (hI.1 _ twiceTemplate_mem).1
      key := (hI.1 _ dbgProfKey_mem).1
      pool := ⟨(hI.1 _ insertPool_mem).1, align16 (hI.1 _ insertPool_mem) insertPool_align⟩
      noWrap := fun r hr ↦ (hP r hr).noWrap
      notOwned := notOwned_of_place hP
      offStack := fun r hr ↦ (hP r hr).offStack
      offObjs := fun r hr ↦ (hP r hr).offObjs
      offLive := fun r hr ↦ (hP r hr).offLive }

/-- **`execute_once`'s statics at an entry**, from the loaded image and the open facts. -/
theorem execOnceStatics_of_entry [Host] (hI : ImageData m)
    (h : EntryCtx σ m stackSize unit R buf cap objs)
    (hO : EntryRoOpen m.dmem) :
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
      ro := execOnceRo_of_entry hI h }

/-- **Both, from the end statements' premises** at an entry (`ProveCorrectOn`'s with `unit` `1`,
`ExecuteCorrectOn`'s with `unit` `8`): for the runtime state `σ` the premises give, and any objects inside the
call's objects, `execute_once`'s own read-only data, and with the open facts the whole of
`ExecOnceStatics`. -/
theorem execOnceStatics_of_entryPre [Host] {S Sw : Nat} {rt : Runtime} {tb cell : BitVec 64} {off : Nat}
    {M Lv own : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {retAddr : Int64} (hI : ImageData m)
    (hPre : ProverAsm.Statement.EntryPre S Sw stackSize unit rt tb cell off
      (EntryImg tb cell off M Lv stackSize unit R buf cap) x R own buf cap m retAddr) :
    ∃ σ, RtPre rt S σ m ∧ own = σ.own ∧ EntryImg tb cell off M Lv stackSize unit R buf cap σ m ∧
      ∀ objs : List Region, (∀ q ∈ objs, 0 < q.2 ∧ NoWrap q.1 q.2 ∧
          ∀ p, InRange q.1 q.2 p → CallObjects m stackSize unit R buf cap p) →
        ExecOnceRo σ m.dmem (stackRegion m stackSize) objs ∧
          (EntryRoOpen m.dmem →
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
