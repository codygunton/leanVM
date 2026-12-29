import ProverAsm.Wave0.Join
import ProverAsm.Wave0.Cert.Link

/-!
# PROPOSED, HELD: P.02 without the discovery (written by `packet/gen.py` from the frozen text)

`P02P` is the frozen `P02` with one conjunct changed: in place of
`checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay` it asks for `lay.rodataFold = true`. The conjunct
`verifyX64Elf pinnedSpec bs lay = .ok ()` is in the frozen text already. Every other clause is the same text.
**It is a change, not an equivalence.** The frozen P.02 also says that the checker's own search FOUND this layout in the
file; `P02P` says that the layout, from wherever it comes, passes the check. `P02_iff` is the exact difference.
`P03P` is the frozen `P03` over `P02P`: the same bytes, layout and call sites go into both parts.
-/

namespace Wave0.Cert.Proposed

open NativeRustc NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host Wave0.LoadBind Wave0.Instance Wave0.Join W0P02

def P02P (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt pinnedSpec X = true) : Prop :=
  PinnedEntries ∧ lay.rodataFold = true ∧
  verifyX64Elf pinnedSpec bs lay = .ok () ∧
  x64ExtEdgesOk pinnedSpec bs lay = true ∧ x64GotEvidenceOk pinnedSpec bs lay = true ∧
  ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
    elf.ehdr.eType = ET_DYN ∧ elf.bindsNow = true ∧ (∃ p ∈ elf.phdrs, p.pType = PT_INTERP) ∧
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    CodePlacedAt lay ∧ LinkedPlaces ∧ LinkedTlsLayout bs ∧ ExecutePlaceValueAligned 0 ∧
    ExecuteTableAligned 0 ∧
    (∃ (t : Label × List RelroItem) (v : Nat), (t, v) ∈ pinnedSpec.dataSecs.zip lay.dataAddrs ∧
      t.1 = ExecuteTableLabel ∧ (t.2.map RelroItem.size).sum = 664) ∧
    linkedScratchOff bs = some hostScratchOff ∧
    (∀ (l : Label) v, (l, v) ∈ lay.labelTable pinnedSpec →
      Kraken.Labels.label? l = some (Int64.ofNat v)) ∧
    (∀ i, i < pinnedSpec.codeFns.length →
      NoFileAlias elf (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum) ∧
    (∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      NoFileAlias elf v t.2.length) ∧
    (∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
      NoFileAlias elf v (t.2.map RelroItem.size).sum) ∧
    (∃ k, PinnedTlsPair k scratchTlsIndexLabel) ∧
    (∀ k ld, PinnedTlsPair k ld →
      ∃ bytes, elf.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧
        NativeRustc.Binary.X64.x64RelaxedTlsAt bytes 0 = true) ∧
    calls .prove ≠ calls .execute ∧ ∀ e, EntryCall elf lay e (calls e)

theorem P02_iff {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite} {X : List (FlatSec Instr ConstExpr)}
    {hX : lay.structuralOkExt pinnedSpec X = true} : P02 bs lay calls X hX ↔
      P02P bs lay calls X hX ∧ ∃ d, discoverX64ElfLayout pinnedSpec bs [] = .ok d ∧ lay = { d with rodataFold := true } := by
  constructor
  · intro h
    obtain ⟨⟨d, hd, e⟩, -⟩ := checkLinked_iff.mp h.2.1
    exact ⟨⟨h.1, by rw [e], h.2.2⟩, d, hd, e⟩
  · rintro ⟨h, hd⟩
    exact ⟨h.1, checkLinked_iff.mpr ⟨hd, h.2.2.1⟩, h.2.2⟩

/-- **The frozen P.02 implies the proposed one.** -/
theorem P02P_of_P02 {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite} {X : List (FlatSec Instr ConstExpr)}
    {hX : lay.structuralOkExt pinnedSpec X = true} (h : P02 bs lay calls X hX) : P02P bs lay calls X hX := (P02_iff.mp h).1

def P03P (e : Entry) (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt pinnedSpec X = true)
    (run : LoadedRun) (S n : Nat) (rt : Runtime) (σ : RtState) (L : ScratchList)
    (M Lv R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) : Prop :=
  P02P bs lay calls X hX ∧
  (∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
    run.image.bytes.data = bs.data ∧ run.image.header = elf.ehdr ∧ run.image.phdrs = elf.phdrs) ∧
  LinkedRuntimeInstance bs lay X hX run.image.base run.bound ∧
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  let bias := run.image.base
  let start := run.initial.state
  let finish := run.returned.state
  let model := fun (p : BitVec 64) => BitVec.ofNat 64 (modelAddr bias p.toNat)
  let tb := model run.fsBase
  let callsAt := (calls e).pc
  ExecutePlaceValueAligned 0 ∧ ExecutePlaceValueAligned bias ∧
  ExecuteTableAligned 0 ∧ ExecuteTableAligned bias ∧
  CapturedData run.initial run.image.backing
    (BitVec.ofNat 64 (bias + (addrOf ExecuteTableLabel).toNat + 656)) 8 true ∧
  (∀ i, i < pinnedSpec.codeFns.length →
    let v := lay.codeAddrs.getD i 0
    let len := (lay.instrSizes.getD i []).sum
    FixedMapping run.initial run.image v len true ∧ FixedMapping run.returned run.image v len true) ∧
  (∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
    FixedMapping run.initial run.image v t.2.length false) ∧
  (∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
    let len := (t.2.map RelroItem.size).sum
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (bias + v)) len false ∧
    ∀ j (hj : j < t.2.length),
      let a := bias + v + ((t.2.take j).map RelroItem.size).sum
      CapturedRelroItem bias v a start.data.dmem t.2[j]) ∧
  (∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.dataSecs.zip lay.dataAddrs →
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (bias + v))
      (t.2.map RelroItem.size).sum true) ∧
  (∀ lib ∈ run.loader :: run.libraries, lib.LoadHeaders ∧
    (∃ seg ∈ lib.phdrs, seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_X ≠ 0 ∧ 0 < seg.pFilesz) ∧
    ∀ seg ∈ lib.phdrs, seg.pType = PT_LOAD → seg.pFlags &&& PF_X ≠ 0 →
      FixedMapping run.initial lib seg.pVaddr seg.pFilesz true) ∧
  (∀ b ∈ run.bindings, b.sym ∈ proverLoaderSyms ∧ b.provider ∈ run.loader :: run.libraries ∧
    FixedMapping run.initial b.provider b.target 1 true) ∧
  (∀ l ∈ proverLoaderSyms, ∃ s, x64LoaderSlot bs l = some s ∧
    CapturedData run.initial run.image.backing (BitVec.ofNat 64 (bias + s)) 8 false ∧
    WordAt start.data.dmem (BitVec.ofNat 64 (bias + s)) 8 ((run.bound l).getD 0)) ∧
  CapturedData run.initial run.image.backing run.fsBase 8 true ∧
  WordAt start.data.dmem run.fsBase 8 run.fsBase.toNat ∧
  (∀ c ∈ tlsCellOffs, CapturedData run.initial run.image.backing (run.fsBase + c.1) c.2 true) ∧
  TlsPairCorrespondence bias S rt run.fsBase ∧
  FixedMapping run.atCall run.image callsAt 5 true ∧
  run.atCall.state.pc = Int64.ofNat (bias + callsAt) ∧
  start.pc = Int64.ofBitVec ((Kraken.label! e.label).toBitVec + BitVec.ofNat 64 bias) ∧
  rspOf start.data + 8#64 = rspOf run.atCall.state.data ∧
  reg start.data .rdi = reg run.atCall.state.data .rdi ∧
  reg start.data .rsi = reg run.atCall.state.data .rsi ∧
  finish.pc = retOf start.data ∧ finish.pc = Int64.ofNat (bias + callsAt + 5) ∧
  FixedMapping run.returned run.image (callsAt + 5) 1 true ∧
  rspOf finish.data = rspOf start.data + 8#64 ∧ ProverAsm.Statement.status finish.data = 0 ∧
  ∃ m : MachineData, LoaderImage bs bias run.bound m ∧
    rspOf m = model (rspOf start.data) ∧ retOf m = Int64.ofNat (callsAt + 5) ∧
    reg m .rdi = model (reg start.data .rdi) ∧ reg m .rsi = model (reg start.data .rsi) ∧
    m.df = start.data.df ∧ ImageData m ∧ LoaderTls m ∧ GotSlots σ m.dmem ∧
    PltJmp "__tls_get_addr" ∧
    EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv n e.unit R buf cap σ m

/-- **The frozen P.03 implies the proposed one**: only its first clause changes. -/
theorem P03P_of_P03 {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap) : P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap :=
  ⟨P02P_of_P02 h.1, h.2⟩

/-- The other direction needs the discovery alone. -/
theorem P03_of_P03P {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap)
    (hd : ∃ d, discoverX64ElfLayout pinnedSpec bs [] = .ok d ∧ lay = { d with rodataFold := true }) :
    P03 e bs lay calls X hX run S n rt σ L M Lv R buf cap := ⟨P02_iff.mpr ⟨h.1, hd⟩, h.2⟩

/-! ## The consumers, with the proposed facts alone: the proofs of `P02.lean`, `TlsPair.lean`, `Compose.lean`, `Join.lean` -/

variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem p02P_of_checks {calls : Entry → CallSite}
    (hf : lay.rodataFold = true) (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    (hc : p02Check bs lay calls = true) (hX : lay.structuralOkExt pinnedSpec X = true) : P02P bs lay calls X hX := by
  obtain ⟨elf, hp⟩ := parse_of_verify hok
  simp only [p02Check, hp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, hne⟩, hs⟩ := hc
  obtain ⟨hdyn, hnow, hint, hac, har, hal, hw⟩ := imageCheck_sound hi
  refine ⟨pinnedEntries, hf, hok, extEdgesOk_of_verify hok pinned_checkExt,
    gotEvidenceOk_of_verify hok, elf, hp, hdyn, hnow, hint, ?_⟩
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  have hT : LinkedTlsLayout bs := linkedTlsLayout_of_verify hok hX
  obtain ⟨t, v, ht, hl, hsz, ha, hw64, hv⟩ := staticOk_sound hs (by decide) hX
  have hv : (addrOf ExecuteTableLabel).toNat = v := hv
  refine ⟨codePlacedAt hX, pinned_linkedPlaces hok hX, hT, ?_, ?_, ⟨t, v, ht, hl, hsz⟩, scratchOff_of_layout hT,
    fun l v h => labelTable_label? hok hX h, fun i h => aliasOk_sound (hac i h),
    fun t v h => aliasOk_sound (har _ h), fun t v h => aliasOk_sound (hal _ h), exists_scratchPair hX,
    pinnedPair_relaxed hok hX hw, fun h => hne (by rw [h]), fun e => ?_⟩
  · unfold ExecutePlaceValueAligned
    rw [Nat.zero_add]
    exact W0P02.placeValue_aligned hok hX
  · unfold ExecuteTableAligned
    rw [hv]
    dsimp only
    omega
  cases e with
  | prove => exact entryCallOk_sound h1
  | execute => exact entryCallOk_sound h2

theorem tlsPairCorrespondence_of_P02P {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} (h : P02P bs lay calls X hX)
    {bias S : Nat} {rt : Runtime} {tp : BitVec 64} (hb : bias < 2 ^ 64) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    TlsGetAddrSpec rt S (BitVec.ofNat 64 (modelAddr bias tp.toNat)) → PltJmp "__tls_get_addr" →
      TlsPairCorrespondence bias S rt tp := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro htls hplt
  obtain ⟨-, -, hok, -, -, elf, hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrel, -, -⟩ := h
  exact tlsPairCorrespondence_of hb htls hplt fun k ld hk => pair_next hok hX hp k ld hk (hrel k ld hk)

theorem tlsPairCorrespondence_of_contractsP {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} (h : P02P bs lay calls X hX)
    {bias S off : Nat} {rt : Runtime} {tp cell : BitVec 64} {loaded : Label → Option Nat}
    (hi : LinkedRuntimeInstance bs lay X hX bias loaded) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Contracts rt S (BitVec.ofNat 64 (modelAddr bias tp.toNat)) cell off → TlsPairCorrespondence bias S rt tp := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htls, hplt, -⟩ := hc
  obtain ⟨-, -, -, -, -, hB, -⟩ := hi
  exact tlsPairCorrespondence_of_P02P h hB.2.2.1 htls hplt

theorem P03P_of {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h2 : P02P bs lay calls X hX)
    (himg : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      run.image.bytes.data = bs.data ∧ run.image.header = elf.ehdr ∧ run.image.phdrs = elf.phdrs)
    (hi : LinkedRuntimeInstance bs lay X hX run.image.base run.bound) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    run.image.base + (addrOf ExecuteTableLabel).toNat + 664 ≤ 2 ^ 64 →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro o hwrap hC hm hE
  have hok : verifyX64Elf pinnedSpec bs lay = .ok () := h2.2.2.1
  have hpv := executePlaceValueAligned_zero hok hX
  have htab : ExecuteTableAligned 0 := by
    obtain ⟨-, -, -, -, -, elf, -, -, -, -, -, -, -, -, h, -⟩ := h2
    exact h
  have hpage := o.page
  have hLI := loaderImage_of_words hi hm.slots
  have hrl := (layout_lengths hX).1
  refine ⟨h2, himg, hi, hpv, executePlaceValueAligned_bias (by omega) hpv, htab,
    executeTableAligned_bias (by omega) hwrap htab, o.onceWord, o.code, o.rodata, o.relro, o.data, o.libs,
    fun b hb => ?_, o.slots, o.tp, o.tpSelf, o.cells, tlsPairCorrespondence_of_contractsP h2 hi hC, o.callMap, o.callPc,
    o.startPc, o.startRsp, o.startRdi, o.startRsi, o.finishPc, o.finishSite, o.finishMap, o.finishRsp, o.status, m, hLI,
    hm.rsp, hm.ret, hm.rdi, hm.rsi, hm.df, ⟨?_, fun t ht => ?_⟩, hm.tls, ?_, ?_, hE⟩
  · obtain ⟨h1, h2, h3⟩ := o.bindings b hb
    exact ⟨h1, h2, binding_of_segment (o.libs _ h2).2.2 h3⟩
  · exact rodata_model hok hX (rodata_loaded hok himg o.rodata) hm.rodata
  · have hmem : t ∈ proverX64ElfSpec.relroSecs := by
      rw [spec_relroSecs]
      exact List.mem_append_left _ ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hz := mem_zip_getD hj hrl
    exact relro_model (structuralOkExt_relro hX j hj) (o.relro _ _ hz).2 (hm.syms _ _ hz) (hm.relro _ _ hz)
  · exact gotSlots_of_loader hi hLI hm.tlsSlot hm.tlsSlotWrap hm.tlsSlotOff hm.own hm.live
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hplt, -⟩ := hC
    exact hplt

theorem P03P_of_checks {e : Entry} {calls : Entry → CallSite} {hX : lay.structuralOkExt pinnedSpec X = true}
    {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat}
    (hf : lay.rodataFold = true) (hok : verifyX64Elf pinnedSpec bs lay = .ok ()) (hc : p02Check bs lay calls = true)
    (himg : ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
      run.image.bytes.data = bs.data ∧ run.image.header = elf.ehdr ∧ run.image.phdrs = elf.phdrs)
    (hi : LinkedRuntimeInstance bs lay X hX run.image.base run.bound)
    (ht : tableLow lay = true) (hb : run.image.base < 2 ^ 63) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap :=
  fun o hC hm hE => P03P_of (p02P_of_checks hf hok hc hX) himg hi o (executeTable_noWrap hX ht hb) hC hm hE

theorem P03P_of_runs {e : Entry} {calls : Entry → CallSite} {hX : lay.structuralOkExt pinnedSpec X = true}
    {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} {elf : File}
    (hf : lay.rodataFold = true) (hok : verifyX64Elf pinnedSpec bs lay = .ok ()) (hc : p02Check bs lay calls = true)
    (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (hby : run.image.bytes.data = bs.data)
    (hh : run.image.header = elf.ehdr) (hph : run.image.phdrs = elf.phdrs)
    (hi : instanceCheck [] elf lay X run.image.base run.bound = true)
    (ht : tableLow lay = true) (hb : run.image.base < 2 ^ 63) {cell : BitVec 64} {off : Nat} {m : MachineData} :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Observed e bs lay calls run →
    Contracts rt S (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat)) cell off →
    ModelMem bs lay (calls e).pc run σ m →
    EntryImg (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))
      (hostWorkerCell (BitVec.ofNat 64 (modelAddr run.image.base run.fsBase.toNat))) hostScratchOff L M Lv n e.unit R
      buf cap σ m →
    P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap :=
  P03P_of_checks hf hok hc ⟨elf, hp, hby, hh, hph⟩
    (linkedRuntimeInstance_of_check hok hp hX hi) ht hb

theorem P03P_noRuntime {e : Entry} {bs : ByteArray} {lay : X64ElfLayout} {calls : Entry → CallSite}
    {X : List (FlatSec Instr ConstExpr)} {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat}
    {rt : Runtime} {σ : RtState} {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : P03P e bs lay calls X hX run S n rt σ L M Lv R buf cap) :
    P03P e bs lay calls X hX run S n noRuntime σ L M Lv R buf cap := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, -, r⟩ := h
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    tlsPairCorrespondence_noRuntime _ _ _, r⟩

#print axioms P02_iff
#print axioms P03P_of_P03
#print axioms P03P_of_checks
#print axioms P03P_of_runs
#print axioms P03P_noRuntime

end Wave0.Cert.Proposed
