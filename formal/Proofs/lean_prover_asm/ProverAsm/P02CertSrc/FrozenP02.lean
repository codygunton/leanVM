module

public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.SitesFast
public import ProverAsm.P02CertSrc.LinkedPlacesImg
public import ProverAsm.P02CertSrc.OldHost
public import ProverAsm.P02CertSrc.OldParts
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import Bridge.ProverAsm.StatementX64.FunctionsMore
import ProverAsm.P02CertSrc.PairSites
import ProverAsm.P02CertSrc.PairRefines
import ProverAsm.Runtime.X64.CutTables
public import ProverAsm.Runtime.X64.TlsPairCheck
import ProverAsm.Heavy

/-!
# The frozen `P02`, as a definition, and what the certificate gives of it

`Frozen.P02` is the text of `P02` (`docs/ai/prover-fv/drafts/wave0/Host.lean:293-322`, sha `79892900d746`), clause by clause, with the old checker itself: `pinnedSpec`, `checkLinkedElfX64`, `verifyX64Elf`,
`x64ExtEdgesOk`, `x64GotEvidenceOk`, `mkX64HostExt`, `X64ElfSpec`, `X64ElfLayout` and `RelroItem` are the definitions of the held tree `e584b425c5`, copied in `OldElf.lean`, `OldMatch.lean`, `OldChecker.lean`, `OldSpec.lean`.
`OldSpec.lean` says what of the specification is main's and not the held tree's: seven more functions and one more outside name.

`p02_of_facts` derives it from `LinkedFileFacts` and the two entry calls, for the layout `layOld` (each object at the certificate's address of its label) and any further sections `X`. **Each clause that it does not prove is a hypothesis with its own name.**

- Proved here or in the files above: `PinnedEntries`, the import slots (`got_of_facts`), `ET_DYN`, immediate binding, `PT_INTERP`, `CodePlacedAt`, the two alignments of the executor, the static of 664 bytes, every label of the old label
  table, one pinned thread-local pair, the two sites, both entry calls.
- One hypothesis on the old checker: `h_search`. It gives the clauses `verifyX64Elf`, `x64ExtEdgesOk` and `x64GotEvidenceOk` (`OldParts.lean`); the last follows from `LinkedFileFacts` too (`got_of_facts`). No kernel proof says that `h_search` holds. The old checker,
  compiled by Lean and run with this specification on the shipped file, returns a layout with 34 import slots.
- Hypotheses on the file: `h_places`, `h_tls`, `h_scratch`, `h_alias_relro`.
-/

namespace ProverAsm.P02CertSrc.Frozen

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.X64 ProverAsm.Contract.Prove.EntryImage
open OldElf (RelroItem LinkedTlsLayout linkedScratchOff)

@[expose] public section

/-- `Wave0.Host.Entry`: `drafts/wave0/Host.lean:32`. -/
inductive Entry where
  | prove | execute

/-- `drafts/wave0/Host.lean:35`. -/
def Entry.label : Entry → Label
  | .prove => ProverAsm.Statement.proveLabel
  | .execute => ProverAsm.Statement.executeLabel

/-- `drafts/wave0/Host.lean:28`. -/
abbrev pinnedSpec : OldElf.X64ElfSpec := OldElf.proverX64ElfSpec

/-- The relocated tables and the statics that the frozen `LinkedPlaces` names (`proverRelro`, `proverData` of the held tree). -/
abbrev proverRelro : List (Label × List RelroItem) := pinnedSpec.relroSecs
abbrev proverData : List (Label × List RelroItem) := pinnedSpec.dataSecs

/-- `drafts/wave0/Host.lean:46`. -/
def PinnedEntries : Prop :=
  (Entry.prove.label, ProverX64V3Clmul.Prove.LeanvmProverProve.code) ∈ pinnedSpec.codeFns ∧
  (Entry.execute.label, ProverX64V3Clmul.Prove.LeanvmProverExecute.code) ∈ pinnedSpec.codeFns

/-- `drafts/wave0/Host.lean:225`. -/
def CodePlacedAt [_root_.Host] (lay : OldElf.X64ElfLayout) : Prop :=
  ∀ i (hi : i < pinnedSpec.codeFns.length),
    let code := pinnedSpec.codeFns[i].2
    let sizes := NativeRustc.ElfWitness.instrSizeList code (lay.instrSizes.getD i [])
    ∃ k, Placed code k ∧
      _root_.Host.addrOf k = Int64.ofNat (lay.codeAddrs.getD i 0) ∧
      ∀ j (hj : j < code.length), NativeRustc.ElfWitness.sizedByLayout code[j] = true →
        _root_.Host.layout.size (k + j) = sizes.getD j 0

/-- `drafts/wave0/Host.lean:235`. -/
def NoFileAlias (elf : File) (a n : Nat) : Prop :=
  ∃ o, vaddrToFileOff elf.bytes elf.phdrs a n = some o ∧
    ∀ seg ∈ elf.loadSegments, seg.pFlags &&& PF_W ≠ 0 →
      elf.findLoadSegment a n ≠ some seg →
      o + n ≤ seg.pOffset ∨ seg.pOffset + seg.pFilesz ≤ o

/-- `drafts/wave0/Host.lean:243`. -/
structure CallSite where
  caller : Label
  pc : Nat

/-- `drafts/wave0/Host.lean:249`. -/
def EntryCall (elf : File) (lay : OldElf.X64ElfLayout) (e : Entry) (site : CallSite) : Prop :=
  ∃ v, (e.label, v) ∈ lay.labelTable pinnedSpec ∧
    ∃ s ∈ elf.symtab, s.name = site.caller ∧ s.shndx ≠ SHN_UNDEF ∧
      s.info &&& 0xF = STT_FUNC ∧ s.value ≤ site.pc ∧ site.pc + 5 ≤ s.value + s.size ∧
      elf.isExecNonWritable site.pc 5 = true ∧ elf.noRelasInRange site.pc 5 = true ∧
      ∃ bytes, elf.vaddrToSlice site.pc 5 = some bytes ∧
        NativeRustc.Binary.X64.decodeX64Instr bytes 0 site.pc =
          .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5)

/-- The two thread-local directives of an access, as Kraken reads them: held `formal/Bridge/ProverAsm/Statement/Runtime/Libc.lean:148`. -/
def tlsPair (ld : Label) : List Directive :=
  [.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })),
    .instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))]

/-- `drafts/wave0/Host.lean:260`. -/
def PinnedTlsPair [_root_.Host] (k : Nat) (ld : Label) : Prop :=
  ∃ f ∈ pinnedSpec.codeFns, ∃ base j, Placed f.2 base ∧ k = base + j ∧
    (f.2.drop j).take 2 = tlsPair ld

/-- **The relocated tables' and the statics' places**: `docs/ai/prover-fv/drafts/proof-b/LinkedPlaces/LinkedPlaces-1r4.patch`, the structure at the added lines of `StatementX64/Image.lean` (`@@ -106,12 +106,13`). -/
structure LinkedPlaces [Kraken.Labels] : Prop where
  near : ∀ t ∈ proverRelro, ∀ l, ProverAsm.P02CertSrc.PItem.rel32 l ∈ t.2 →
    (((Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec).setWidth 32).signExtend 64 =
      (Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec
  placed : ∀ t ∈ proverRelro, 0 < (Kraken.label! t.1).toBitVec.toNat ∧
    (Kraken.label! t.1).toBitVec.toNat % OldElf.tableAlign t.1 = 0 ∧
      (Kraken.label! t.1).toBitVec.toNat + (t.2.map OldElf.RelroItem.size).sum < 2 ^ 64
  apart : ∀ t ∈ proverRelro, ∀ t' ∈ proverRelro, t.1 ≠ t'.1 →
    Apart (Kraken.label! t.1).toBitVec (t.2.map OldElf.RelroItem.size).sum
      (Kraken.label! t'.1).toBitVec (t'.2.map OldElf.RelroItem.size).sum
  statics : ∀ t ∈ proverData, 0 < (Kraken.label! t.1).toBitVec.toNat

/-- `docs/ai/prover-fv/drafts/host-offsets/HO1-statement-on-et13-8.patch:28`. -/
def hostScratchOff [Kraken.Labels] : Nat := (addrOf ProverAsm.Runtime.scratchDtpoffLabel).toNat

/-- **`P02`**, `drafts/wave0/Host.lean:293-322`, word for word but for the namespace of the old checker. -/
def P02 (bs : ByteArray) (lay : OldElf.X64ElfLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt pinnedSpec X = true) : Prop :=
  PinnedEntries ∧ OldElf.checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay ∧
  OldElf.verifyX64Elf pinnedSpec bs lay = .ok () ∧
  OldElf.x64ExtEdgesOk pinnedSpec bs lay = true ∧ OldElf.x64GotEvidenceOk pinnedSpec bs lay = true ∧
  ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
    elf.ehdr.eType = ET_DYN ∧ elf.bindsNow = true ∧ (∃ p ∈ elf.phdrs, p.pType = PT_INTERP) ∧
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec lay X hX
    CodePlacedAt lay ∧ LinkedPlaces ∧ LinkedTlsLayout bs ∧ ExecutePlaceValueAligned 0 ∧
    ExecuteTableAligned 0 ∧
    (∃ (t : Label × List RelroItem) (v : Nat), (t, v) ∈ pinnedSpec.dataSecs.zip lay.dataAddrs ∧
      t.1 = ExecuteTableLabel ∧ (t.2.map OldElf.RelroItem.size).sum = 664) ∧
    linkedScratchOff bs = some hostScratchOff ∧
    (∀ (l : Label) v, (l, v) ∈ lay.labelTable pinnedSpec →
      Kraken.Labels.label? l = some (Int64.ofNat v)) ∧
    (∀ i, i < pinnedSpec.codeFns.length →
      NoFileAlias elf (lay.codeAddrs.getD i 0) (lay.instrSizes.getD i []).sum) ∧
    (∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip lay.rodataAddrs →
      NoFileAlias elf v t.2.length) ∧
    (∀ (t : Label × List RelroItem) v, (t, v) ∈ pinnedSpec.relroSecs.zip lay.relroAddrs →
      NoFileAlias elf v (t.2.map OldElf.RelroItem.size).sum) ∧
    (∃ k, PinnedTlsPair k ProverAsm.Runtime.scratchTlsIndexLabel) ∧
    (∀ k ld, PinnedTlsPair k ld →
      ∃ bytes, elf.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧
        OldElf.x64RelaxedTlsAt bytes 0 = true) ∧
    calls .prove ≠ calls .execute ∧ ∀ e, EntryCall elf lay e (calls e)

end

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs X : List (FlatSec Instr ConstExpr)} {k top : Nat} {order : List Label}

private theorem zip_fs : ∀ l : List FnAt, ((l.map (·.1)).zip (l.map (·.2.1))).zip (l.map (·.2.2)) = l.map fun f ↦ ((f.1, f.2.1), f.2.2) :=
  fun l ↦ by induction l <;> simp_all

private theorem zip_mem {α β : Type} {g : α → β} : ∀ {l : List α} {m : List β}, m = l.map g → ∀ {t : α}, t ∈ l → (t, g t) ∈ l.zip m
  | t' :: l, _, rfl, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (zip_mem (l := l) rfl h)

private theorem codeFns_eq (F : LinkedFileFacts bs fs ts Xs k top) : pinnedSpec.codeFns = fs.map (·.1) := F.functions.symm

private theorem zip_of {α β : Type} {g : α → β} : ∀ {l : List α} {t : α} {v : β}, (t, v) ∈ l.zip (l.map g) → t ∈ l ∧ v = g t
  | a :: l, t, v, h => by
    rcases List.mem_cons.mp h with e | h
    · cases e
      exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (zip_of h).1, (zip_of h).2⟩

/-- Each pinned function begins with a label, and has an instruction. -/
private theorem heads : (proverFunctions ++ proverFunctionsMore).all (fun f ↦ (match f.2 with | .label _ :: _ => true | _ => false) && f.2.any fun | .instr _ => true | _ => false) = true := by
  decide +kernel

theorem head_each : ∀ f ∈ proverFunctions ++ proverFunctionsMore, ∃ l ds, f.2 = .label l :: ds := fun f hf ↦ by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp heads f hf)).1
  split at h
  · next l ds e => exact ⟨l, ds, e⟩
  · cases h

theorem code_each {g : FnAt} : g.1 ∈ proverFunctions ++ proverFunctionsMore → hasCode (fnSec g) = true := fun h ↦
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp heads _ h)).2

theorem relocs_of {f : File} {adr : Label → Option Nat} {I : Image} (h : imageOk f adr I = true) : relocsOk f = true := by
  unfold imageOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- The code sections of the old layout. -/
private theorem code_secs (F : LinkedFileFacts bs fs ts Xs k top) : (pinnedSpec.codeFns.zip (layOld fs ts Xs order).codeAddrs).zip (layOld fs ts Xs order).instrSizes =
    fs.map fun f ↦ ((f.1, f.2.1), f.2.2) := by
  rw [codeFns_eq F]
  exact zip_fs fs

private theorem code_mem (F : LinkedFileFacts bs fs ts Xs k top) {g : FnAt} (hg : g ∈ fs) : fnSec g ∈ (layOld fs ts Xs order).rawSectionsExt pinnedSpec X := by
  unfold OldElf.X64ElfLayout.rawSectionsExt OldElf.X64ElfLayout.rawSections
  rw [code_secs F, List.map_map]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))

/-- In the certificate's own host each label of the layout is at its address. -/
theorem main_label (hM : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) {s : FlatSec Instr ConstExpr} (hs : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) Xs)
    {j : Nat} {l : Label} (hj : s.prog[j]? = some (.label l)) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hM
    Kraken.label! l = Int64.ofNat (s.vaddr + secOffset s j) := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hM
  obtain ⟨m, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf hM hs
  exact (hP.label hj).trans (ha j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hj).1))

/-- One label has one address in the certificate's layout, up to `2 ^ 64`. -/
theorem addr_unique (F : LinkedFileFacts bs fs ts Xs k top) {s : FlatSec Instr ConstExpr} (hs : s ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) Xs)
    {j : Nat} {l : Label} (hj : s.prog[j]? = some (.label l)) {v : Nat} (hv : layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some v) :
    Int64.ofNat (s.vaddr + secOffset s j) = Int64.ofNat v := by
  obtain ⟨⟨s', hs', j', hj', rfl⟩, -⟩ := layoutAddr_at hv
  exact (main_label F.layout.1 hs hj).symm.trans (main_label F.layout.1 hs' hj')

/-- **Every entry of the old label table is a label of the old host, at its address.** -/
theorem labels_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    ∀ (l : Label) v, (l, v) ∈ (layOld fs ts Xs order).labelTable pinnedSpec → Kraken.Labels.label? l = some (Int64.ofNat v) := by
  intro l v h
  rcases old_table hX h with ⟨x, hx, h⟩ | h
  · rw [code_secs F] at hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj⟩ := programLabels_mem _ _ _ _ h
    have hv : layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some v := by
      refine beq_iff_eq.mp (List.all_eq_true.mp F.layout.2.2 (l, v) ?_)
      unfold X64ElfLayout.labelTable specOf layOf
      dsimp only
      rw [zip_fs, List.flatMap_map]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, h⟩))
    have hj : (fnSec g).prog[j]? = some (.label l) := hj
    exact (old_label hX (code_mem F hg) hj).trans
      (congrArg some (addr_unique F (by rw [raw_secs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) hj hv))
  · exact h

theorem sized_getD : ∀ (p : _root_.Program) (szs : List Nat) (j : Nat) (hj : j < p.length) (hj' : j < (instrSizeList p szs).length), sizedByLayout p[j] = true →
    directiveBytes p[j] (instrSizeList p szs)[j] = (instrSizeList p szs).getD j 0
  | [], _, _, hj, _, _ => by cases hj
  | d :: ds, szs, 0, _, _, h => by
    have h : sizedByLayout d = true := h
    show directiveBytes d _ = _
    cases szs <;> cases d <;> first | (cases h; done) | simp [instrSizeList, sizedByLayout, directiveBytes]
  | d :: ds, szs, j + 1, hj, hj', h => by
    cases szs with
    | nil => exact sized_getD ds [] j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj') h
    | cons s ss =>
      unfold instrSizeList at hj' ⊢
      split at hj' <;> rename_i c <;> simp only [c, ite_true, ite_false, Bool.false_eq_true] at hj' ⊢ <;>
        exact sized_getD ds _ j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj') h

/-- **Each pinned function is placed in the old host**, with its address and the sizes of its instructions. -/
theorem placed_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    CodePlacedAt (layOld fs ts Xs order) := by
  intro i hi
  have hl : i < fs.length := by
    rw [codeFns_eq F, List.length_map] at hi
    exact hi
  have e1 : pinnedSpec.codeFns[i] = fs[i].1 := by
    have : pinnedSpec.codeFns[i]? = some fs[i].1 := by rw [codeFns_eq F, List.getElem?_map, List.getElem?_eq_getElem hl]; rfl
    exact (List.getElem?_eq_some_iff.mp this).2
  have e2 : (layOld fs ts Xs order).instrSizes.getD i [] = fs[i].2.2 := by
    show (fs.map (·.2.2)).getD i [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl
  have e3 : (layOld fs ts Xs order).codeAddrs.getD i 0 = fs[i].2.1 := by
    show (fs.map (·.2.1)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl
  dsimp only
  rw [e2, e3]
  obtain ⟨m, hP, ha, hs⟩ := old_placed (X := X) hX (code_mem F (List.getElem_mem hl))
  have hP : @Placed (OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX) fs[i].1.2 m := hP
  refine ⟨m, by rw [e1]; exact hP, ?_, ?_⟩
  · have := ha 0 (Nat.zero_le _)
    rw [secOffset_zero] at this
    exact this
  · simp only [e1]
    intro j hj hd
    have hj' : j < (instrSizeList fs[i].1.2 fs[i].2.2).length := by rw [len_sizes]; exact hj
    exact (hs j hj hj').trans (sized_getD _ _ j hj hj' hd)

/-- **A label of the certificate's layout and of the old label table has one address in the two hosts.** -/
theorem addr_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) {l : Label}
    (hl : l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs)) (ht : (l, certAddr fs ts Xs l) ∈ (layOld fs ts Xs order).labelTable pinnedSpec) :
    @addrOf (@instLabelsOfHost (OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX)) l =
      @addrOf (@instLabelsOfHost (mkX64HostExt (specOf fs ts) (layOf fs ts) Xs F.layout.1)) l := by
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨a, ha, e, -⟩ := F.bound hf hl
  obtain ⟨⟨s, hs, j, hj, rfl⟩, -⟩ := layoutAddr_at ha
  have h1 := labels_of_facts F hX l _ ht
  have h2 := main_label F.layout.1 hs hj
  rw [e] at h1
  unfold addrOf
  exact congrArg Int64.toBitVec ((@Kraken.Labels.label!_of_label? (@instLabelsOfHost (OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX)) _ _ h1).trans h2.symm)

/-- The static of `bounded_dlog`: 664 bytes. -/
theorem table664_mem : ∃ t ∈ pinnedSpec.dataSecs, t.1 = ExecuteTableLabel ∧ (t.2.map OldElf.RelroItem.size).sum = 664 := by
  have h : (ProverAsm.P02CertSrc.pinnedData[9]?.any fun t ↦ t.1 == ExecuteTableLabel && Nat.beq (t.2.map OldElf.RelroItem.size).sum 664) = true := by decide +kernel
  obtain ⟨t, ht, h⟩ := any_some h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨t, List.mem_of_getElem? ht, beq_iff_eq.mp h1, Nat.eq_of_beq_eq_true h2⟩

theorem place_mem : ∃ t ∈ pinnedSpec.rodataSecs, t.1 = ".LCPI195_0" := by
  have h : (ProverAsm.Statement.X64.proverConstants0[11]?.any fun t ↦ t.1 == ".LCPI195_0") = true := by decide +kernel
  obtain ⟨t, ht, h⟩ := any_some h
  refine ⟨t, List.mem_append_left _ (List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 36) rfl, List.mem_append_left _ (List.mem_of_getElem? ht)⟩)), beq_iff_eq.mp h⟩

/-- `bounded_dlog` names its static. -/
theorem table_label (F : LinkedFileFacts bs fs ts Xs k top) : ExecuteTableLabel ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) :=
  F.code_label (List.mem_append_left _ (List.mem_of_getElem? (i := 141) (a := (ProverX64V3Clmul.Execute.HintsBoundedDlog.entryLabel, ProverX64V3Clmul.Execute.HintsBoundedDlog.code)) rfl)) (by decide +kernel)

/-- **The two alignments that the executor needs, in the old host.** -/
theorem aligned_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    ExecutePlaceValueAligned 0 ∧ ExecuteTableAligned 0 := by
  obtain ⟨hM, -, h1, h2⟩ := F.places
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨t, ht, e⟩ := place_mem
  have m1 : (t, certAddr fs ts Xs t.1) ∈ pinnedSpec.rodataSecs.zip (layOld fs ts Xs order).rodataAddrs := zip_mem layOld_rodata ht
  obtain ⟨t', ht', e', -⟩ := table664_mem
  have m2 : (t', certAddr fs ts Xs t'.1) ∈ pinnedSpec.dataSecs.zip (layOld fs ts Xs order).dataAddrs := zip_mem layOld_data ht'
  have p1 := rodata_table m1
  have p2 := data_table m2
  dsimp only at p1 p2
  rw [e] at p1
  rw [e'] at p2
  obtain ⟨a, -, ha⟩ := F.wholes f hf t ht
  obtain ⟨⟨s, hs, j, hj, -⟩, -⟩ := layoutAddr_at ha
  rw [e] at hj
  have q1 := addr_of_facts F hX (List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩⟩) p1
  have q2 := addr_of_facts F hX (table_label F) p2
  unfold ExecutePlaceValueAligned at h1 ⊢
  unfold ExecuteTableAligned at h2 ⊢
  rw [q1, q2]
  exact ⟨h1, h2⟩

/-- A pinned function with an access to `SCRATCH`, at its directive 14. -/
theorem scratch_fn : (ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.entryLabel, ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code) ∈ pinnedSpec.codeFns :=
  List.mem_append_left _ (List.mem_of_getElem? (i := 340) rfl)

/-- **A pinned access to the scratch, in the old host.** -/
theorem pair_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    ∃ k, PinnedTlsPair k ProverAsm.Runtime.scratchTlsIndexLabel := by
  have hm := scratch_fn
  have hm' := hm
  rw [codeFns_eq F] at hm'
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm'
  obtain ⟨m, hP, -⟩ := old_placed hX (code_mem F hg)
  have hP : @Placed (OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX) g.1.2 m := hP
  rw [e] at hP
  exact ⟨m + 14, _, hm, m, 14, hP, rfl, rfl⟩

/-- An entry of the pinned functions begins with its label, so its address is in the old label table. -/
theorem entry_table (F : LinkedFileFacts bs fs ts Xs k top) {l : Label} {ds : _root_.Program} (hm : (l, .label l :: ds) ∈ pinnedSpec.codeFns) {v : Nat}
    (hv : (l, v) ∈ (layOf fs ts).labelTable (specOf fs ts)) : (l, v) ∈ (layOld fs ts Xs order).labelTable pinnedSpec := by
  rw [codeFns_eq F] at hm
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
  have hl : g.1.2 = .label l :: ds := by rw [e]
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp F.layout.2.2 _ (head_table (ts := ts) hg hl))
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp F.layout.2.2 _ hv)
  obtain rfl : g.2.1 = v := Option.some.inj (h1.symm.trans h2)
  refine code_table (x := ((g.1, g.2.1), g.2.2)) (by rw [code_secs F]; exact List.mem_map.mpr ⟨g, hg, rfl⟩) ?_
  dsimp only
  rw [hl]
  exact List.mem_cons_self

/-! ## No writable segment over the same file bytes -/

/-- **A range in a segment that is not writable has no writable alias.** -/
theorem alias_of {f : File} (hn : ProverAsm.P02CertSrc.NoFileAlias f) {a n : Nat} {p : Phdr} (h : f.findLoadSegment a n = some p) (hw : (p.pFlags &&& PF_W == 0) = true) : NoFileAlias f a n := by
  refine ⟨p.pOffset + (a - p.pVaddr), ?_, fun q hq hqw _ ↦ ?_⟩
  · unfold File.findLoadSegment File.loadSegments at h
    unfold vaddrToFileOff
    dsimp only
    rw [h]
  · have := hn a n p h hw q hq (bne_iff_ne.mpr hqw)
    omega

/-- **No writable alias of the code.** -/
theorem alias_code (F : LinkedFileFacts bs fs ts Xs k top) {f : File} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {g : FnAt} (hg : g ∈ fs) : NoFileAlias f g.2.1 g.2.2.sum := by
  have hs : (fnSec g).byteLen = g.2.2.sum := by
    show g.2.2.foldl (· + ·) 0 = _
    rw [List.sum_eq_foldl_nat]
  by_cases hc : hasCode (fnSec g) = true
  · have h := (F.code f hf _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) hc).1
    rw [hs] at h
    unfold File.isExecNonWritable File.vaddrFlags at h
    cases e : f.findLoadSegment g.2.1 g.2.2.sum with
    | none => rw [show (fnSec g).vaddr = g.2.1 from rfl, e] at h; cases h
    | some p =>
      rw [show (fnSec g).vaddr = g.2.1 from rfl, e] at h
      exact alias_of (F.noalias f hf) e (Bool.and_eq_true_iff.mp h).2
  · exact absurd (code_each (by rw [← F.functions]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)) hc

theorem alias_code_old (F : LinkedFileFacts bs fs ts Xs k top) {f : File} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) :
    ∀ i, i < pinnedSpec.codeFns.length → NoFileAlias f ((layOld fs ts Xs order).codeAddrs.getD i 0) ((layOld fs ts Xs order).instrSizes.getD i []).sum := by
  intro i hi
  have hl : i < fs.length := by
    rw [codeFns_eq F, List.length_map] at hi
    exact hi
  rw [show (layOld fs ts Xs order).codeAddrs.getD i 0 = fs[i].2.1 by
      show (fs.map (·.2.1)).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]; rfl,
    show (layOld fs ts Xs order).instrSizes.getD i [] = fs[i].2.2 by
      show (fs.map (·.2.2)).getD i [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]; rfl]
  exact alias_code F hf (List.getElem_mem hl)

/-- **No writable alias of a read-only table.** -/
theorem alias_rodata (F : LinkedFileFacts bs fs ts Xs k top) {f : File} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {t : Label × List UInt8} (ht : t ∈ pinnedSpec.rodataSecs) :
    ∃ v, layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1 = some v ∧ NoFileAlias f v t.2.length := by
  obtain ⟨v, hw, hv⟩ := F.wholes f hf t ht
  refine ⟨v, hv, ?_⟩
  have h := hw.readOnly
  unfold File.isReadOnly File.vaddrFlags at h
  cases e : f.findLoadSegment v t.2.length with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    exact alias_of (F.noalias f hf) e (Bool.and_eq_true_iff.mp h).2

theorem alias_rodata_old (F : LinkedFileFacts bs fs ts Xs k top) {f : File} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) :
    ∀ (t : Label × List UInt8) v, (t, v) ∈ pinnedSpec.rodataSecs.zip (layOld fs ts Xs order).rodataAddrs → NoFileAlias f v t.2.length := by
  intro t v h
  rw [layOld_rodata] at h
  obtain ⟨ht, e⟩ := zip_of h
  obtain ⟨a, ha, hn⟩ := alias_rodata F hf ht
  obtain rfl : v = a := by rw [e, certAddr, ha]; rfl
  exact hn

/-! ## The linker's 12 bytes at each thread-local access -/

/-- The functions are placed, each directive at its address of the certificate. -/
@[expose] def FnsPlaced [_root_.Host] (fs : List FnAt) : Prop :=
  ∀ g ∈ fs, ∃ k, Placed g.1.2 k ∧ ∀ j ≤ g.1.2.length, _root_.Host.addrOf (k + j) = Int64.ofNat (g.2.1 + secOffset (fnSec g) j)

theorem old_places (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    FnsPlaced fs := fun g hg ↦ by
  obtain ⟨m, hP, ha, -⟩ := old_placed hX (code_mem F hg)
  exact ⟨m, hP, ha⟩

/-- A part of a range that a segment has is what the segment has there. -/
theorem slice_part {f : File} (hd : f.loadSegmentsDisjoint = true) {a n o m : Nat} {s : ByteArray} (hs : f.vaddrToSlice a n = some s) (hm : 0 < m) (h : o + m ≤ n) :
    f.vaddrToSlice (a + o) m = some (s.extract o (o + m)) := by
  unfold File.vaddrToSlice at hs ⊢
  cases hp : f.findLoadSegment a n with
  | none => rw [hp] at hs; cases hs
  | some p =>
    rw [hp] at hs
    unfold File.findLoadSegment at hp
    have pm := List.mem_of_find?_eq_some hp
    have pc := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pc
    have hq : f.findLoadSegment (a + o) m = some p := by
      cases hq : f.findLoadSegment (a + o) m with
      | none =>
        unfold File.findLoadSegment at hq
        have := List.find?_eq_none.mp hq p pm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        omega
      | some q =>
        unfold File.findLoadSegment at hq
        have qc := List.find?_some hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at qc
        rw [seg_unique hd pm (List.mem_of_find?_eq_some hq) (x := a + o) (y := a + o) (by omega) (by omega) (by omega) (by omega) rfl]
    rw [hq]
    unfold sliceBytes at hs ⊢
    dsimp only at hs ⊢
    rw [ite_eq_left (by omega)] at hs ⊢
    obtain rfl := Option.some.inj hs
    rw [ByteArray.extract_extract]
    congr 2 <;> omega

private theorem relaxed_at {s : ByteArray} (h : s.data.toList = relaxedBytes) : OldElf.x64RelaxedTlsAt s 0 = true := by
  obtain ⟨⟨l⟩⟩ := s
  obtain rfl : l = relaxedBytes := h
  decide +kernel

/-- **At each pinned thread-local access the file has the linker's 12 bytes.** `hw`: in each pinned function, each half of an access has the other half beside it (`Code.pairs_whole` of the certificate, a test of the pinned code alone). -/
theorem pair_bytes [_root_.Host] (F : LinkedFileFacts bs fs ts Xs k top) {f : File} (hf : NativeRustc.Binary.Elf64.parse bs = .ok f)
    (hw : ∀ g ∈ fs, TlsPair.pairsWhole g.1.2 = true) (hH : FnsPlaced fs) :
    ∀ k ld, PinnedTlsPair k ld → ∃ bytes, f.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧ OldElf.x64RelaxedTlsAt bytes 0 = true := by
  rintro _ ld ⟨fn, hfn, base, j, hP, rfl, ht⟩
  rw [codeFns_eq F] at hfn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
  have h0 : g.1.2[j]? = (accessPair ld)[0]? := by
    have := congrArg (·[0]?) ht
    simpa [List.getElem?_take, tlsPair, accessPair] using this
  have h1 : g.1.2[j + 1]? = (accessPair ld)[1]? := by
    have := congrArg (·[1]?) ht
    simpa [List.getElem?_take, tlsPair, accessPair] using this
  have hl : ld.endsWith "@TLSLD" = true := by
    have := (TlsPair.pairsWhole_sound (hw g hg)).2 j
    rw [h0, h1] at this
    simpa [accessPair, TlsPair.isTlsLea, TlsPair.isTlsCall] using this
  obtain ⟨m, hm, ha⟩ := hH g hg
  obtain ⟨l, ds, hd⟩ := head_each _ (show g.1 ∈ proverFunctions ++ proverFunctionsMore by rw [← F.functions]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hb : base = m := by
    have e1 := hP.2 0 (by rw [hd]; exact Nat.succ_pos _)
    have e2 := hm.2 0 (by rw [hd]; exact Nat.succ_pos _)
    simp only [hd, List.getElem_cons_zero] at e1 e2
    exact Option.some.inj (e1.symm.trans e2)
  subst hb
  have hj : j < g.1.2.length := (List.getElem?_eq_some_iff.mp h0).1
  have hs : fnSec g ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) Xs := by rw [raw_secs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hS := F.code f hf (fnSec g) (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? h0, rfl⟩)
  obtain ⟨-, -, -, -, -, hr⟩ := hS.pair_site F.layout.1 hs hl h0
  obtain ⟨-, -, s, -, hv, -⟩ := (id hS : SecCode _ _ _)
  have hr := hr s hv
  have hz := slice_size hv
  have ho : secOffset (fnSec g) j + 12 ≤ (fnSec g).byteLen := by
    have := congrArg List.length hr
    rw [Array.length_toList] at this
    have e : (s.extract (secOffset (fnSec g) j) (secOffset (fnSec g) j + 12)).data.size = min (secOffset (fnSec g) j + 12) s.size - secOffset (fnSec g) j := ByteArray.size_extract
    rw [e, hz] at this
    have : min (secOffset (fnSec g) j + 12) (fnSec g).byteLen - secOffset (fnSec g) j = 12 := this
    omega
  have hlt := section_lt F.layout.1 hs
  have hva : (fnSec g).vaddr = g.2.1 := rfl
  have hd : f.loadSegmentsDisjoint = true := (Bool.and_eq_true_iff.mp (relocs_of (F.images f hf).1)).2
  refine ⟨_, ?_, relaxed_at hr⟩
  rw [ha j (Nat.le_of_lt hj), Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact slice_part hd hv (by omega) ho

/-- **The frozen `P02` from the certificate.** `F` is the end statement (`LinkedFileFacts`), `hcalls` the two entry calls (`Cert.entry_calls`, which is proved), `hdist` that the two nominated sites differ (`Cert.calls_distinct`), `hw` that each half of a thread-local access has the other beside it (`Code.pairs_whole`), `ho` that
`order` lists the 34 import slots (the old search finds them in the order of the code). `hX` is the frozen text's own: with `X = []` it follows from `h_search` (`structural_of_verify`). Each hypothesis `h_...` is a clause that nothing here proves. -/
theorem p02_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (calls : Entry → CallSite) (ho : order.Perm OldElf.proverGotSyms)
    (hX : (layOld fs ts Xs order).structuralOkExt pinnedSpec X = true)
    (hcalls : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ e : Entry,
      ProverAsm.P02CertSrc.EntryCall f (layOf fs ts) (specOf fs ts) e.label (calls e).caller (calls e).pc)
    (hdist : calls .prove ≠ calls .execute)
    (h_search : OldElf.checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok (layOld fs ts Xs order))
    (h_places : letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
      LinkedPlaces)
    (h_tls : letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
      LinkedTlsLayout bs)
    (h_scratch : letI : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
      linkedScratchOff bs = some hostScratchOff)
    (h_alias_relro : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ (t : Label × List RelroItem) v,
      (t, v) ∈ pinnedSpec.relroSecs.zip (layOld fs ts Xs order).relroAddrs → NoFileAlias f v (t.2.map OldElf.RelroItem.size).sum)
    (hw : ∀ g ∈ fs, TlsPair.pairsWhole g.1.2 = true) :
    P02 bs (layOld fs ts Xs order) calls X hX := by
  obtain ⟨f, hf, -, -⟩ := F.parse
  have hd := F.dynamic f hf
  obtain ⟨t, ht, e1, e2⟩ := table664_mem
  refine ⟨⟨List.mem_append_left _ F.entries.1, List.mem_append_left _ F.entries.2⟩, h_search, verify_of_search h_search, ext_of_verify (verify_of_search h_search) (by rw [pinnedSpec, OldElf.proverX64ElfSpec]), got_of_facts F ho, f, hf, hd.1, hd.2.1, F.interp f hf,
    placed_of_facts F hX, h_places, h_tls, (aligned_of_facts F hX).1, (aligned_of_facts F hX).2, ⟨t, certAddr fs ts Xs t.1, ?_, e1, e2⟩, h_scratch, labels_of_facts F hX,
    alias_code_old F hf, alias_rodata_old F hf, h_alias_relro f hf, pair_of_facts F hX, ?_, hdist, ?_⟩
  · exact zip_mem layOld_data ht
  · let host : _root_.Host := OldElf.mkX64HostExt pinnedSpec (layOld fs ts Xs order) X hX
    exact pair_bytes F hf hw (old_places F hX)
  · intro e
    obtain ⟨v, hv, s, hs, hr⟩ := hcalls f hf e
    refine ⟨v, ?_, s, hs, hr⟩
    cases e
    · exact entry_table F (List.mem_append_left _ F.entries.1) hv
    · exact entry_table F (List.mem_append_left _ F.entries.2) hv

end

#guard_axioms p02_of_facts

end ProverAsm.P02CertSrc.Frozen
