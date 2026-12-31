module

public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.SitesFast
public import ProverAsm.P02CertSrc.LinkedPlacesImg
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import Bridge.ProverAsm.StatementX64.FunctionsMore
import ProverAsm.Heavy

/-!
# The frozen `P02`, as a definition, and what the certificate gives of it

`Frozen.P02` is the text of `P02` (`docs/ai/prover-fv/drafts/wave0/Host.lean:293-322`, sha `79892900d746`) clause by clause. Main cannot state it as it is: main's `X64ElfSpec` and `X64ElfLayout` have no
`relroSecs`, `dataSecs`, `extGotSyms`, `pltSyms`, `relroAddrs`, `dataAddrs`, `dtpoffAddrs`, and main lacks `pinnedSpec`, `x64ExtEdgesOk`, `x64GotEvidenceOk`, `RelroItem`, `LinkedPlaces`, `LinkedTlsLayout`,
`linkedScratchOff`, `PinnedTlsPair`, `x64RelaxedTlsAt`, `CodePlacedAt`, `NoFileAlias` of three arguments and `EntryCall` of the frozen form. Here:

- `FrozenSpec` and `FrozenLayout` are main's two types with the missing fields beside them (`BinaryBridge.lean:297-330`, `:57-66` of the held checker tree `e584b425c5`, which the frozen text names). Wherever the frozen text hands `pinnedSpec` or `lay` to main's function (`mkX64HostExt`, `structuralOkExt`), the port hands it the main part, `.toX64ElfSpec`, `.toX64ElfLayout`: **the type changed**, so the host is the one of main's part.
- The names that main lacks are defined as in the held tree (file and line in each docstring), except the four functions of the held checker whose bodies are the checker of the held tree itself (`verifyX64Elf`, `checkLinkedElfX64` on the held spec, `x64ExtEdgesOk`, `x64GotEvidenceOk`): they are fields of `FrozenChecks`, i.e. *parameters*, because their definitions need the held spec's other fields and `File.pltStubCheck`, `File.loaderSlotCheck`, `x64FuncExtEdgesCheck` (about 400 lines of the held checker), none of which main has. A clause that speaks of them is a hypothesis of `p02_of_facts`.
- `p02_of_facts` derives `Frozen.P02` from `LinkedFileFacts` and the two entry calls; **each clause that it does not prove is a hypothesis with its own name** (`h_...`).
-/

namespace ProverAsm.P02CertSrc.Frozen

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement (tableAlign)

@[expose] public section

/-- `Wave0.Host.Entry`: `drafts/wave0/Host.lean:32`. -/
inductive Entry where
  | prove | execute

/-- `drafts/wave0/Host.lean:35`. -/
def Entry.label : Entry → Label
  | .prove => ProverAsm.Statement.proveLabel
  | .execute => ProverAsm.Statement.executeLabel

/-- `RelroItem`: held tree `e584b425c5`, `formal/Bridge/Elf/X64/BinaryBridge.lean:270`. -/
inductive RelroItem where
  | bytes (bs : List UInt8)
  | sym (l : Label)
  | rel32 (l : Label)

/-- `RelroItem.size`: held `BinaryBridge.lean:458`. -/
def RelroItem.size : RelroItem → Nat
  | .bytes bs => bs.length
  | .sym _ => 8
  | .rel32 _ => 4

/-- **Main's `X64ElfSpec` with the fields of the held one that it lacks** (held `BinaryBridge.lean:297-330`): the relocated tables, the statics, the GOT symbols that the loader fills and the stubs. -/
structure FrozenSpec extends X64ElfSpec where
  checkExtTargets : Bool := false
  extGotSyms : List Label := []
  pltSyms : List Label := []
  relroSecs : List (Label × List RelroItem) := []
  dataSecs : List (Label × List RelroItem) := []

/-- **Main's `X64ElfLayout` with the addresses of the relocated tables, of the statics and of the `@DTPOFF` windows** (held `BinaryBridge.lean:57-66` and `:542`). -/
structure FrozenLayout extends X64ElfLayout where
  relroAddrs : List Nat
  dataAddrs : List Nat
  dtpoffAddrs : List (Label × Nat)

/-- `X64ElfLayout.labelTable` of the held tree, `BinaryBridge.lean:542-551`: main's table, then the relocated tables, the statics and the `@DTPOFF` windows. -/
def FrozenLayout.labelTable (spec : FrozenSpec) (lay : FrozenLayout) : List (Label × Nat) :=
  lay.toX64ElfLayout.labelTable spec.toX64ElfSpec ++
    (spec.relroSecs.zip lay.relroAddrs).map (fun (rt, va) => (rt.1, va)) ++
    (spec.dataSecs.zip lay.dataAddrs).map (fun (dt, va) => (dt.1, va)) ++ lay.dtpoffAddrs

/-- `drafts/wave0/Host.lean:46`. -/
def PinnedEntries (pinnedSpec : FrozenSpec) : Prop :=
  (Entry.prove.label, ProverX64V3Clmul.Prove.LeanvmProverProve.code) ∈ pinnedSpec.codeFns ∧
  (Entry.execute.label, ProverX64V3Clmul.Prove.LeanvmProverExecute.code) ∈ pinnedSpec.codeFns

/-- `drafts/wave0/Host.lean:225`. -/
def CodePlacedAt [_root_.Host] (pinnedSpec : FrozenSpec) (lay : FrozenLayout) : Prop :=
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

/-- `STT_FUNC` (`st_info & 0xF`): main has no name for it. -/
def STT_FUNC : UInt8 := 2

/-- `drafts/wave0/Host.lean:249`. -/
def EntryCall (pinnedSpec : FrozenSpec) (elf : File) (lay : FrozenLayout) (e : Entry) (site : CallSite) : Prop :=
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
def PinnedTlsPair [_root_.Host] (pinnedSpec : FrozenSpec) (k : Nat) (ld : Label) : Prop :=
  ∃ f ∈ pinnedSpec.codeFns, ∃ base j, Placed f.2 base ∧ k = base + j ∧
    (f.2.drop j).take 2 = tlsPair ld

/-- `data16 data16 data16 mov %fs:0, %rax`: held `formal/Bridge/Elf/Binary/DecodeX64.lean:1368`. -/
def x64RelaxedTlsBytes : List UInt8 := [0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]

/-- Held `DecodeX64.lean:1373`. -/
def x64RelaxedTlsAt (bs : ByteArray) (off : Nat) : Bool :=
  (List.range 12).all fun i => readU8 bs (off + i) == x64RelaxedTlsBytes[i]?

/-- **The relocated tables' and the statics' places**: `docs/ai/prover-fv/drafts/proof-b/LinkedPlaces/LinkedPlaces-1r4.patch`, the structure at the added lines of `StatementX64/Image.lean` (`@@ -106,12 +106,13`). -/
structure LinkedPlaces [Kraken.Labels] (proverRelro proverData : List (Label × List RelroItem)) : Prop where
  near : ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 →
    (((Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec).setWidth 32).signExtend 64 =
      (Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec
  placed : ∀ t ∈ proverRelro, 0 < (Kraken.label! t.1).toBitVec.toNat ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 ∧
      (Kraken.label! t.1).toBitVec.toNat + (t.2.map RelroItem.size).sum < 2 ^ 64
  apart : ∀ t ∈ proverRelro, ∀ t' ∈ proverRelro, t.1 ≠ t'.1 →
    Apart (Kraken.label! t.1).toBitVec (t.2.map RelroItem.size).sum
      (Kraken.label! t'.1).toBitVec (t'.2.map RelroItem.size).sum
  statics : ∀ t ∈ proverData, 0 < (Kraken.label! t.1).toBitVec.toNat

/-- Held `formal/Bridge/Elf/X64/BinaryBridge.lean:98`. -/
def x64PhdrTypeVaMemAlign (elfBytes : ByteArray) (f : File) (i : Nat) : Option (UInt32 × Nat × Nat × Nat) := do
  let base := f.ehdr.ePhoff + i * f.ehdr.ePhentsize
  let t ← readU32LE elfBytes base
  let va ← readU64LE elfBytes (base + 16)
  let msz ← readU64LE elfBytes (base + 40)
  let al ← readU64LE elfBytes (base + 48)
  pure (t, va.toNat, msz.toNat, al.toNat)

/-- `PT_TLS`: held `BinaryBridge.lean:94`. -/
def PT_TLS : UInt32 := 7

/-- Held `BinaryBridge.lean:108`. -/
def x64TlsSegment (elfBytes : ByteArray) : Option (Nat × Nat × Nat) :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let tls := (List.range f.ehdr.ePhnum).filterMap fun i =>
      match x64PhdrTypeVaMemAlign elfBytes f i with
      | some (t, va, msz, al) => if t == PT_TLS then some (va, msz, al) else none
      | none => none
    match tls with
    | [s] => some s
    | _ => none

/-- `STT_TLS`, `SHN_LORESERVE`: main has no names for them. -/
def STT_TLS : UInt8 := 6
def SHN_LORESERVE : UInt16 := 0xFF00

/-- Held `BinaryBridge.lean:121`. -/
def x64SymIsDefinedTls (s : NativeRustc.Binary.Elf64.Sym) : Bool :=
  (s.info &&& 0xF) == STT_TLS && s.shndx != SHN_UNDEF && s.shndx < SHN_LORESERVE

/-- Held `BinaryBridge.lean:129`. -/
def x64TlsSymValue (elfBytes : ByteArray) (sym : String) : Option Nat :=
  match parse elfBytes with
  | .error _ => none
  | .ok f =>
    let target := sym.toUTF8.data.toList
    match f.symtab.filter (·.nameBytes == target) with
    | [s] => if x64SymIsDefinedTls s then some s.value else none
    | _ => none

/-- Held `BinaryBridge.lean:139`. -/
def x64TlsAlignUp (n a : Nat) : Nat := if a ≤ 1 then n else (n + a - 1) / a * a

/-- Held `BinaryBridge.lean:143`. -/
def x64TlsTpoff (v memsz al : Nat) : Int := (v : Int) - (x64TlsAlignUp memsz al : Int)

/-- Held `BinaryBridge.lean:176`. -/
def x64DtpoffLabel (sym : String) : String := sym ++ "@DTPOFF"

/-- Held `formal/Bridge/ProverAsm/StatementX64/BinaryX64.lean:98`. -/
def tlsSymOf (ld : Label) : Label := String.ofList (ld.toList.take (ld.length - "@TLSLD".length))

/-- Held `BinaryX64.lean:155`. -/
def dtpoffLabelOf (ld : Label) : Label := x64DtpoffLabel (tlsSymOf ld)

/-- The thread-locals that the code reaches local-dynamically: held `formal/Bridge/ProverAsm/StatementX64/Image.lean:67`. -/
def tlsIndexSyms : List Label := [
    "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@TLSLD",
    "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@TLSLD",
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@TLSLD"]

/-- Held `BinaryX64.lean:161`. -/
def LinkedTlsLayout [Kraken.Labels] (elfBytes : ByteArray) : Prop :=
  ∃ va memsz al, x64TlsSegment elfBytes = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧
    ∀ ld ∈ tlsIndexSyms, ∃ v, x64TlsSymValue elfBytes (tlsSymOf ld) = some v ∧
      Kraken.Labels.label? (dtpoffLabelOf ld) = some (Int64.ofInt (x64TlsTpoff v memsz al))

/-- Held `BinaryX64.lean:500`. -/
def linkedScratchOff (elfBytes : ByteArray) : Option Nat := do
  let (_, memsz, al) ← x64TlsSegment elfBytes
  let v ← x64TlsSymValue elfBytes ProverAsm.Runtime.scratchLabel
  pure ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat

/-- `docs/ai/prover-fv/drafts/host-offsets/HO1-statement-on-et13-8.patch:28`. -/
def hostScratchOff [Kraken.Labels] : Nat := (addrOf ProverAsm.Runtime.scratchDtpoffLabel).toNat

/-- **The four functions of the held checker that main does not have**, as parameters (see the header). `verifyX64Elf` and `checkLinkedElfX64` are the held checker's, on `FrozenSpec` and `FrozenLayout`
(held `BinaryBridge.lean:1308`, `:1691`); `x64ExtEdgesOk`, `x64GotEvidenceOk` are held `BinaryBridge.lean:850`, `:880`. -/
structure FrozenChecks where
  checkLinkedElfX64 : FrozenSpec → ByteArray → List (String × Nat) → Bool → Except String FrozenLayout
  verifyX64Elf : FrozenSpec → ByteArray → FrozenLayout → Except String Unit
  x64ExtEdgesOk : FrozenSpec → ByteArray → FrozenLayout → Bool
  x64GotEvidenceOk : FrozenSpec → ByteArray → FrozenLayout → Bool

/-- **`P02`**, `drafts/wave0/Host.lean:293-322`, clause by clause. `pinnedSpec` is a parameter (the frozen text has it as `abbrev pinnedSpec := proverX64ElfSpec`), as are `proverRelro` and `proverData` of `LinkedPlaces`.
`hX` has main's type (`structuralOkExt` of the main parts). In the frozen text `checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true)` has a named argument `foldRodata`, which the held checker has and main's does not:
it is the fourth, positional argument of `FrozenChecks.checkLinkedElfX64`. -/
def P02 (C : FrozenChecks) (pinnedSpec : FrozenSpec) (proverRelro proverData : List (Label × List RelroItem))
    (bs : ByteArray) (lay : FrozenLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.toX64ElfLayout.structuralOkExt pinnedSpec.toX64ElfSpec X = true) : Prop :=
  PinnedEntries pinnedSpec ∧ C.checkLinkedElfX64 pinnedSpec bs [] true = .ok lay ∧
  C.verifyX64Elf pinnedSpec bs lay = .ok () ∧
  C.x64ExtEdgesOk pinnedSpec bs lay = true ∧ C.x64GotEvidenceOk pinnedSpec bs lay = true ∧
  ∃ elf : File, NativeRustc.Binary.Elf64.parse bs = .ok elf ∧
    elf.ehdr.eType = ET_DYN ∧ elf.bindsNow = true ∧ (∃ p ∈ elf.phdrs, p.pType = PT_INTERP) ∧
    letI : _root_.Host := mkX64HostExt pinnedSpec.toX64ElfSpec lay.toX64ElfLayout X hX
    CodePlacedAt pinnedSpec lay ∧ LinkedPlaces proverRelro proverData ∧ LinkedTlsLayout bs ∧ ExecutePlaceValueAligned 0 ∧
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
    (∃ k, PinnedTlsPair pinnedSpec k ProverAsm.Runtime.scratchTlsIndexLabel) ∧
    (∀ k ld, PinnedTlsPair pinnedSpec k ld →
      ∃ bytes, elf.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧
        x64RelaxedTlsAt bytes 0 = true) ∧
    calls .prove ≠ calls .execute ∧ ∀ e, EntryCall pinnedSpec elf lay e (calls e)

/-- Main's specification of the certificate's layout, with the missing fields `R`, `D` as the caller gives them. -/
def specFrozen (fs : List FnAt) (ts : List TabAt) (R D : List (Label × List RelroItem)) : FrozenSpec :=
  { toX64ElfSpec := specOf fs ts, relroSecs := R, dataSecs := D }

/-- Main's layout of the certificate, with the missing addresses as the caller gives them. -/
def layFrozen (fs : List FnAt) (ts : List TabAt) (Ra Da : List Nat) (Dt : List (Label × Nat)) : FrozenLayout :=
  { toX64ElfLayout := layOf fs ts, relroAddrs := Ra, dataAddrs := Da, dtpoffAddrs := Dt }

/-- **The frozen `P02` from the certificate.** `F` is the end statement (`LinkedFileFacts`), `hcalls` the two entry calls (`Cert.entry_calls`, which is proved), `hdist` that the two nominated sites differ (`Cert.calls_distinct`).
Each hypothesis `h_...` is a clause of `P02` that nothing here proves; `R D Ra Da Dt PR PD` are the held spec's and layout's fields that main's types lack, any values. -/
theorem p02_of_facts {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat}
    (F : LinkedFileFacts bs fs ts Xs k top) (C : FrozenChecks) (R D PR PD : List (Label × List RelroItem)) (Ra Da : List Nat)
    (Dt : List (Label × Nat)) (calls : Entry → CallSite)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true)
    (hcalls : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ e : Entry,
      ProverAsm.P02CertSrc.EntryCall f (layOf fs ts) (specOf fs ts) e.label (calls e).caller (calls e).pc)
    (hdist : calls .prove ≠ calls .execute)
    (h_search : C.checkLinkedElfX64 (specFrozen fs ts R D) bs [] true = .ok (layFrozen fs ts Ra Da Dt))
    (h_verify : C.verifyX64Elf (specFrozen fs ts R D) bs (layFrozen fs ts Ra Da Dt) = .ok ())
    (h_ext : C.x64ExtEdgesOk (specFrozen fs ts R D) bs (layFrozen fs ts Ra Da Dt) = true)
    (h_got : C.x64GotEvidenceOk (specFrozen fs ts R D) bs (layFrozen fs ts Ra Da Dt) = true)
    (h_placed : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      CodePlacedAt (specFrozen fs ts R D) (layFrozen fs ts Ra Da Dt))
    (h_places : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      LinkedPlaces PR PD)
    (h_tls : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      LinkedTlsLayout bs)
    (h_table664 : ∃ (t : Label × List RelroItem) (v : Nat), (t, v) ∈ D.zip Da ∧
      t.1 = ExecuteTableLabel ∧ (t.2.map RelroItem.size).sum = 664)
    (h_scratch : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      linkedScratchOff bs = some hostScratchOff)
    (h_labels : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      ∀ (l : Label) v, (l, v) ∈ (layFrozen fs ts Ra Da Dt).labelTable (specFrozen fs ts R D) →
        Kraken.Labels.label? l = some (Int64.ofNat v))
    (h_alias_code : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ i, i < (specOf fs ts).codeFns.length →
      NoFileAlias f ((layOf fs ts).codeAddrs.getD i 0) ((layOf fs ts).instrSizes.getD i []).sum)
    (h_alias_rodata : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ (t : Label × List UInt8) v,
      (t, v) ∈ (specOf fs ts).rodataSecs.zip (layOf fs ts).rodataAddrs → NoFileAlias f v t.2.length)
    (h_alias_relro : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ (t : Label × List RelroItem) v,
      (t, v) ∈ R.zip Ra → NoFileAlias f v (t.2.map RelroItem.size).sum)
    (h_pair_ex : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      ∃ k, PinnedTlsPair (specFrozen fs ts R D) k ProverAsm.Runtime.scratchTlsIndexLabel)
    (h_pair_bytes : letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX
      ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ k ld, PinnedTlsPair (specFrozen fs ts R D) k ld →
        ∃ bytes, f.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧ x64RelaxedTlsAt bytes 0 = true) :
    P02 C (specFrozen fs ts R D) PR PD bs (layFrozen fs ts Ra Da Dt) calls Xs hX := by
  obtain ⟨f, hf, -, -⟩ := F.parse
  have hd := F.dynamic f hf
  obtain ⟨hX', hpl⟩ := F.places
  refine ⟨⟨?_, ?_⟩, h_search, h_verify, h_ext, h_got, f, hf, hd.1, hd.2.1, F.interp f hf, ?_⟩
  · show _ ∈ fs.map (·.1)
    rw [F.functions]
    exact List.mem_append_left _ F.entries.1
  · show _ ∈ fs.map (·.1)
    rw [F.functions]
    exact List.mem_append_left _ F.entries.2
  · refine ⟨h_placed, h_places, h_tls, hpl.2.1, hpl.2.2, h_table664, h_scratch, h_labels, ?_, ?_, ?_, h_pair_ex, h_pair_bytes f hf, hdist, ?_⟩
    · exact h_alias_code f hf
    · exact h_alias_rodata f hf
    · exact h_alias_relro f hf
    · intro e
      obtain ⟨v, hv, s, hs, e1, e2, e3, e4, e5, e6, e7, b, hb, hd⟩ := hcalls f hf e
      exact ⟨v, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv)), s, hs, e1, e2, e3, e4, e5, e6, e7, b, hb, hd⟩

end

end ProverAsm.P02CertSrc.Frozen
