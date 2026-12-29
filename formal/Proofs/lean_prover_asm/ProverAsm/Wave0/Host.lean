import Elf.X64.Sym.Div
import Bridge.ProverAsm.StatementX64.BinaryX64
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute

/-!
# Wave 0: the v14 x86v3clmul host

Open proof targets against held checker tree `e584b425c5f929dbd690e919fcf4edc6fbdedca0`
(including its x86 binary decoder, `StatementX64` inventories and linked-runtime statements).
No b9b-fix overlays are needed for this file. The assembly pin of
`35c3eaa96484bdabb929e671e40b375d2be19bc7` is:
`643eaaae3eec256f1ad25cbf04b6f53c1f5418cd1f4f1f4310b4449fe56f724a`.

The artifact inputs to these targets must come from the *same* nominated deployment:
`build.sh --check`, `ingest/wrappers.sh --check`, `ingest/faithful.sh --no-panic-skip`,
`ingest/rodata.sh`, and the form/site census supply provenance outside Lean. The finite
site list below is the census of actual symbolic uses, not a proof of reachability or of
absence of other uses. Do not put unsupported or external ranges into the unreachable
bucket. `proverX64ElfSpec` fixes the entire named inventory and external allowlist.

This file targets the held checker's PIE profile. The native link/load map, files, FS/TLS survey
and entry/return captures are measurements, not Kraken proofs. The diagnostic link-prover driver
is not a returning witness. The old native-C5 receipt is not a witness for this profile without
matching the exact ELF, TLS form, call sites and captures.
-/

namespace Wave0.Host

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustcX64.Sym
open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement.X64

inductive Entry where
  | prove | execute

def Entry.label : Entry → Label
  | .prove => ProverAsm.Statement.proveLabel
  | .execute => ProverAsm.Statement.executeLabel

def Entry.unit : Entry → Nat
  | .prove => 1
  | .execute => 8

abbrev pinnedSpec := proverX64ElfSpec

/-- The full spec's ABI entries are the two wrappers of the pinned assembly. -/
def PinnedEntries : Prop :=
  (Entry.prove.label, ProverX64V3Clmul.Prove.LeanvmProverProve.code) ∈ pinnedSpec.codeFns ∧
  (Entry.execute.label, ProverX64V3Clmul.Prove.LeanvmProverExecute.code) ∈ pinnedSpec.codeFns

/-- A use identified by an ingested function and directive index, with the input that its
symbolic walk gives the instruction, not an invented state that no machine can match. -/
structure SymUse where
  fn : Label
  index : Nat
  state : SState

def Divisor8 (m : MachineData) (r : Reg64) : Nat := (m.regs.get (.low r .W8)).toNat
def Dividend8 (m : MachineData) : Nat := (m.regs.get (.low .rax .W16)).toNat
def Divisor16 (m : MachineData) (r : Reg64) : Nat := (low .W16 (m.regs.get64 r)).toNat
def Dividend16 (m : MachineData) : Nat := divwN (m.regs.get64 .rax) (m.regs.get64 .rdx)

/-- A supported division proof path at a matched state. The numerical premises exclude
the divide error, and the 32- or 64-bit memory form must read its symbolic divisor. -/
def DivApplicable [Kraken.Labels] (d : Directive) (S : SState) (env : Env)
    (m : MachineData) : Prop :=
  (∃ r : Reg64, d = divbDir r ∧ Divisor8 m r ≠ 0 ∧ Dividend8 m / Divisor8 m r < 256) ∨
  (∃ r : Reg64, d = divwDir r ∧ Divisor16 m r ≠ 0 ∧ Dividend16 m / Divisor16 m r < 2 ^ 16) ∨
  (∃ (w : Width) (o : RegOrMem w) (v : NativeRustcX64.Sym),
    (w = .W32 ∨ w = .W64) ∧ d = .instr (.regular .W64 w (.div o)) ∧
    S.readRM o = some v ∧ low w (m.regs.get64 .rdx) = 0 ∧ low w (v.eval env) ≠ 0) ∨
  (∃ (w : Width) (r : Reg64), (w = .W32 ∨ w = .W64) ∧
    d = divDir w r ∧ low w (m.regs.get64 .rdx) = 0 ∧ low w (m.regs.get64 r) ≠ 0)

/-- P.01 division paths. Exact `Sym.Div` posts: byte division preserves RAX's high bits;
word division replaces just the low words; the 32- or 64-bit path also covers a readable
memory divisor. `step_divAcc` and `step_div` give the register-only execution through
the same mathematical quotient/remainder, with no memory access. -/
def DivSoundAt [_root_.Host] (pc next : Int64) (d : Directive) (S : SState) (env : Env)
    (m : MachineData) : Prop :=
  (∀ r : Reg64, d = divbDir r → Divisor8 m r ≠ 0 → Dividend8 m / Divisor8 m r < 256 →
    Eventually (step1 _root_.Host.exe) (fun st => st.pc = next ∧
      Match env ((S.setReg .rax none).setFlags unknownFlags) st.data ∧
      (st.data.regs.get64 .rax).setWidth 8 = BitVec.ofNat 8 (Dividend8 m / Divisor8 m r) ∧
      ((st.data.regs.get64 .rax) >>> 8).setWidth 8 = BitVec.ofNat 8 (Dividend8 m % Divisor8 m r) ∧
      (st.data.regs.get64 .rax) >>> 16 = (m.regs.get64 .rax) >>> 16 ∧ st.data.dmem = m.dmem) ⟨m, pc⟩) ∧
  (∀ (r : Reg64) (i j : Nat), d = divwDir r → Divisor16 m r ≠ 0 →
    Dividend16 m / Divisor16 m r < 2 ^ 16 →
    env.vars i = (m.regs.get64 .rax).replaceLow (BitVec.ofNat 16 (Dividend16 m / Divisor16 m r)) →
    env.vars j = (m.regs.get64 .rdx).replaceLow (BitVec.ofNat 16 (Dividend16 m % Divisor16 m r)) →
    Eventually (step1 _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩) ∧
  (∀ (w : Width) (o : RegOrMem w) (v : NativeRustcX64.Sym) (i j : Nat), (w = .W32 ∨ w = .W64) →
    d = .instr (.regular .W64 w (.div o)) →
    S.readRM o = some v → low w (m.regs.get64 .rdx) = 0 → low w (v.eval env) ≠ 0 →
    env.vars i = udivW w (m.regs.get64 .rax) (v.eval env) →
    env.vars j = umodW w (m.regs.get64 .rax) (v.eval env) →
    Eventually (step1 _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩) ∧
  (∀ (w : Width) (r : Reg64) (i j : Nat), (w = .W32 ∨ w = .W64) →
    d = divDir w r → low w (m.regs.get64 .rdx) = 0 → low w (m.regs.get64 r) ≠ 0 →
    env.vars i = udivW w (m.regs.get64 .rax) (m.regs.get64 r) →
    env.vars j = umodW w (m.regs.get64 .rax) (m.regs.get64 r) →
    ∀ (rd wr : BitVec 64 → Prop), Eventually (step1Acc rd wr _root_.Host.exe)
      (fun st => st.pc = next ∧ Match env (afterDiv i j S) st.data) ⟨m, pc⟩)

/-- P.01 — success-conditional soundness at one directive for ALL matching inputs.
Source: `Sym.Sound` (`stepD`, indirect calls/jumps, conditional atomics) and `Sym.Div`.
An unsupported form does not earn coverage merely because these implications hold. -/
def UsedFormSound (code : Program) (j : Nat) (d : Directive) : Prop :=
  ∀ [_root_.Host] (k : Nat), Placed code k →
    let i := k + j
    let pc := _root_.Host.addrOf i
    let next := _root_.Host.addrOf (i + 1)
    ∀ (S : SState) (env : Env) (m : MachineData), env.WFRo → Match env S m →
      (∀ s x, stepD d S = some (s, x) →
        (∀ l, x = .call l → env.ret = next.toBitVec) →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env s st.data ∧ PcOk env x next st) ⟨m, pc⟩) ∧
      (∀ s v, stepCallVal d S = some (s, v) → env.ret = next.toBitVec →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env s st.data ∧
            st.pc = Int64.ofBitVec (v.eval env) ∧ retOf st.data = next) ⟨m, pc⟩) ∧
      (∀ v, stepJmpVal d S = some v →
        Eventually (step1Env env _root_.Host.exe)
          (fun st => Match env S st.data ∧ st.pc = Int64.ofBitVec (v.eval env)) ⟨m, pc⟩) ∧
      (∀ st sf c, stepCmpxchg d S = some (st, sf, c) →
        Eventually (step1Env env _root_.Host.exe)
          (fun m' => ((Match env st m'.data ∧ c.eval env = true) ∨
            (Match env sf m'.data ∧ c.eval env = false)) ∧ m'.pc = next) ⟨m, pc⟩) ∧
      DivSoundAt pc next d S env m

def UseSucceeds [Kraken.Labels] (S : SState) (d : Directive) (env : Env) (m : MachineData) : Prop :=
  (stepD d S).isSome ∨ (stepCallVal d S).isSome ∨ (stepJmpVal d S).isSome ∨
    (stepCmpxchg d S).isSome ∨ DivApplicable d S env m

/-- A successful symbolic use with the actual successor PC on call paths. -/
def UseSucceedsAt [Kraken.Labels] (S : SState) (d : Directive) (env : Env) (m : MachineData)
    (next : Int64) : Prop :=
  (∃ s x, stepD d S = some (s, x) ∧ (∀ l, x = .call l → env.ret = next.toBitVec)) ∨
  ((stepCallVal d S).isSome ∧ env.ret = next.toBitVec) ∨
  (stepJmpVal d S).isSome ∨ (stepCmpxchg d S).isSome ∨ DivApplicable d S env m

/-- A Kraken-level proof application, named by the generated function and actual directive
index. It supplies no `SState`; a walk may prove such a step for all admitted machine inputs. -/
structure DirectUse where
  fn : Label
  code : Program
  index : Nat

/-- The exact single-directive semantics used by `Host.eventually_of_interp` and
`Sym.Cfg.step1_of_interp`. The success and branch continuations agree with the actual PC. -/
def DirectInterpAt [_root_.Host] (i : Nat) (d : Directive) (m : MachineData)
    (post : MachineState → Prop) : Prop :=
  (d.interp m ⟨_root_.Host.addrOf i, _root_.Host.addrOf (i + 1)⟩
    (fun m' => .done ⟨m', _root_.Host.addrOf (i + 1)⟩) (fun a m' => .done ⟨m', a⟩)).All post

/-- P.01 direct path — discharge the transfer from Kraken instruction semantics to a
step of the executable at the exact placed directive, not just a mnemonic or label. -/
def DirectSound (u : DirectUse) (ins : Instr) : Prop :=
  ∀ [_root_.Host] (k : Nat), Placed u.code k →
    let i := k + u.index
    ∀ (m : MachineData) (post : MachineState → Prop),
      DirectInterpAt i (.instr ins) m post →
      step1 _root_.Host.exe ⟨m, _root_.Host.addrOf i⟩ post

inductive SiteDisposition where
  | symbolic | direct | symbolicAndDirect | unsupported | notUsed
  deriving DecidableEq

/-- One classification of each pinned instruction, from the independently reviewed scope
and proof-walk census. `notUsed` has no reachability or semantic-support meaning. -/
structure SiteClass where
  fn : Label
  index : Nat
  kind : SiteDisposition

def HasUse (uses : List SymUse) (s : SiteClass) : Prop :=
  ∃ u ∈ uses, u.fn = s.fn ∧ u.index = s.index

def HasDirectUse (directs : List DirectUse) (s : SiteClass) : Prop :=
  ∃ u ∈ directs, u.fn = s.fn ∧ u.index = s.index

/-- P.01 coverage census: every instruction has exactly one classification. A site may use
both routes. Positive uses have genuine machine inputs; direct uses bind the generated
function, directive, and stepping theorem without a symbolic state. `unsupported` records
lack of a sound symbolic-rule application and no recorded direct use; `notUsed` is not a
reachability assertion. The completeness receipt comes from the independent proof-walk census. -/
def FormCoverage (uses : List SymUse) (directs : List DirectUse) (sites : List SiteClass) : Prop :=
  uses ≠ [] ∧ (sites.map (fun s => (s.fn, s.index))).Nodup ∧
  (∀ f ∈ pinnedSpec.codeFns, ∀ j ins, f.2[j]? = some (.instr ins) →
    ∃ s ∈ sites, s.fn = f.1 ∧ s.index = j) ∧
  (∀ s ∈ sites, ∃ code ins, (s.fn, code) ∈ pinnedSpec.codeFns ∧
    code[s.index]? = some (.instr ins) ∧
    ((s.kind = .symbolic ∨ s.kind = .symbolicAndDirect) ↔ HasUse uses s) ∧
    ((s.kind = .direct ∨ s.kind = .symbolicAndDirect) ↔ HasDirectUse directs s) ∧
    (s.kind = .unsupported →
      ∀ [_root_.Host] (S : SState) (env : Env) (m : MachineData),
        env.WFRo → Match env S m → ¬ UseSucceeds S (.instr ins) env m)) ∧
  (∀ u ∈ directs, (u.fn, u.code) ∈ pinnedSpec.codeFns ∧
    (∃ s ∈ sites, s.fn = u.fn ∧ s.index = u.index) ∧
    ∃ ins, u.code[u.index]? = some (.instr ins) ∧ DirectSound u ins ∧
      ∃ h : _root_.Host,
        letI := h
        ∃ (k : Nat) (m : MachineData), Placed u.code k ∧
          DirectInterpAt (k + u.index) (.instr ins) m (fun _ => True)) ∧
  (∀ u ∈ uses, ∃ s ∈ sites, s.fn = u.fn ∧ s.index = u.index) ∧
  ∀ u ∈ uses, ∃ code ins, (u.fn, code) ∈ pinnedSpec.codeFns ∧
    code[u.index]? = some (.instr ins) ∧ ∃ h : _root_.Host,
      letI := h
      ∃ (k : Nat) (env : Env) (m : MachineData), Placed code k ∧ env.WFRo ∧
        Match env u.state m ∧
        UseSucceedsAt u.state (.instr ins) env m (_root_.Host.addrOf (k + u.index + 1))

/-- P.01 — Unconditional coverage of the soundness *statement* across every pinned directive,
independently of the finite proof-use census. `parsed` and `tables` come from an independent
assembly-side extraction of normalized directives and bytes, not from the imports. The existing
`faithful.sh`/`rodata.sh` checks corroborate extraction but do not themselves emit these lists. -/
def P01 (parsed : List (Label × Program)) (tables : List (Label × List UInt8))
    (uses : List SymUse) (directs : List DirectUse) (sites : List SiteClass) : Prop :=
  PinnedEntries ∧ pinnedSpec.codeFns = parsed ∧ pinnedSpec.rodataSecs = tables ∧
  (∀ f ∈ pinnedSpec.codeFns, ∀ j d, f.2[j]? = some d → UsedFormSound f.2 j d) ∧
  FormCoverage uses directs sites

/-- Section placements of the checked image, before applying any process load bias. The model
host is part of the result, not an arbitrary instance already assumed to satisfy placement. -/
def CodePlacedAt [_root_.Host] (lay : X64ElfLayout) : Prop :=
  ∀ i (hi : i < pinnedSpec.codeFns.length),
    let code := pinnedSpec.codeFns[i].2
    let sizes := NativeRustc.ElfWitness.instrSizeList code (lay.instrSizes.getD i [])
    ∃ k, Placed code k ∧
      _root_.Host.addrOf k = Int64.ofNat (lay.codeAddrs.getD i 0) ∧
      ∀ j (hj : j < code.length), NativeRustc.ElfWitness.sizedByLayout code[j] = true →
        _root_.Host.layout.size (k + j) = sizes.getD j 0

/-- Forbid a writable PT_LOAD view of the same file bytes, even at another virtual address. -/
def NoFileAlias (elf : File) (a n : Nat) : Prop :=
  ∃ o, vaddrToFileOff elf.bytes elf.phdrs a n = some o ∧
    ∀ seg ∈ elf.loadSegments, seg.pFlags &&& PF_W ≠ 0 →
      elf.findLoadSegment a n ≠ some seg →
      o + n ≤ seg.pOffset ∨ seg.pOffset + seg.pFilesz ≤ o

/-- A nominated call boundary of a named caller in the PIE. The run must exhibit this same
boundary; simply finding E8-like bytes somewhere with the entry address is insufficient. -/
structure CallSite where
  caller : Label
  pc : Nat

/-- Source: the E8-rel32 case of `decodeX64Instr`. Require a decoded call, not a tail jump
or the `x64CallersOf` accident gate. The named ELF caller contains all five bytes. -/
def EntryCall (elf : File) (lay : X64ElfLayout) (e : Entry) (site : CallSite) : Prop :=
  ∃ v, (e.label, v) ∈ lay.labelTable pinnedSpec ∧
    ∃ s ∈ elf.symtab, s.name = site.caller ∧ s.shndx ≠ SHN_UNDEF ∧
      s.info &&& 0xF = STT_FUNC ∧ s.value ≤ site.pc ∧ site.pc + 5 ≤ s.value + s.size ∧
      elf.isExecNonWritable site.pc 5 = true ∧ elf.noRelasInRange site.pc 5 = true ∧
      ∃ bytes, elf.vaddrToSlice site.pc 5 = some bytes ∧
        NativeRustc.Binary.X64.decodeX64Instr bytes 0 site.pc =
          .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5)

/-- An assembly-level TLS pair at a checked function's placed directive, not at an
arbitrary occurrence of the byte pattern. -/
def PinnedTlsPair [_root_.Host] (k : Nat) (ld : Label) : Prop :=
  ∃ f ∈ pinnedSpec.codeFns, ∃ base j, Placed f.2 base ∧ k = base + j ∧
    (f.2.drop j).take 2 = tlsPair ld

/-- P.02/P.03 — the 32-byte `vmovdqa` constant lookup of `isa::keccak::place_value`.
This is the `.LCPI195_0` projection of `LinkOk executeImage` on the execution proof line,
not a substitute for its other range and separation fields. `bias = 0` is the model's
link-time view; the actual image must satisfy the same constraint after relocation. -/
def ExecutePlaceValueAligned [Kraken.Labels] (bias : Nat) : Prop :=
  (bias + (addrOf ".LCPI195_0").toNat) % 32 = 0

/-- This label is the checked `proverData` static, definitionally the label in
`ProverX64V3Clmul.Hints.Contract.tableLabel`. `Hints.Contract` puts the `Once` field at
offset 656 in the 664-byte static. -/
abbrev ExecuteTableLabel : Label :=
  "_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE"

/-- P.02/P.03 — the base alignment consumed by the executor and the aligned, nonwrapping
extent of the atomic `Once` word, at link-time addresses or after the actual load bias. -/
def ExecuteTableAligned [Kraken.Labels] (bias : Nat) : Prop :=
  let base := bias + (addrOf ExecuteTableLabel).toNat
  base % 8 = 0 ∧ (base + 656) % 8 = 0 ∧ base + 664 ≤ 2 ^ 64

/-- P.02 — Source: held `StatementX64.BinaryX64.proverX64ElfSpec`, `checkLinkedElfX64`,
`LinkedPlaces` and `LinkedTlsLayout`. Freeze exactly the full pinned spec and its named
`proverExtern` allowlist; the extension cannot supply a substitute decoded subset.
Acceptance is positive and tied to these bytes and their discovered layout. `LinkedPlaces`
includes the jump-table displacement and the relocated vtable/static placement obligations.

The approved PIE profile has local-exec TLS: the exact twelve-byte relaxation at each
original local-dynamic pair, plus the exact PT_TLS/SCRATCH offset from the same file.
There is no process `__tls_get_addr` slot on this path. The model's slot is P.03's separate
obligation. Both entry calls must decode at the nominated caller sites. -/
def P02 (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt pinnedSpec X = true) : Prop :=
  PinnedEntries ∧ checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay ∧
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

/-- Captured process mapping with a kernel backing identity and offset, not a path basename.
The capture must include mappings outside the prover too, to test writable shared aliases. -/
structure Vma where
  address : Nat
  length : Nat
  backing : Nat
  fileOffset : Nat
  read : Bool
  write : Bool
  exec : Bool
  shared : Bool

def Vma.contains (m : Vma) (a : Nat) : Prop := m.address ≤ a ∧ a < m.address + m.length

/-- Immutable file bytes at one loaded image instance. `base` is the ELF load bias. -/
structure Dso where
  backing : Nat
  base : Nat
  bytes : ByteArray
  header : Ehdr
  phdrs : List Phdr

/-- For runtime objects, parse the actual ELF header and program headers, not the
dynamic relocation table. Debian 13's loader/libc/libm use DT_RELR, which the full prover
ELF validator intentionally refuses. Header-only evidence checks mapping geometry;
it does not validate a library's relocations or derive symbol resolution. -/
def Dso.LoadHeaders (obj : Dso) : Prop :=
  parseEhdr obj.bytes = .ok obj.header ∧ obj.header.eMachine = EM_X86_64 ∧
  obj.header.eType = ET_DYN ∧ obj.header.ePhentsize = 56 ∧
  obj.header.ePhoff + obj.header.ePhentsize * obj.header.ePhnum ≤ obj.bytes.size ∧
  parsePhdrsAux obj.bytes obj.header.ePhoff obj.header.ePhentsize obj.header.ePhnum 0 [] = .ok obj.phdrs ∧
  ∀ seg ∈ obj.phdrs, seg.pType = PT_LOAD →
    seg.pFilesz ≤ seg.pMemsz ∧ seg.pOffset + seg.pFilesz ≤ obj.bytes.size ∧
    obj.base + seg.pVaddr + seg.pMemsz ≤ 2 ^ 64

structure Snapshot where
  maps : List Vma
  byteAt : Nat → Option UInt8
  state : MachineState

/-- Link a loaded byte to the parsed PT_LOAD segment's backing byte. A different byte, bias,
permission or writable shared view of the same backing fails even if `Placed` still holds. -/
def FixedMapping (s : Snapshot) (obj : Dso) (va n : Nat) (exec : Bool) : Prop :=
  ∀ i < n, ∃ seg ∈ obj.phdrs,
    seg.pType = PT_LOAD ∧ seg.pFlags &&& PF_R ≠ 0 ∧ seg.pFlags &&& PF_W = 0 ∧
    (seg.pFlags &&& PF_X ≠ 0 ↔ exec = true) ∧
    seg.pVaddr ≤ va + i ∧ va + i < seg.pVaddr + seg.pFilesz ∧
    let off := seg.pOffset + (va + i - seg.pVaddr)
    ∃ m ∈ s.maps, m.contains (obj.base + va + i) ∧ m.backing = obj.backing ∧
      m.fileOffset + (obj.base + va + i - m.address) = off ∧
      m.read = true ∧ m.write = false ∧ m.exec = exec ∧
      (∃ b, readU8 obj.bytes off = some b ∧ s.byteAt (obj.base + va + i) = some b) ∧
      (∀ a ∈ s.maps, a.backing = m.backing → a.shared = true → a.write = true →
        ¬ (a.fileOffset ≤ off ∧ off < a.fileOffset + a.length))

/-- DSO and virtual address of the actually selected target, including the result of an IFUNC
resolution, not the address of its resolver. Resolution provenance is a loader obligation. -/
structure Binding where
  sym : Label
  provider : Dso
  target : Nat

/-- PID/TID, capture ordering, and the validation of the collector as a whole are outside this
model. The two snapshots and the per-call loader observations must come from one invocation. -/
structure LoadedRun where
  image : Dso
  loader : Dso
  libraries : List Dso
  bindings : List Binding
  fsBase : BitVec 64
  atCall : Snapshot
  initial : Snapshot
  returned : Snapshot

def LoadedRun.bound (run : LoadedRun) (l : Label) : Option Nat :=
  (run.bindings.find? (·.sym == l)).map fun b => b.provider.base + b.target

/-- Compare actual captured memory bytes and permissions. For immutable relocated words,
also check the backing identity and reject a writable shared alias of their backing bytes. -/
def CapturedData (s : Snapshot) (backing : Nat) (a : BitVec 64) (n : Nat) (wr : Bool) : Prop :=
  ∀ i < n, ∃ v ∈ s.maps,
    v.contains (a.toNat + i) ∧ v.read = true ∧ v.write = wr ∧ v.exec = false ∧
    (∃ b, s.byteAt (a.toNat + i) = some b ∧ s.state.data.dmem.get? (a + BitVec.ofNat 64 i) = some b) ∧
    (wr = false → v.backing = backing ∧
      ∀ w ∈ s.maps, w.backing = backing → w.shared = true → w.write = true →
        let off := v.fileOffset + (a.toNat + i - v.address)
        ¬ (w.fileOffset ≤ off ∧ off < w.fileOffset + w.length))

/-- Compare each relocated item under the actual bias: pointer words move, relative words
do not. Source: `StatementX64.Image.RelroItemAt`, in link-time coordinates there. -/
def CapturedRelroItem [_root_.Host] (bias tbl a : Nat) (d : DataMem) : RelroItem → Prop
  | .bytes bs => BytesAt d (BitVec.ofNat 64 a) bs
  | .sym l => WordAt d (BitVec.ofNat 64 a) 8 (bias + (Kraken.label! l).toBitVec.toNat)
  | .rel32 l => WordAt d (BitVec.ofNat 64 a) 4
      (((Kraken.label! l).toBitVec - BitVec.ofNat 64 tbl).setWidth 32).toNat

/-- Hardware action of the accepted `%fs:0` move and padding at a captured site: no
push, no flags changed, RAX is the word at the actual thread pointer. The model's pair
is a separate Kraken execution; do not step the model's `call` as if it were the move. -/
def RelaxedTlsStep (tp : BitVec 64) (before after : MachineState) : Prop :=
  WordAt before.data.dmem tp 8 tp.toNat ∧
  after.pc = before.pc + 12 ∧
  after.data = { before.data with regs := before.data.regs.set64 .rax tp }

/-- P.03 (TLS correspondence) — for every actual pinned pair, require the original
`TlsAccessSpec` at the model site and refine the real local-exec action at the corresponding
site. Compare RAX, RSP and DF at the cut in normalized coordinates. The model's `RtPre`,
`TlsIndexAt` and stack separation are the original consumer premises, not claims about
the hardware instruction. A continuation must still justify that any additional state
it depends on agrees (notably flags and caller-saved registers across the model call). -/
def TlsPairCorrespondence [_root_.Host] (bias S : Nat) (rt : Runtime) (tp : BitVec 64) : Prop :=
  ∀ k ld, PinnedTlsPair k ld →
    let pc := _root_.Host.addrOf k
    let next := _root_.Host.addrOf (k + 2)
    let tb := BitVec.ofNat 64 (modelAddr bias tp.toNat)
    TlsAccessSpec rt S (fun l => tb + tlsOff l) ld pc next ∧
    ∀ (actualBefore actualAfter : MachineState),
      modelAddr bias actualBefore.pc.toBitVec.toNat = pc.toBitVec.toNat →
      RelaxedTlsStep tp actualBefore actualAfter →
      ∀ (σ : RtState) (m : MachineData), RtPre rt (S + 8) σ m → m.df = false →
        ProverAsm.Statement.TlsIndexAt m.dmem (addrOf ld) →
        (∀ i < 16, ¬ scratchRet m (S + 8) (addrOf ld + BitVec.ofNat 64 i)) →
        (rspOf m).toNat = modelAddr bias (rspOf actualBefore.data).toNat →
        m.df = actualBefore.data.df →
        Eventually (step1 _root_.Host.exe) (fun st =>
          st.pc.toBitVec.toNat = modelAddr bias actualAfter.pc.toBitVec.toNat ∧
          (reg st.data .rax).toNat = modelAddr bias (reg actualAfter.data .rax).toNat ∧
          (rspOf st.data).toNat = modelAddr bias (rspOf actualAfter.data).toNat ∧
          st.data.df = actualAfter.data.df) ⟨m, pc⟩

/-- P.03 — source: held `LinkedRuntimeInstance`, `LoaderImage` and the original model
consumers `ImageData`, `EntryImg`, `LoaderTls`, `GotSlots`, `PltJmp`, `TlsAccessSpec`.
The actual start and status-zero return belong to the same approved ELF and must meet
the nominated call boundary from P.02. Use the target of the actual loader relocation, not
a resolver address or a symbol's same-named substitute. The process backing/FS observations
and symbol-version/IFUNC provenance remain external evidence. The model's synthetic
local-dynamic slot and PLT are still required by the assembly-side consumer; they are not
claimed to exist in the relaxed process. `TlsPairCorrespondence` is a separate open
execution obligation, not a consequence of a byte or offset comparison. -/
def P03 (e : Entry) (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite)
    (X : List (FlatSec Instr ConstExpr)) (hX : lay.structuralOkExt pinnedSpec X = true)
    (run : LoadedRun) (S n : Nat) (rt : Runtime) (σ : RtState) (L : ScratchList)
    (M Lv R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) : Prop :=
  P02 bs lay calls X hX ∧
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

end Wave0.Host
