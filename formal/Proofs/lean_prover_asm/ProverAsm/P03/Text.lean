module

public import ProverAsm.Runtime.X64.FirstFast
public import ProverAsm.Runtime.X64.LayoutShards
public import ProverAsm.Runtime.X64.LoadedStops
public import ProverAsm.P02CertSrc.CodeMain
public import ProverAsm.P02CertSrc.HasCode
public import ProverAsm.P02CertSrc.PairRefines
import ProverAsm.Heavy

/-!
# A process at the prover's first instruction, and what is said of it

**A proposal: nobody has approved this text, and it is shown for no process.** `P03C` says that a process, at the first instruction of an entry of
the prover, has loaded a linked file `f`: the code, the tables, the relocated words, the statics, the slots of the imports, the calling thread and the
call. It speaks of one moment, `EntryRun`; nothing here speaks of the process's next step or of its return.

The process has the file at the load base `run.image.base`. The labels of the model's host are the file's own addresses, so an object with the label
`l` is at `base + addrOf l`.
-/

set_option linter.concreteInstances false

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-! ## A process at one moment -/

/-- One mapping of a process, as the kernel lists it. `backing` names the mapped file by the kernel's identity (device and inode), not by its path;
`0` is no file. -/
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

/-- An ELF file as it is loaded: its identity, its load base, its bytes and its parsed headers. -/
structure Dso where
  backing : Nat
  base : Nat
  bytes : ByteArray
  header : Ehdr
  phdrs : List Phdr

/-- **The headers of a library are those of its bytes**, and its segments fit in the file and in the address space. Only the headers are parsed:
the libraries use `DT_RELR`, which the parser for the prover's file refuses. This says nothing of a library's relocations or symbols. -/
def Dso.LoadHeaders (obj : Dso) : Prop :=
  parseEhdr obj.bytes = .ok obj.header ∧ obj.header.eMachine = EM_X86_64 ∧
  obj.header.eType = ET_DYN ∧ obj.header.ePhentsize = 56 ∧
  obj.header.ePhoff + obj.header.ePhentsize * obj.header.ePhnum ≤ obj.bytes.size ∧
  parsePhdrsAux obj.bytes obj.header.ePhoff obj.header.ePhentsize obj.header.ePhnum 0 [] = .ok obj.phdrs ∧
  ∀ seg ∈ obj.phdrs, seg.pType = PT_LOAD →
    seg.pFilesz ≤ seg.pMemsz ∧ seg.pOffset + seg.pFilesz ≤ obj.bytes.size ∧
    obj.base + seg.pVaddr + seg.pMemsz ≤ 2 ^ 64

/-- A process between two instructions: the mappings, the bytes, and the state of the calling thread. -/
structure Snapshot where
  maps : List Vma
  byteAt : Nat → Option UInt8
  state : MachineState

/-- The `n` bytes at `va` of the file `obj` are mapped from it, readable, not writable, executable as `exec` says, with the file's own bytes. No
writable shared mapping has the same bytes of the file. -/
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

/-- The `n` bytes at `a` are mapped, readable, writable as `wr` says and not executable, and the data memory of the thread's state has them. If they
are not writable, their mapping is of the file `backing`, and no writable shared mapping has the same bytes of it. -/
def CapturedData (s : Snapshot) (backing : Nat) (a : BitVec 64) (n : Nat) (wr : Bool) : Prop :=
  ∀ i < n, ∃ v ∈ s.maps,
    v.contains (a.toNat + i) ∧ v.read = true ∧ v.write = wr ∧ v.exec = false ∧
    (∃ b, s.byteAt (a.toNat + i) = some b ∧ s.state.data.dmem.get? (a + BitVec.ofNat 64 i) = some b) ∧
    (wr = false → v.backing = backing ∧
      ∀ w ∈ s.maps, w.backing = backing → w.shared = true → w.write = true →
        let off := v.fileOffset + (a.toNat + i - v.address)
        ¬ (w.fileOffset ≤ off ∧ off < w.fileOffset + w.length))

/-- The function that the loader chose for the import `sym`: the library and the address in it, after the choice of an IFUNC. -/
structure Binding where
  sym : Label
  provider : Dso
  target : Nat

/-- **A process at the first instruction of an entry**, before it runs. `threads` is the number of its threads. -/
structure EntryRun where
  image : Dso
  loader : Dso
  libraries : List Dso
  bindings : List Binding
  threads : Nat
  fsBase : BitVec 64
  initial : Snapshot

/-- The address of the function that the import `l` is bound to. -/
def EntryRun.bound (run : EntryRun) (l : Label) : Option Nat :=
  (run.bindings.find? (·.sym == l)).map fun b ↦ b.provider.base + b.target

/-! ## The loader's rules at a load base -/

/-- `FileLoaded` for the file at `base`: what the program can not write is the file's, and a relative word is `base` and its addend. -/
structure FileLoadedAt (f : File) (base : BitVec 64) (d : DataMem) : Prop where
  bytes : ∀ p ∈ f.loadSegments, p.pFlags &&& PF_R ≠ 0 → ∀ o n, o + n ≤ p.pFilesz →
    (p.pFlags &&& PF_W = 0 ∨ f.inRelro (p.pVaddr + o) n = true) → f.noRelasInRange (p.pVaddr + o) n = true →
    loaderWrites f (p.pVaddr + o) n = false → ∀ i < n, ∀ b,
      f.bytes.data[p.pOffset + (o + i)]? = some b → d.get? (base + BitVec.ofNat 64 (p.pVaddr + (o + i))) = some b
  word : f.ehdr.eType = ET_DYN → ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → r.symIdx = 0 →
    f.inRelro r.offset 8 = true → f.relas.filter (f.relaTouches r.offset 8) = [r] → loaderWrites f r.offset 8 = false →
      ProverAsm.Runtime.WordAt d (base + BitVec.ofNat 64 r.offset) 8 (base + r.addend.toBitVec).toNat

/-- `FirstLoaded` for the file at `base` and the thread's block at `blk`: the ranges `S` and `T` are as the loader left them. -/
structure FirstLoadedAt (f : File) (S T : List (Nat × Nat)) (base blk : BitVec 64) (d : DataMem) : Prop where
  data : ∀ a n bs, within S a n = true → dataBytes f a n = some bs → BytesAt d (base + BitVec.ofNat 64 a) bs
  word : f.ehdr.eType = ET_DYN → ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → r.symIdx = 0 →
    within S r.offset 8 = true → f.relas.filter (f.relaTouches r.offset 8) = [r] → loaderWrites f r.offset 8 = false →
      ProverAsm.Runtime.WordAt d (base + BitVec.ofNat 64 r.offset) 8 (base + r.addend.toBitVec).toNat
  thread : ∀ v n bs, within T v n = true → tlsBytesOf f v n = some bs → BytesAt d (blk + BitVec.ofNat 64 v) bs

/-- **The objects of the image `I` at the load base `base`**: `FileAt` for a process. A relocated word moves with the base; the distances in a jump
table do not. -/
structure ImageAt [Host] (I : Image) (base : BitVec 64) (d : DataMem) : Prop where
  table : ∀ t ∈ I.tables, BytesAt d (base + addrOf t.1) t.2
  part : ∀ p ∈ I.parts, BytesAt d (base + addrOf p.1 + BitVec.ofNat 64 p.2.1) p.2.2
  slot : ∀ s ∈ I.slots, ProverAsm.Runtime.WordAt d (base + addrOf s.1 + BitVec.ofNat 64 s.2.1) 8 (base + addrOf s.2.2).toNat
  jump : ∀ j ∈ I.jumps, ∀ i (h : i < j.2.length), ∃ v : BitVec 32,
    ProverAsm.Runtime.WordAt d (base + addrOf j.1 + BitVec.ofNat 64 (4 * i)) 4 v.toNat ∧ addrOf j.1 + v.signExtend 64 = addrOf j.2[i]

/-! ## The names -/

/-- The two entries of the prover. -/
inductive Entry where
  | prove | execute

def Entry.label : Entry → Label
  | .prove => ProverAsm.Statement.proveLabel
  | .execute => ProverAsm.Statement.executeLabel

/-- **The imports that the end theorems or the checked code name**: those with a slot in the image, the runtime's, the two stops of the library,
`getpid` and `write`. The linked test file has a slot for `__tls_get_addr` too, though its code does not call it. -/
def loaderNames : List Label :=
  proveImageAll.got ++ proveImageAll.weak ++ runtimeSyms ++ importedStops ++ ["getpid", "write"]

/-- The 32-byte constant that the executor reads with an aligned load, and the static `TABLE`, whose last 8 bytes hold an atomic word. -/
def alignedObjects : List (Label × Nat) :=
  [(".LCPI195_0", 32), ("_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE", 8)]

/-- The five bytes of `call rel32` at `site` to `a`. -/
def callBytes (site a : Nat) : List UInt8 :=
  0xE8 :: (List.range 4).map fun i ↦ UInt8.ofNat ((a + 2 ^ 32 - (site + 5) % 2 ^ 32) % 2 ^ 32 / 256 ^ i % 256)

/-! ## The text -/

/-- **The process `run` has loaded the file `f` and is at the first instruction of the entry `e`**, called from `site`, for the certified layout of the
functions `fs`, the tables `ts` and the further sections `X`; `lib` are the sections of a model library, of which no clause speaks. The thread's block
starts `k` bytes below the thread pointer, and `size` bytes of it are off the file, which ends below `top`. -/
structure P03C (e : Entry) (f : File) (fs : List FnAt) (ts : List TabAt) (X lib : List (FlatSec Instr ConstExpr))
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true) (run : EntryRun) (site k size top : Nat) : Prop where
  /-- The loaded image is the file. -/
  image : run.image.bytes = f.bytes ∧ run.image.header = f.ehdr ∧ run.image.phdrs = f.phdrs
  /-- The base is a page's address, and each segment is below `base + top`, in the address space. -/
  base : run.image.base % 4096 = 0 ∧ run.image.base + top < 2 ^ 64 ∧ ∀ p ∈ f.loadSegments, p.pVaddr + p.pMemsz ≤ top
  /-- **Code**: each section with code is the pinned program in the file, and the process has it from the file, executable and not writable. -/
  code : ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ X), P02CertSrc.hasCode s = true →
    SecCode f (layoutAddr (specOf fs ts) (layOf fs ts) X) s ∧ FixedMapping run.initial run.image s.vaddr s.byteLen true
  /-- **The thread-local pairs.** Where the pinned program has `leaq l(%rip), %rdi; callq __tls_get_addr@PLT`, the process has the linker's 12 bytes, and what
  the code behind the pair reaches from each state that the contract of `__tls_get_addr` gives, it reaches from the model's pair and from the state after
  the 12 bytes. **The premises are in the clause**, for each state `m` of the model: the contract (`TlsGetAddrSpec`), the stub (`PltJmp`), what the pair
  asks (`PairPre`), the word at the thread pointer, and that the machine's step at the 12 bytes is `MovFs0`, a reading of the instruction. -/
  pairs : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    let tp := run.fsBase - BitVec.ofNat 64 run.image.base
    ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ X), P02CertSrc.hasCode s = true → ∀ l : Label, l.endsWith "@TLSLD" = true → ∀ j,
      s.prog[j]? = (accessPair l)[0]? →
      (∀ i (h : i < relaxedBytes.length), run.initial.byteAt (run.image.base + s.vaddr + (secOffset s j + i)) = some relaxedBytes[i]) ∧
      ∃ n, Host.addrOf n = Int64.ofNat (s.vaddr + secOffset s j) ∧
        ∀ {rt : Runtime} {S : Nat} {σ : RtState}, TlsGetAddrSpec rt S tp → PltJmp "__tls_get_addr" →
          ∀ {m : MachineData}, TlsPair.PairPre rt S σ l m → ProverAsm.Runtime.WordAt m.dmem tp 8 tp.toNat →
          ∀ {s' : MachineState}, TlsPair.MovFs0 tp ⟨m, Host.addrOf n⟩ s' → ∀ {Q : MachineState → Prop},
          (∀ m', TlsPair.PairPost rt S σ tp m m' → Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (n + 2)⟩) →
          Eventually (step1 Host.exe) Q ⟨m, Host.addrOf n⟩ ∧ Eventually (step1 Host.exe) Q s'
  /-- **Read-only tables**: each table of the layout is mapped from the file, not writable and not executable, with its bytes. -/
  tables : ∀ t ∈ ts, FixedMapping run.initial run.image t.2 t.1.2.length false ∧
    BytesAt run.initial.state.data.dmem (BitVec.ofNat 64 (run.image.base + t.2)) t.1.2
  /-- **The read-only objects of the images, the relocated ones too**: mapped from the file and not writable. -/
  held : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    ∀ r ∈ proveImageAll.readOnly ++ execOnly.readOnly,
      CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + r.1) r.2 false
  /-- Their bytes, the relocated words at this base, and the distances in the jump tables. -/
  reloc : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    ImageAt proveImageAll (BitVec.ofNat 64 run.image.base) run.initial.state.data.dmem ∧
      ImageAt execOnly (BitVec.ofNat 64 run.image.base) run.initial.state.data.dmem
  /-- The loader's rule for the whole file. -/
  loaded : FileLoadedAt f (BitVec.ofNat 64 run.image.base) run.initial.state.data.dmem
  /-- **Statics**: mapped, readable, writable and not executable. -/
  statics : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    ∀ s ∈ proveImageAll.statics, CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + addrOf s.1) s.2 true
  /-- **The first call**: the statics and the calling thread's thread-locals are as the loader left them, and the process has one thread. -/
  first : FirstLoadedAt f (staticsAt (layoutAddr (specOf fs ts) (layOf fs ts) X) proveImageAll)
      (cellsIn (layoutAddr (specOf fs ts) (layOf fs ts) X) k proveImageAll) (BitVec.ofNat 64 run.image.base) (run.fsBase - BitVec.ofNat 64 k)
      run.initial.state.data.dmem ∧ run.threads = 1
  /-- Two objects have their alignment in the file and at this base. -/
  aligned : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    ∀ o ∈ alignedObjects, (addrOf o.1).toNat % o.2 = 0 ∧ (run.image.base + (addrOf o.1).toNat) % o.2 = 0
  /-- **Libraries**: the headers of each are its bytes', and its code is mapped from it, executable and not writable. -/
  libs : ∀ lib ∈ run.loader :: run.libraries, lib.LoadHeaders ∧
    ∀ seg ∈ lib.phdrs, seg.pType = PT_LOAD → seg.pFlags &&& PF_X ≠ 0 → FixedMapping run.initial lib seg.pVaddr seg.pFilesz true
  /-- Each import is bound to an address in the code of a library. -/
  bindings : ∀ b ∈ run.bindings, b.provider ∈ run.loader :: run.libraries ∧ FixedMapping run.initial b.provider b.target 1 true
  /-- **Slots**: the slot of each import that has a label in the layout holds the address that the import is bound to, `0` for none, and is not writable. Of the names in
  `loaderNames`, only a weak one has none. Each slot ends below `top`. -/
  slots : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    (∀ l ∈ loaderNames ++ (run.bindings.map (·.sym)).filter fun l ↦ (layoutAddr (specOf fs ts) (layOf fs ts) X (gotLabel l)).isSome,
      CapturedData run.initial run.image.backing (BitVec.ofNat 64 run.image.base + gotAddr l) 8 false ∧
      ProverAsm.Runtime.WordAt run.initial.state.data.dmem (BitVec.ofNat 64 run.image.base + gotAddr l) 8 ((run.bound l).getD 0) ∧ (gotAddr l).toNat + 8 ≤ top) ∧
    ∀ l ∈ loaderNames, (run.bound l).getD 0 ≠ run.image.base ∧ ((run.bound l).getD 0 = 0 → l ∈ proveImageAll.weak)
  /-- **The thread pointer**: the word there is its own address, and the thread's block has the image's thread-locals, readable and writable. -/
  thread : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    CapturedData run.initial run.image.backing run.fsBase 8 true ∧
      ProverAsm.Runtime.WordAt run.initial.state.data.dmem run.fsBase 8 run.fsBase.toNat ∧
      ∀ c ∈ proveImageAll.locals, CapturedData run.initial run.image.backing (run.fsBase + addrOf c.1) c.2 true
  /-- The thread's block is above the file. Usual on Linux, and no consequence of the file. -/
  above : k ≤ run.fsBase.toNat ∧ run.image.base + top ≤ (run.fsBase - BitVec.ofNat 64 k).toNat ∧ (run.fsBase - BitVec.ofNat 64 k).toNat + size < 2 ^ 64
  /-- **The call**: the program counter is the entry's address; the word at RSP is the address after the five bytes at `site`, which are a `call` of
  the entry in the mapped file; the stack is aligned as the calling convention asks, and the direction flag is clear. -/
  call : ∀ Lb Rf tp, letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX Lb Rf tp
    let start := run.initial.state
    start.pc = Int64.ofBitVec (BitVec.ofNat 64 run.image.base + addrOf e.label) ∧
      ProverAsm.Runtime.WordAt start.data.dmem (rspOf start.data) 8 (run.image.base + site + 5) ∧
      CapturedData run.initial run.image.backing (rspOf start.data) 8 true ∧
      FixedMapping run.initial run.image site 5 true ∧
      (∀ i (h : i < 5), run.initial.byteAt (run.image.base + site + i) = some ((callBytes site (addrOf e.label).toNat)[i]'(by simp [callBytes]; omega))) ∧
      (rspOf start.data).toNat % 16 = 8 ∧ start.data.df = false
  /-- **Nothing is mapped in the hole**, from `2 ^ 62` to `2 ^ 63`, in the file's own addresses too. -/
  hole : run.image.base < 2 ^ 62 ∧ ∀ m ∈ run.initial.maps, m.address + m.length ≤ 2 ^ 62 ∨ 2 ^ 63 + run.image.base ≤ m.address

end

end ProverAsm.P03
