module

public import ProverAsm.P03.Text
public import ProverAsm.Runtime.X64.TablesFast
import ProverAsm.Heavy

/-!
# A recording as numbers, and its tests

`scripts/p03record/record.py` stops a process at the first instruction of an entry and writes a `Rec`: the mappings, the 8-byte words of the image that
differ from the file, the libraries with the addresses that the imports are bound to, the thread's block, the registers and the word at RSP.

- `Rec.byte`: the byte of the image that the recording shows: a recorded word, or else the file's byte, or `0` behind the file's part of a segment.
- `Shows r f run`: **the one premise on the process**: the process `run` was as the recording `r` says. Nothing proves it; it is what the recorder saw.
- `RecOk`: eleven named tests, each evaluated by the kernel on the numbers of the recording, of the file (`Ctx`) and of the certificate (`lk`).
-/

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- Recorded words by their addresses. No test asks that it is a search tree: a word that `get` does not find counts as the file's. -/
inductive WTree where
  | tip
  | node (k v : Nat) (l r : WTree)

namespace WTree

def get : WTree → Nat → Option Nat
  | .tip, _ => none
  | .node k v l r, q => bif Nat.beq q k then some v else bif Nat.blt q k then l.get q else r.get q

def all (p : Nat → Nat → Bool) : WTree → Bool
  | .tip => true
  | .node k v l r => p k v && l.all p && r.all p

end WTree

/-- A loaded library: its file's identity, its base, and the addresses and sizes of its executable segments. -/
structure Lib where
  backing : Nat
  base : Nat
  exec : List (Nat × Nat)

/-- The import with the number `sym` is bound to the address `target` of the library `lib` of the list. -/
structure Bind where
  sym : Nat
  lib : Nat
  target : Nat

/-- **A recording.** The addresses of `words` are the file's; all others but `Bind.target` are the process's. -/
structure Rec where
  threads : Nat
  base : Nat
  backing : Nat
  maps : List Vma
  words : WTree
  libs : List Lib
  binds : List Bind
  /-- The thread pointer, the size of the block below it, and the bytes from the block's start to 8 bytes above the thread pointer. -/
  fs : Nat
  below : Nat
  block : List UInt8
  pc : Nat
  rsp : Nat
  ret : Nat
  df : Bool

/-- The byte `i` of the word `v`. -/
def wordByte (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i % 256)

/-- **The byte that the recording shows** at the offset `o` of the segment `p`. -/
def Rec.byte (r : Rec) (f : File) (p : Phdr) (o : Nat) : UInt8 :=
  match r.words.get ((p.pVaddr + o) / 8 * 8) with
  | some v => wordByte v ((p.pVaddr + o) % 8)
  | none => if o < p.pFilesz then (f.bytes.data[p.pOffset + o]?).getD 0 else 0

/-- The address that the import with the number `k` is bound to. -/
def Rec.bound (r : Rec) (k : Nat) : Option Nat :=
  (r.binds.find? fun b ↦ Nat.beq b.sym k).bind fun b ↦ (r.libs[b.lib]?).map fun l ↦ l.base + b.target

/-- What a recording has of a library. -/
def libOf (d : Dso) : Lib :=
  ⟨d.backing, d.base, (d.phdrs.filter fun p ↦ p.pType == PT_LOAD && p.pFlags &&& PF_X != 0).map fun p ↦ (p.pVaddr, p.pFilesz)⟩

/-- The process has the byte `b` at `a`, in its memory and in the data memory of the thread's state. -/
def At (s : Snapshot) (a : Nat) (b : UInt8) : Prop :=
  s.byteAt a = some b ∧ s.state.data.dmem.get? (BitVec.ofNat 64 a) = some b

/-- **PREMISE: the process `run` was as the recording `r` says**, at the first instruction of the entry, with the file `f` as its image. Each field is
one thing that the recorder reads. `libs` has the one comparison that no number of the recording repeats: the code of each library in memory is that
of its file. -/
structure Shows (r : Rec) (f : File) (run : EntryRun) : Prop where
  image : run.image.bytes = f.bytes ∧ run.image.header = f.ehdr ∧ run.image.phdrs = f.phdrs
  place : run.image.base = r.base ∧ run.image.backing = r.backing
  threads : run.threads = r.threads
  maps : run.initial.maps = r.maps
  memory : ∀ p ∈ f.loadSegments, ∀ o < p.pMemsz, At run.initial (r.base + (p.pVaddr + o)) (r.byte f p o)
  fs : run.fsBase = BitVec.ofNat 64 r.fs
  block : ∀ i (h : i < r.block.length), At run.initial (r.fs - r.below + i) r.block[i]
  regs : run.initial.state.pc = Int64.ofNat r.pc ∧ rspOf run.initial.state.data = BitVec.ofNat 64 r.rsp ∧ run.initial.state.data.df = r.df
  stack : ∀ i < 8, At run.initial (r.rsp + i) (wordByte r.ret i)
  bindings : run.bindings = r.binds.map fun b ↦ ⟨strK b.sym, (run.loader :: run.libraries).getD b.lib run.loader, b.target⟩
  libs : (run.loader :: run.libraries).map libOf = r.libs ∧ ∀ lib ∈ run.loader :: run.libraries, lib.LoadHeaders ∧
    ∀ seg ∈ lib.phdrs, seg.pType = PT_LOAD → seg.pFlags &&& PF_X ≠ 0 → FixedMapping run.initial lib seg.pVaddr seg.pFilesz true

/-! ## The tests -/

/-- Each address from `x` to `e` is in a mapping of the list that has `ok`; the list is sorted by address. -/
def covers (ok : Vma → Bool) : List Vma → Nat → Nat → Bool
  | [], x, e => Nat.ble e x
  | m :: ms, x, e =>
    bif ok m && Nat.ble m.address x then covers ok ms (bif Nat.ble x (m.address + m.length) then m.address + m.length else x) e else covers ok ms x e

/-- The mapping is of the segment `p` of the image: read-only, executable as `x` says, at the segment's place in the file. -/
def ofSeg (r : Rec) (p : Phdr) (x : Bool) (m : Vma) : Bool :=
  m.read && !m.write && m.exec == x && Nat.beq m.backing r.backing && Nat.beq (m.fileOffset + (r.base + p.pVaddr)) (p.pOffset + m.address)

/-- The mapping is readable and writable, and not executable. -/
def dataMap (m : Vma) : Bool := m.read && m.write && !m.exec

def loadPh (ph : List Phdr) : List Phdr := ph.filter fun p ↦ p.pType == PT_LOAD

/-- The segment `p` has the addresses from `a` to `e` in memory. -/
def inSeg (a e : Nat) (p : Phdr) : Bool := Nat.ble p.pVaddr a && Nat.ble e (p.pVaddr + p.pMemsz)

/-- **The base**: a page's address, with room for the image below `2 ^ 64`. -/
def baseOk (ph : List Phdr) (r : Rec) (top : Nat) : Bool :=
  Nat.beq (r.base % 4096) 0 && Nat.blt (r.base + top) (2 ^ 64) && (loadPh ph).all fun p ↦ Nat.ble (p.pVaddr + p.pMemsz) top

/-- **The mappings of what is not writable**: each such segment and the pages of `PT_GNU_RELRO`, each at its place in the file, and no writable
shared mapping of the image's file. -/
def mapsOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (r : Rec) : Bool :=
  (r.maps.all fun m ↦ !(Nat.beq m.backing r.backing && m.shared && m.write)) &&
    ((loadPh ph).all fun p ↦ p.pFlags &&& PF_W != 0 || p.pFlags &&& PF_R != 0 &&
      covers (ofSeg r p (p.pFlags &&& PF_X != 0)) r.maps (r.base + p.pVaddr) (r.base + p.pVaddr + p.pFilesz)) &&
    match C.frm.rel with
    | some (lo, hi) => (loadPh ph).any fun p ↦ inSeg lo (pageAlignDown hi) p &&
        covers (ofSeg r p false) r.maps (r.base + lo) (r.base + pageAlignDown hi)
    | none => true

/-- **A recorded word has a cause**: a relocation at its address, the dynamic section, or a place that the program can write, off the statics `S`. -/
def wordOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (S : List (Nat × Nat)) (k : Nat) : Bool :=
  Nat.beq (k % 8) 0 && ((C.rels.hit k 1).any (fun q ↦ Nat.beq q.offset k) || C.frm.dyn.any (fun p ↦ Nat.ble p.1 k && Nat.ble (k + 8) p.2) ||
    ((loadPh ph).all fun p ↦ p.pFlags &&& PF_W != 0 || Nat.ble (k + 8) p.pVaddr || Nat.ble (p.pVaddr + p.pFilesz) k) &&
      (match C.frm.rel with
        | some (lo, hi) => Nat.ble (k + 8) lo || Nat.ble (pageAlignDown hi) k
        | none => true) &&
      S.all fun t ↦ Nat.ble (k + 8) t.1 || Nat.ble (t.1 + t.2) k)

def wordsOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (S : List (Nat × Nat)) (r : Rec) : Bool := r.words.all fun k _ ↦ wordOk C ph S k

/-- **A relative relocation is done** in what is protected after relocation and in the statics `S`: the word is the base and the addend. -/
def relaOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (S : List (Nat × Nat)) (r : Rec) (q : Rela) : Bool :=
  !(q.rType == R_X86_64_RELATIVE && (relroK C.frm q.offset 8 || within S q.offset 8)) ||
    Nat.beq (q.offset % 8) 0 && (loadPh ph).any (inSeg q.offset (q.offset + 8)) &&
      match r.words.get q.offset with
      | some v => Nat.beq v ((r.base + q.addend.toBitVec.toNat) % 2 ^ 64)
      | none => false

def relasOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (S : List (Nat × Nat)) (r : Rec) : Bool := C.rels.list.all (relaOk C ph S r)

/-- **The statics are mapped**, readable, writable and not executable. -/
def staticsOk (ph : List Phdr) (lk : Nat → Option Nat) (ss : List (Label × Nat)) (r : Rec) : Bool :=
  ss.all fun s ↦ match lk (labelKey s.1) with
    | some a => (loadPh ph).any (inSeg a (a + s.2)) && covers dataMap r.maps (r.base + a) (r.base + a + s.2)
    | none => false

/-- **Each binding goes to the code of a library.** -/
def bindsOk (r : Rec) : Bool :=
  r.binds.all fun b ↦ okS b.sym && match r.libs[b.lib]? with
    | some l => l.exec.any fun e ↦ Nat.ble e.1 b.target && Nat.blt b.target (e.1 + e.2)
    | none => false

/-- The slot at `a` is protected after relocation and holds `v`. -/
def slotIs (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (r : Rec) (a v : Nat) : Bool :=
  Nat.beq (a % 8) 0 && relroK C.frm a 8 && (loadPh ph).any (inSeg a (a + 8)) && Nat.blt v (2 ^ 64) && match r.words.get a with
    | some w => Nat.beq w v
    | none => false

/-- **The slots hold the addresses of the bindings**: for the imports `names`, where only a name of `weak` can have none, and for each binding
whose slot has a label. -/
def slotsOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (names weak : List Label) (r : Rec) : Bool :=
  (names.all fun l ↦ match lk (labelKey (gotLabel l)) with
    | some a =>
      let v := (r.bound (labelKey l)).getD 0
      slotIs C ph r a v && !Nat.beq v r.base && (!Nat.beq v 0 || weak.contains l)
    | none => false) &&
  r.binds.all fun b ↦ match lk (labelKey (gotLabel (strK b.sym))) with
    | some a => slotIs C ph r a ((r.bound b.sym).getD 0)
    | none => true

/-- **The thread's block**: above the image, mapped as data, its own address at the thread pointer, and room for each of the thread-locals `ls`. -/
def threadOk (lk : Nat → Option Nat) (ls : List (Label × Nat)) (r : Rec) (size top : Nat) : Bool :=
  Nat.beq r.block.length (r.below + 8) && Nat.ble (r.base + top + r.below) r.fs && Nat.blt (r.fs - r.below + size) (2 ^ 64) &&
    Nat.ble (r.fs + 8) (2 ^ 64) && covers dataMap r.maps (r.fs - r.below) (r.fs + 8) && Nat.beq (leNat (r.block.drop r.below)) r.fs &&
    ls.all fun s ↦ match tlsOff (adrOf lk) r.below s.1 with
      | some v => Nat.ble (v + s.2) r.below
      | none => false

/-- **The first call**: one thread, and the thread-locals `T` hold the file's first bytes. -/
def firstCallOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (T : List (Nat × Nat)) (r : Rec) : Bool :=
  Nat.beq r.threads 1 && T.all fun c ↦ match cellB C ph c.1 c.2 with
    | some bs => (r.block.drop c.1).take c.2 == bs
    | none => false

/-- **The call**: the program counter is at the entry `a`, the word at RSP is the address after `site`, where the file has a `call` of `a`; the stack
and the direction flag are as the calling convention asks. -/
def callOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (r : Rec) (site a : Nat) : Bool :=
  Nat.beq r.pc (r.base + a) && Nat.beq r.ret (r.base + site + 5) && Nat.beq (r.rsp % 16) 8 && Nat.ble (r.rsp + 8) (2 ^ 64) && !r.df &&
    covers dataMap r.maps r.rsp (r.rsp + 8) &&
    (loadPh ph).any fun p ↦ p.pFlags &&& PF_X != 0 && p.pFlags &&& PF_W == 0 && Nat.ble p.pVaddr site && Nat.ble (site + 5) (p.pVaddr + p.pFilesz) &&
      bytesK C.t (p.pOffset + (site - p.pVaddr)) (callBytes site a)

/-- An address that the loader and the program leave as the file has it: in a segment that is not writable, in the pages protected after relocation, or
in one of the ranges `S`. -/
def Prot (C : ProverAsm.Runtime.X64.Ctx) (L : List Phdr) (S : List (Nat × Nat)) (a : Nat) : Prop :=
  (∃ p ∈ L, p.pFlags &&& PF_W = 0 ∧ p.pVaddr ≤ a ∧ a < p.pVaddr + p.pFilesz) ∨
    (∃ lo hi, C.frm.rel = some (lo, hi) ∧ lo ≤ a ∧ a < pageAlignDown hi) ∨ ∃ t ∈ S, t.1 ≤ a ∧ a < t.1 + t.2

/-! ## Tests of the file, once for a file -/

/-- The object `g` is in a segment that is only read, or in the pages that are protected after relocation. -/
def heldOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (g : Rg) : Bool :=
  match lk (labelKey g.1) with
  | some a => ((loadPh ph).any fun p ↦ p.pFlags &&& PF_W == 0 && p.pFlags &&& PF_X == 0 && Nat.ble p.pVaddr (a + g.2.1) &&
        Nat.ble (a + g.2.1 + g.2.2) (p.pVaddr + p.pFilesz)) ||
      match C.frm.rel with
      | some (lo, hi) => Nat.ble lo (a + g.2.1) && Nat.ble (a + g.2.1 + g.2.2) (pageAlignDown hi)
      | none => false
  | none => false

/-- The table is in a segment that is only read. -/
def tableOk (ph : List Phdr) (t : TabAt) : Bool :=
  (loadPh ph).any fun p ↦ p.pFlags &&& PF_W == 0 && p.pFlags &&& PF_X == 0 && Nat.ble p.pVaddr t.2 &&
    Nat.ble (t.2 + t.1.2.length) (p.pVaddr + p.pFilesz)

def alignedOk (lk : Nat → Option Nat) : Bool :=
  alignedObjects.all fun o ↦ match lk (labelKey o.1) with
    | some a => Nat.beq (a % o.2) 0
    | none => false

/-- **What the certificate of a linked file gives**, for the layout of `fs`, `ts` and `X` with the look-up `lk` of an address, and the file as the
numbers `C` and `ph`. That a parsed file has `tab` and `phdrs` is the parser's part. -/
structure FileCert (f : File) (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (fs : List FnAt) (ts : List TabAt)
    (X : List (FlatSec Instr ConstExpr)) : Prop where
  tab : FileTab f C
  phdrs : f.phdrs = ph
  relocs : relocsK (loadPh ph) C = true
  address : ∀ l, layoutAddr (specOf fs ts) (layOf fs ts) X l = lk (labelKey l)
  code : ∀ s ∈ fs.map fnSec ++ (ts.map tabSec ++ X), P02CertSrc.hasCode s = true → SecCode f (layoutAddr (specOf fs ts) (layOf fs ts) X) s
  cut : ts.all (cutK C) = true
  prove : imageOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) proveImageAll = true
  exec : imageOk f (layoutAddr (specOf fs ts) (layOf fs ts) X) ProverX64V3Clmul.Execute.ExecOnce.execOnly = true
  held : (roRg proveImageAll ++ roRg ProverX64V3Clmul.Execute.ExecOnce.execOnly).all (heldOk C ph lk) = true
  tables : ts.all (tableOk ph) = true
  aligned : alignedOk lk = true

/-- **Nothing is mapped in the hole.** -/
def holeOk (r : Rec) : Bool := Nat.blt r.base (2 ^ 62) && r.maps.all fun m ↦ Nat.ble (m.address + m.length) (2 ^ 62) || Nat.ble (2 ^ 63 + r.base) m.address

/-- **The tests of a recording**, for the image `I`, the imports `names` and the entry at `a`, called from `site`. -/
structure RecOk (C : ProverAsm.Runtime.X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (I : Image) (names : List Label) (r : Rec) (a site size top : Nat) : Prop where
  base : baseOk ph r top = true
  maps : mapsOk C ph r = true
  words : wordsOk C ph (staticsAt (adrOf lk) I) r = true
  relas : relasOk C ph (staticsAt (adrOf lk) I) r = true
  statics : staticsOk ph lk I.statics r = true
  binds : bindsOk r = true
  slots : slotsOk C ph lk names I.weak r = true
  thread : threadOk lk I.locals r size top = true
  first : firstCallOk C ph (cellsIn (adrOf lk) r.below I) r = true
  call : callOk C ph r site a = true
  hole : holeOk r = true

end

end ProverAsm.P03
