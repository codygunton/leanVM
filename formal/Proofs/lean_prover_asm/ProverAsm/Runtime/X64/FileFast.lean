module

public import ProverAsm.Runtime.X64.KeyName
public import ProverAsm.Runtime.X64.LoadedFile
import ProverAsm.Heavy

/-!
# `imageOk` with search trees

`imageOk` reads the list of all relocations for each object, and the array of the file's bytes. Here the file is a context `C` of numbers:

- `img t n`: the `n` bytes of the tree `t`, 1024 bytes to a leaf;
- `Frm`: the segments, `PT_GNU_RELRO` and `PT_DYNAMIC`;
- `RTree`: the relocations in the file's order, with bounds of their offsets.

`FileTab f C` says that `C` stands for the parsed file `f`: a statement on the parser's result, proved once for a file. The objects come in
as rows with the numbers of their names (`KeyName.lean`). `imageOk_of_fast`: the tests on the rows give `imageOk`. Each test is a
`List.all`, so it can be cut (`all_flatten`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (tableAlign)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The file in numbers -/

/-- The byte of the tree at `i`. -/
def byteN (t : NatTree) (i : Nat) : Nat := (t.get (i / 1024) >>> (8 * (i % 1024))) % 256

def imgByte (t : NatTree) (i : Nat) : UInt8 := UInt8.ofNat (byteN t i)

/-- **The `n` bytes of the tree.** -/
def img (t : NatTree) (n : Nat) : ByteArray := ⟨Array.ofFn (n := n) fun i ↦ imgByte t i⟩

/-- A `PT_LOAD` segment: from `lo` to `hi`, at `off` in the file; readable, not writable, executable. -/
structure Seg where
  lo : Nat
  hi : Nat
  off : Nat
  rd : Bool
  ro : Bool
  ex : Bool

structure Frm where
  segs : List Seg
  rel : Option (Nat × Nat)
  dyn : List (Nat × Nat)

def segOf (p : Phdr) : Seg :=
  ⟨p.pVaddr, p.pVaddr + p.pFilesz, p.pOffset, p.pFlags &&& PF_R != 0, p.pFlags &&& PF_W == 0, p.pFlags &&& PF_X != 0⟩

def frameOf (f : File) : Frm where
  segs := f.loadSegments.map segOf
  rel := match f.phdrs.filter fun p ↦ p.pType == PT_GNU_RELRO with
    | [p] => some (p.pVaddr, p.pVaddr + p.pMemsz)
    | _ => none
  dyn := (f.phdrs.filter fun p ↦ p.pType == PT_DYNAMIC).map fun p ↦ (p.pVaddr, p.pVaddr + p.pMemsz)

/-- The 8 bytes from `o` meet the `k` bytes from `a`. -/
def hits (a k o : Nat) : Bool := !(Nat.ble (o + 8) a || Nat.ble (a + k) o)

/-- Relocations in the list's order, with bounds of their offsets. -/
inductive RTree where
  | leaf (lo hi : Nat) (rs : List Rela)
  | node (lo hi : Nat) (l r : RTree)

namespace RTree

def list : RTree → List Rela
  | leaf _ _ rs => rs
  | node _ _ l r => l.list ++ r.list

def inB (lo hi : Nat) (r : Rela) : Bool := Nat.ble lo r.offset && Nat.ble r.offset hi

def wf : RTree → Bool
  | leaf lo hi rs => rs.all (inB lo hi)
  | node lo hi l r => l.list.all (inB lo hi) && r.list.all (inB lo hi) && l.wf && r.wf

/-- The relocations that touch the `k` bytes from `a`. -/
def hit (a k : Nat) : RTree → List Rela
  | leaf lo hi rs => bif Nat.ble (hi + 8) a || Nat.ble (a + k) lo then [] else rs.filter fun r ↦ hits a k r.offset
  | node lo hi l r => bif Nat.ble (hi + 8) a || Nat.ble (a + k) lo then [] else l.hit a k ++ r.hit a k

end RTree

/-- The file in numbers. -/
structure Ctx where
  t : NatTree
  n : Nat
  frm : Frm
  rels : RTree

/-- **`C` stands for the parsed file `f`**, and `f` is a file that a loader starts and binds at once, with relocations of 8 bytes only. -/
structure FileTab (f : File) (C : Ctx) : Prop where
  bytes : f.bytes = img C.t C.n
  frame : frameOf f = C.frm
  list : C.rels.list = f.relas
  wf : C.rels.wf = true
  wide : ∀ r ∈ f.relas, relaWidth f.ehdr.eMachine f.dynsym r = some 8
  now : f.bindsNow = true
  dyn : f.ehdr.eType = ET_DYN

/-! ## The tests on ranges -/

def relroK (F : Frm) (a k : Nat) : Bool :=
  match F.rel with
  | some (lo, hi) => Nat.ble lo a && Nat.ble (a + k) hi && Nat.ble (pageAlignDown lo) (pageAlignDown a) &&
      Nat.ble (pageAlignUp (a + k)) (pageAlignDown hi)
  | none => false

/-- The loader writes a byte of the range by itself. -/
def dynK (F : Frm) (a k : Nat) : Bool := F.dyn.any fun p ↦ !(Nat.ble p.2 a || Nat.ble (a + k) p.1)

/-- **Where the `k` bytes from `a` are in the file**, if the program and the loader leave them as they are. -/
def placeK (C : Ctx) (a k : Nat) : Option Nat :=
  match C.frm.segs.find? fun s ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi with
  | some s =>
    bif s.rd && (s.ro || relroK C.frm a k) && (C.rels.hit a k).isEmpty && !dynK C.frm a k &&
      Nat.ble (s.off + (a - s.lo) + k) C.n then some (s.off + (a - s.lo)) else none
  | none => none

/-- The tree has the bytes `bs` from `o`. -/
def bytesK (t : NatTree) : Nat → List UInt8 → Bool
  | _, [] => true
  | o, b :: bs => Nat.beq (byteN t o) b.toNat && bytesK t (o + 1) bs

def partAt (C : Ctx) (a : Nat) (bs : List UInt8) : Bool :=
  match placeK C a bs.length with
  | some o => bytesK C.t o bs
  | none => false

/-- The numbers of the first five characters `.LCPI`: only such a name has an alignment. -/
def alignedKey : Nat := labelKey ".LCPI"

def alignK (k a : Nat) : Bool :=
  Nat.beq (a % 32) 0 || !Nat.beq (k % 257 ^ 5) alignedKey || Nat.beq (a % tableAlign (strK k)) 0

/-! ## The tests on the rows -/

def tableK (C : Ctx) (lk : Nat → Option Nat) (r : Nat × List UInt8) : Bool :=
  okS r.1 && match lk r.1 with
    | some a => partAt C a r.2 && alignK r.1 a
    | none => false

def partK (C : Ctx) (lk : Nat → Option Nat) (r : Nat × Nat × List UInt8) : Bool :=
  okS r.1 && match lk r.1 with
    | some a => partAt C (a + r.2.1) r.2.2
    | none => false

/-- The one relocation at the 8 bytes from `a`, a relative one: its addend. -/
def relAt (C : Ctx) (a : Nat) : Option Nat :=
  match C.rels.hit a 8 with
  | [r] => bif Nat.beq r.offset a && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && relroK C.frm a 8 then
      some r.addend.toBitVec.toNat else none
  | _ => none

def slotK (C : Ctx) (lk : Nat → Option Nat) (r : Nat × Nat × Nat) : Bool :=
  okS r.1 && okS r.2.2 && match lk r.1, lk r.2.2 with
    | some a, some b => Nat.ble (a + r.2.1 + 8) (2 ^ 64) && (match relAt C (a + r.2.1) with
        | some v => Nat.beq v b
        | none => false)
    | _, _ => false

/-- The four bytes from `o`. -/
def wordN (t : NatTree) (o : Nat) : Nat :=
  byteN t o + 256 * (byteN t (o + 1) + 256 * (byteN t (o + 2) + 256 * (byteN t (o + 3) + 256 * 0)))

/-- The entries from the address `b` of the jump table at `a`, with the targets `ks`. -/
def jumpsK (C : Ctx) (lk : Nat → Option Nat) (a : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | b, k :: ks => okS k && (match placeK C b 4, lk k with
      | some o, some v => BitVec.ofNat 64 a + (BitVec.ofNat 32 (wordN C.t o)).signExtend 64 == BitVec.ofNat 64 v
      | _, _ => false) && jumpsK C lk a (b + 4) ks

def jumpK (C : Ctx) (lk : Nat → Option Nat) (r : Nat × List Nat) : Bool :=
  okS r.1 && match lk r.1 with
    | some a => jumpsK C lk a a r.2
    | none => false

/-- The byte at `a` is one of the file, or of a word that a relative relocation writes. -/
def byteK (C : Ctx) (a : Nat) : Bool :=
  (placeK C a 1).isSome || match C.rels.hit a 1 with
    | r :: _ => (relAt C r.offset).isSome
    | [] => false

def bytesFrom (C : Ctx) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => byteK C a && bytesFrom C (a + 1) n

def readK (C : Ctx) (lk : Nat → Option Nat) (r : Nat × Nat) : Bool :=
  okS r.1 && match lk r.1 with
    | some a => bytesFrom C a r.2
    | none => false

/-- `File.loadSegmentsDisjoint`, with the file's size as a number. -/
def loadsK (loads : List Phdr) (n : Nat) : Bool :=
  (loads.all fun p ↦
    decide (p.pMemsz > 0) && decide (p.pFilesz ≤ p.pMemsz) && decide (p.pOffset + p.pFilesz ≤ n) &&
      decide (p.pVaddr % PAGE_SIZE == p.pOffset % PAGE_SIZE) &&
      decide (pageAlignUp (p.pVaddr + p.pMemsz) PAGE_SIZE < 2 ^ 64)) &&
  (List.range loads.length).all fun i ↦
    (List.range loads.length).all fun j ↦
      if i == j then true
      else match loads[i]?, loads[j]? with
        | some p1, some p2 =>
          let s1 := pageAlignDown p1.pVaddr PAGE_SIZE
          let e1 := pageAlignUp (p1.pVaddr + p1.pMemsz) PAGE_SIZE
          let s2 := pageAlignDown p2.pVaddr PAGE_SIZE
          let e2 := pageAlignUp (p2.pVaddr + p2.pMemsz) PAGE_SIZE
          decide (e1 ≤ s2 ∨ e2 ≤ s1)
        | _, _ => true

/-- `relocsOk`. -/
def relocsK (loads : List Phdr) (C : Ctx) : Bool :=
  (C.rels.list.all fun r ↦ !dynK C.frm r.offset 8) &&
    (C.frm.segs.all fun s ↦ !s.ro || (C.rels.hit s.lo (s.hi - s.lo)).isEmpty && !dynK C.frm s.lo (s.hi - s.lo)) &&
    loadsK loads C.n

/-- The image `I` in numbers. -/
structure ImgK where
  tables : List (Nat × List UInt8)
  parts : List (Nat × Nat × List UInt8)
  slots : List (Nat × Nat × Nat)
  jumps : List (Nat × List Nat)
  reads : List (Nat × Nat)

/-- **The rows are the image's objects.** Each field is `rfl` for literal lists. -/
structure IsRows (I : Image) (R : ImgK) : Prop where
  tables : I.tables = R.tables.map fun r ↦ (strK r.1, r.2)
  parts : I.parts = R.parts.map fun r ↦ (strK r.1, r.2)
  slots : I.slots = R.slots.map fun r ↦ (strK r.1, r.2.1, strK r.2.2)
  jumps : I.jumps = R.jumps.map fun r ↦ (strK r.1, r.2.map strK)
  reads : I.reads = R.reads.map fun r ↦ (strK r.1, r.2)

end

public section

/-- A test of a list, from the tests of its pieces. -/
theorem all_flatten {α : Type} {p : α → Bool} {Ls : List (List α)} (h : ∀ L ∈ Ls, L.all p = true) : Ls.flatten.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp hx
  exact List.all_eq_true.mp (h L hL) x hx

/-! ## The relocations -/

theorem hits_iff {a k o : Nat} : hits a k o = true ↔ a < o + 8 ∧ o < a + k := by
  unfold hits
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]
  omega

namespace RTree

private theorem out_nil {lo hi a k : Nat} {rs : List Rela} (h : rs.all (inB lo hi) = true)
    (ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) = true) : rs.filter (fun r ↦ hits a k r.offset) = [] := by
  rw [List.filter_eq_nil_iff]
  intro r hr
  have hb := List.all_eq_true.mp h r hr
  simp only [inB, Bool.and_eq_true, Nat.ble_eq] at hb
  simp only [Bool.or_eq_true, Nat.ble_eq] at ho
  simp only [hits, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Nat.ble_eq]
  omega

theorem hit_eq {a k : Nat} : ∀ {t : RTree}, t.wf = true → t.hit a k = t.list.filter fun r ↦ hits a k r.offset
  | leaf lo hi rs, h => by
    unfold hit
    cases ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) with
    | false => rfl
    | true => exact (out_nil h ho).symm
  | node lo hi l r, h => by
    simp only [wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    unfold hit list
    rw [List.filter_append]
    cases ho : (Nat.ble (hi + 8) a || Nat.ble (a + k) lo) with
    | false => rw [Bool.cond_false, hit_eq h3, hit_eq h4]
    | true => rw [Bool.cond_true, out_nil h1 ho, out_nil h2 ho]; rfl

end RTree

variable {f : File} {C : Ctx}

namespace FileTab

variable (h : FileTab f C)
include h

theorem touch_eq {r : Rela} (hr : r ∈ f.relas) (a k : Nat) : f.relaTouches a k r = hits a k r.offset := by
  unfold File.relaTouches hits
  rw [h.wide r hr]
  dsimp only
  rw [show decide (r.offset + 8 ≤ a ∨ a + k ≤ r.offset) = (Nat.ble (r.offset + 8) a || Nat.ble (a + k) r.offset) from by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq]]

theorem hit_filter (a k : Nat) : f.relas.filter (f.relaTouches a k) = C.rels.hit a k := by
  rw [RTree.hit_eq h.wf, h.list]
  exact List.filter_congr fun _ hr ↦ h.touch_eq hr a k

theorem free_of {a k : Nat} (hf : (C.rels.hit a k).isEmpty = true) : f.noRelasInRange a k = true := by
  rw [← h.hit_filter, List.isEmpty_iff, List.filter_eq_nil_iff] at hf
  unfold File.noRelasInRange
  rw [List.all_eq_true]
  intro r hr
  simpa using hf r hr

theorem relro_eq (a k : Nat) : f.inRelro a k = relroK C.frm a k := by
  rw [← h.frame]
  unfold File.inRelro relroK frameOf
  dsimp only
  generalize f.phdrs.filter _ = l
  match l with
  | [] => rfl
  | [p] =>
    dsimp only
    simp only [← Nat.ble_eq, Bool.decide_eq_true]
  | _ :: _ :: _ => rfl

theorem writes_eq (a k : Nat) : loaderWrites f a k = dynK C.frm a k := by
  have hl : f.lazyBindWords = [] := by
    unfold File.lazyBindWords
    rw [h.now]
    rfl
  unfold loaderWrites dynK
  rw [hl, ← h.frame]
  unfold frameOf
  rw [List.any_nil, Bool.or_false, List.any_map, List.any_filter]
  refine congrArg f.phdrs.any (funext fun p ↦ ?_)
  simp only [Function.comp_apply]
  congr 2

theorem size_eq : f.bytes.size = C.n := by
  rw [h.bytes]
  exact Array.size_ofFn

/-- The `k` bytes of the file from `o`. -/
theorem extract_eq {o k : Nat} (hn : o + k ≤ C.n) :
    (f.bytes.extract o (o + k)).data.toList = (List.range k).map fun i ↦ imgByte C.t (o + i) := by
  rw [h.bytes]
  refine List.ext_getElem? fun i ↦ ?_
  rw [Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract, List.getElem?_map]
  unfold img
  dsimp only
  by_cases hi : i < k
  · rw [List.getElem?_range hi, ite_eq_left (by simp; omega), Array.getElem?_ofFn, dite_eq_left (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hi), ite_eq_right (by simp; omega)]
    rfl

/-- **A range that `placeK` finds is `fileBytes`.** -/
theorem place_bytes {a k o : Nat} (hp : placeK C a k = some o) :
    fileBytes f a k = some ((List.range k).map fun i ↦ imgByte C.t (o + i)) := by
  unfold placeK at hp
  have hs : C.frm.segs = f.loadSegments.map segOf := by rw [← h.frame]; rfl
  rw [hs, List.find?_map] at hp
  have hg : ((fun s : Seg ↦ Nat.ble s.lo a && Nat.ble (a + k) s.hi) ∘ segOf) =
      fun p : Phdr ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) := by
    funext p
    simp only [Function.comp_apply, segOf, ← Nat.ble_eq, Bool.decide_eq_true]
  rw [hg] at hp
  unfold fileBytes
  cases e : f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + k ≤ p.pVaddr + p.pFilesz) with
  | none =>
    rw [e] at hp
    cases hp
  | some p =>
    rw [e] at hp
    dsimp only [Option.map_some] at hp ⊢
    cases hc : (segOf p).rd && ((segOf p).ro || relroK C.frm a k) && (C.rels.hit a k).isEmpty && !dynK C.frm a k &&
        Nat.ble ((segOf p).off + (a - (segOf p).lo) + k) C.n with
    | false =>
      rw [hc] at hp
      cases hp
    | true =>
      rw [hc, Bool.cond_true] at hp
      obtain rfl := Option.some.inj hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      rw [h.free_of h3, h.relro_eq, h.writes_eq]
      simp only [segOf] at h1 h2 h5 ⊢
      rw [h1, h2, h4]
      exact congrArg some (h.extract_eq h5)

end FileTab

/-! ## The tests on the rows -/

theorem bytesK_eq {t : NatTree} : ∀ {bs : List UInt8} {o : Nat}, bytesK t o bs = true →
    (List.range bs.length).map (fun i ↦ imgByte t (o + i)) = bs
  | [], _, _ => rfl
  | b :: bs, o, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (Eq.trans (List.map_congr_left fun i _ ↦ ?_) (bytesK_eq h2))
    · rw [Nat.add_zero, imgByte, Nat.eq_of_beq_eq_true h1]
      exact UInt8.ofNat_toNat
    · exact congrArg (imgByte t) (show o + (i + 1) = o + 1 + i by omega)

variable {adr : Label → Option Nat} {lk : Nat → Option Nat} (h : FileTab f C) (hk : ∀ l, adr l = lk (labelKey l))

include h in
theorem partAt_eq {a : Nat} {bs : List UInt8} (hp : partAt C a bs = true) : fileBytes f a bs.length = some bs := by
  unfold partAt at hp
  split at hp
  · next o ho => rw [h.place_bytes ho, bytesK_eq hp]
  · cases hp

private theorem all_mem {α : Type} {L : List α} {p : α → Bool} (h : L.all p = true) {x : α} (hx : x ∈ L) : p x = true :=
  List.all_eq_true.mp h x hx

private theorem align_one {l : Label} (h : Nat.beq (labelKey l % 257 ^ 5) alignedKey = false) : tableAlign l = 1 := by
  unfold tableAlign
  rw [ite_eq_right fun hm ↦ ?_, ite_eq_right fun hm ↦ ?_]
  all_goals
    refine absurd (all_mem (p := fun l ↦ Nat.beq (labelKey l % 257 ^ 5) alignedKey) (by decide +kernel) hm) ?_
    rw [h]
    decide

private theorem align_dvd (l : Label) : tableAlign l ∣ 32 := by
  unfold tableAlign
  split
  · decide
  · split <;> decide

theorem alignK_ok {k a : Nat} (hs : okS k = true) (ha : alignK k a = true) : (a % tableAlign (strK k) == 0) = true := by
  simp only [alignK, Bool.or_eq_true, Bool.not_eq_true'] at ha
  rw [beq_iff_eq]
  rcases ha with (ha | ha) | ha
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (align_dvd _) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true ha)))
  · rw [align_one (by rwa [key_strK hs]), Nat.mod_one]
  · exact Nat.eq_of_beq_eq_true ha

include hk in
theorem adr_strK {k : Nat} (hs : okS k = true) : adr (strK k) = lk k := by rw [hk, key_strK hs]

section
include h hk

theorem tableK_ok {r : Nat × List UInt8} (ht : tableK C lk r = true) :
    (partOk f adr (strK r.1) 0 r.2 && tableAlignOk adr (strK r.1)) = true := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
  unfold partOk tableAlignOk
  rw [adr_strK hk hs]
  split at ht
  · next a e =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
    rw [e]
    dsimp only
    rw [Nat.add_zero, partAt_eq h h1, alignK_ok hs h2]
    simp
  · cases ht

theorem partK_ok {r : Nat × Nat × List UInt8} (ht : partK C lk r = true) : partOk f adr (strK r.1) r.2.1 r.2.2 = true := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
  unfold partOk
  rw [adr_strK hk hs]
  split at ht
  · next a e =>
    rw [e]
    dsimp only
    rw [partAt_eq h ht]
    simp
  · cases ht

omit hk in
theorem relAt_ok {a v : Nat} (hr : relAt C a = some v) : ∃ r : Rela, C.rels.hit a 8 = [r] ∧ r.offset = a ∧
    r.rType = R_X86_64_RELATIVE ∧ r.symIdx = 0 ∧ f.inRelro a 8 = true ∧ r.addend.toBitVec.toNat = v := by
  unfold relAt at hr
  split at hr
  · next r e =>
    cases hc : Nat.beq r.offset a && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && relroK C.frm a 8 with
    | false =>
      rw [hc] at hr
      cases hr
    | true =>
      rw [hc] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨r, e, Nat.eq_of_beq_eq_true hc.1.1.1, hc.1.1.2, hc.1.2, (h.relro_eq a 8).trans hc.2, Option.some.inj hr⟩
  · cases hr

theorem slotK_ok {r : Nat × Nat × Nat} (ht : slotK C lk r = true) : slotOk f adr (strK r.1, r.2.1, strK r.2.2) = true := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hs1, hs2⟩ := Bool.and_eq_true_iff.mp hs
  unfold slotOk
  rw [adr_strK hk hs1, adr_strK hk hs2]
  split at ht
  · next a b ea eb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
    rw [ea, eb]
    dsimp only
    split at h2
    · next v ev =>
      obtain ⟨q, q1, q2, q3, q4, q5, q6⟩ := relAt_ok h ev
      rw [h.hit_filter, q1, q5, h.dyn]
      dsimp only
      rw [q2, q3, q4, q6, Nat.eq_of_beq_eq_true h2]
      have h1 := Nat.le_of_ble_eq_true h1
      simp
      omega
    · cases h2
  · cases ht

omit h hk in
private theorem word_eq (t : NatTree) (o : Nat) :
    leNat ((List.range 4).map fun i ↦ imgByte t (o + i)) = wordN t o := by
  have e : ∀ i, (imgByte t i).toNat = byteN t i := fun i ↦ by
    unfold imgByte
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_mod _ _
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, leNat, e, wordN, Nat.add_zero]

omit hk h in
theorem jumpsK_ok (h : FileTab f C) (hk : ∀ l, adr l = lk (labelKey l)) {a : Nat} : ∀ {ks : List Nat} {b : Nat},
    jumpsK C lk a b ks = true → ∀ i < ks.length,
      (match fileBytes f (b + 4 * i) 4, (ks.map strK)[i]?.bind adr with
        | some bs, some t => bs.length == 4 &&
            BitVec.ofNat 64 a + (BitVec.ofNat 32 (leNat bs)).signExtend 64 == BitVec.ofNat 64 t
        | _, _ => false) = true
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k :: ks, b, hj, i, hi => by
    simp only [jumpsK, Bool.and_eq_true] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    cases i with
    | zero =>
      split at h2
      · next o v eo ev =>
        rw [Nat.mul_zero, Nat.add_zero, h.place_bytes eo, List.map_cons, List.getElem?_cons_zero, Option.bind_some,
          adr_strK hk h1, ev]
        dsimp only
        rw [word_eq, h2]
        rfl
      · cases h2
    | succ i =>
      rw [List.map_cons, List.getElem?_cons_succ, show b + 4 * (i + 1) = b + 4 + 4 * i by omega]
      exact jumpsK_ok h hk h3 i (Nat.lt_of_succ_lt_succ hi)

theorem jumpK_ok {r : Nat × List Nat} (ht : jumpK C lk r = true) : jumpOk f adr (strK r.1, r.2.map strK) = true := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
  unfold jumpOk
  dsimp only
  rw [adr_strK hk hs]
  split at ht
  · next a e =>
    rw [e]
    dsimp only
    rw [List.all_eq_true]
    intro i hi
    rw [List.length_map, List.mem_range] at hi
    exact jumpsK_ok h hk ht i hi
  · cases ht

omit hk in
theorem byteK_ok {a : Nat} (hb : byteK C a = true) : byteOk f a = true := by
  unfold byteOk
  rcases Bool.or_eq_true_iff.mp hb with hb | hb
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hb
    rw [h.place_bytes ho]
    rfl
  · split at hb
    · next r rs e =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨q, q1, q2, q3, q4, q5, -⟩ := relAt_ok h hv
      have hm : r ∈ C.rels.list.filter fun r ↦ hits a 1 r.offset := by
        rw [← RTree.hit_eq h.wf, e]
        exact List.mem_cons_self
      obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
      rw [hits_iff] at m2
      have e : r = q := by
        have : r ∈ C.rels.hit r.offset 8 := by
          rw [RTree.hit_eq h.wf]
          refine List.mem_filter.mpr ⟨m1, ?_⟩
          rw [hits_iff]
          omega
        rw [q1] at this
        exact List.mem_singleton.mp this
      subst e
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, h.list ▸ m1, ?_⟩))
      rw [h.hit_filter, q1, q3, q4, q5, h.dyn]
      simp
      omega
    · cases hb

omit hk in
private theorem bytesFrom_ok : ∀ {n a : Nat}, bytesFrom C a n = true → ∀ i < n, byteOk f (a + i) = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, hb, i, hi => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
    cases i with
    | zero => exact byteK_ok h h1
    | succ i =>
      have := bytesFrom_ok h2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [show a + (i + 1) = a + 1 + i by omega]

theorem readK_ok {r : Nat × Nat} (ht : readK C lk r = true) : readOk f adr (strK r.1, r.2) = true := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
  unfold readOk
  dsimp only
  rw [adr_strK hk hs]
  split at ht
  · next a e =>
    rw [e]
    dsimp only
    rw [List.all_eq_true]
    exact fun i hi ↦ bytesFrom_ok h ht i (List.mem_range.mp hi)
  · cases ht

omit hk in
theorem relocsK_ok (hr : relocsK f.loadSegments C = true) : relocsOk f = true := by
  simp only [relocsK, Bool.and_eq_true] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  unfold relocsOk
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro r hr
    have := List.all_eq_true.mp h1 r (h.list ▸ hr)
    rw [h.writes_eq, this, Bool.or_true]
  · rw [List.all_eq_true]
    intro p hp
    rw [← h.frame] at h2
    have := List.all_eq_true.mp h2 (segOf p) (List.mem_map_of_mem hp)
    rcases Bool.or_eq_true_iff.mp this with this | this
    · have e : (p.pFlags &&& PF_W != 0) = true := this
      rw [e, Bool.true_or]
    · obtain ⟨t1, t2⟩ := Bool.and_eq_true_iff.mp this
      simp only [segOf, Nat.add_sub_cancel_left] at t1 t2
      rw [h.free_of t1, h.writes_eq, ← h.frame, t2, Bool.and_self, Bool.or_true]
  · unfold File.loadSegmentsDisjoint
    rw [h.size_eq]
    exact h3

/-- **`imageOk` from the tests on the rows.** -/
theorem imageOk_of_fast {I : Image} {R : ImgK} (hR : IsRows I R) (hr : relocsK f.loadSegments C = true)
    (h1 : R.tables.all (tableK C lk) = true) (h2 : R.parts.all (partK C lk) = true) (h3 : R.slots.all (slotK C lk) = true)
    (h4 : R.jumps.all (jumpK C lk) = true) (h5 : R.reads.all (readK C lk) = true) : imageOk f adr I = true := by
  unfold imageOk
  rw [relocsK_ok h hr, hR.tables, hR.parts, hR.slots, hR.jumps, hR.reads]
  simp only [List.all_map, Bool.true_and, Bool.and_eq_true, List.all_eq_true, Function.comp_apply] at h1 h2 h3 h4 h5 ⊢
  exact ⟨⟨⟨⟨fun r hr ↦ Bool.and_eq_true_iff.mp (tableK_ok h hk (h1 r hr)), fun r hr ↦ partK_ok h hk (h2 r hr)⟩,
    fun r hr ↦ slotK_ok h hk (h3 r hr)⟩, fun r hr ↦ jumpK_ok h hk (h4 r hr)⟩, fun r hr ↦ readK_ok h hk (h5 r hr)⟩

end

end

#guard_axioms imageOk_of_fast
#guard_axioms all_flatten

end ProverAsm.Runtime.X64
