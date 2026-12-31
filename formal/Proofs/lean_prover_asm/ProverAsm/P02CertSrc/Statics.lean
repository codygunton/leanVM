module

public import ProverAsm.P02CertSrc.SitesFast
public import ProverAsm.Runtime.X64.FirstFast
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.P02CertSrc.TargetImage
import all ProverAsm.P02CertSrc.NamesFast
import ProverAsm.Heavy

/-!
# The writable statics, for the kernel

`staticsOk` (held `P02M`, `docs/ai/prover-fv/drafts/w1l-cuttables/held/src/ProverAsm/Held/P02OnMain.lean:512-553`, the old checker's part on the statics: `x64DataAlignCheck`, `x64StaticExtCheck`, the first bytes of each static):

- each static of `proveImageAll` is off the address 0, in a writable, not executable segment that is off `PT_GNU_RELRO` and the dynamic section;
- `staticBytes`: the first bytes of each listed static, the file's, then zeros, no relocation on them, the loader writes none of them;
- `staticWords`: the words that the loader fills with an address (`R_X86_64_RELATIVE`, addend the target's address);
- the two symbols that these words name (`targetsOk`): the destructor of the guard's key is a function in code, `__dso_handle` an object in writable data;
- the guard's key (`dtorsKeyStatic`) is at a multiple of 8.

`staticsOk_of_fast`: tests on the literals of the file (`C`, `N`, `ph`) and on the look-up `lk` give it.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The `n` bytes at `v` are off the segment `p`'s pages in memory. -/
def segApart (p : Phdr) (v n : Nat) : Bool := decide (v + n ≤ p.pVaddr ∨ p.pVaddr + p.pMemsz ≤ v)

/-- The first `PT_LOAD` maps the ELF header at the address 0 (held `x64HeaderAtZero`, `P02OnMain.lean:590`). -/
def headerAtZero (f : File) : Bool :=
  (f.phdrs.find? (·.pType == PT_LOAD)).any fun p ↦ p.pOffset == 0 && p.pVaddr == 0 && decide (64 ≤ p.pFilesz ∧ p.pFilesz ≤ p.pMemsz)

/-- `headerAtZero` on the program headers. -/
def headerK (ph : List Phdr) : Bool :=
  (ph.find? (·.pType == PT_LOAD)).any fun p ↦ p.pOffset == 0 && p.pVaddr == 0 && decide (64 ≤ p.pFilesz ∧ p.pFilesz ≤ p.pMemsz)

theorem headerAtZero_of {f : File} {ph : List Phdr} (hp : f.phdrs = ph) (h : headerK ph = true) : headerAtZero f = true := by
  unfold headerAtZero
  rw [hp]
  exact h

/-- std's key of the thread-local destructors' guard, a word that the threads share. -/
abbrev dtorsKeyStatic : Label := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

/-- The segment `p` that has the `n` bytes at `a`, with the first `p.pFilesz` bytes from the file, is readable, writable and not executable; the
bytes are off `PT_GNU_RELRO` and the dynamic section. -/
def staticSeg (f : File) (a n : Nat) : Option Phdr :=
  if f.phdrs.all fun p ↦ (p.pType != PT_GNU_RELRO && p.pType != PT_DYNAMIC) || segApart p a n then
    f.loadSegments.find? fun p ↦ p.pFlags &&& PF_R != 0 && p.pFlags &&& PF_W != 0 && p.pFlags &&& PF_X == 0 &&
      decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pMemsz)
  else none

/-- The static of `n` bytes is in such a segment, not at the address 0. -/
def staticAt (f : File) (adr : Label → Option Nat) (s : Label × Nat) : Bool :=
  (adr s.1).any fun a ↦ a != 0 && (staticSeg f a s.2).isSome

/-- The static has the bytes when the program starts: the file's, and zeros after them. -/
def bytesAtStart (f : File) (adr : Label → Option Nat) (b : Label × Nat × List UInt8) : Bool :=
  (adr b.1).any fun a ↦ let v := a + b.2.1
    f.noRelasInRange v b.2.2.length && !loaderWrites f v b.2.2.length && (staticSeg f v b.2.2.length).any fun p ↦
      (List.range b.2.2.length).all fun i ↦
        (if v + i < p.pVaddr + p.pFilesz then f.bytes.data[p.pOffset + (v + i - p.pVaddr)]? else some 0) == b.2.2[i]?

/-- The loader fills the word with the address of the target. -/
def wordAtStart (f : File) (adr : Label → Option Nat) (w : Label × Nat × Label) : Bool :=
  match adr w.1, adr w.2.2 with
  | some a, some t => (staticSeg f (a + w.2.1) 8).isSome && match f.relas.filter (f.relaTouches (a + w.2.1) 8) with
    | [r] => r.offset == a + w.2.1 && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && r.addend.toBitVec.toNat == t
    | _ => false
  | _, _ => false

/-- The two symbols of the file that these words name: the destructor of the guard's key is a function, in code, and `__dso_handle` an object,
in writable data (held `X64StaticExtWord`); each in a section, not absolute. -/
def targetsOk (f : File) (adr : Label → Option Nat) : Bool :=
  let kind := fun l t ↦ f.symtab.any fun s ↦ s.name == l &&
    s.shndx != SHN_UNDEF && decide (s.shndx < 0xFF00) && s.info &&& 0xF == t
  let run := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable3run"
  kind run 2 && (adr run).any (f.isExecNonWritable · 1) && kind "__dso_handle" 1 && (adr "__dso_handle").any fun a ↦ (staticSeg f a 8).isSome

/-- **The writable statics**: those of the image and the held list in place, with their first bytes and words; the
guard's key aligned. -/
def staticsOk (f : File) (adr : Label → Option Nat) : Bool :=
  proveImageAll.statics.all (staticAt f adr) && staticBytes.all (bytesAtStart f adr) && staticWords.all (wordAtStart f adr) && targetsOk f adr &&
    (adr dtorsKeyStatic).any (· % 8 == 0)

/-- `staticSeg`. -/
def segK (ph : List Phdr) (a n : Nat) : Option Phdr :=
  if ph.all fun p ↦ (p.pType != PT_GNU_RELRO && p.pType != PT_DYNAMIC) || segApart p a n then
    (ph.filter fun p ↦ p.pType == PT_LOAD).find? fun p ↦ p.pFlags &&& PF_R != 0 && p.pFlags &&& PF_W != 0 && p.pFlags &&& PF_X == 0 &&
      decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pMemsz)
  else none

def staticAtK (ph : List Phdr) (lk : Nat → Option Nat) (s : Label × Nat) : Bool :=
  (adrOf lk s.1).any fun a ↦ a != 0 && (segK ph a s.2).isSome

/-- The first bytes from the address `v` in the segment `p` are `bs`. -/
def startK (C : X64.Ctx) (p : Phdr) : Nat → List UInt8 → Bool
  | _, [] => true
  | v, b :: bs => (bif Nat.blt v (p.pVaddr + p.pFilesz) then
      Nat.blt (p.pOffset + (v - p.pVaddr)) C.n && Nat.beq (byteN C.t (p.pOffset + (v - p.pVaddr))) b.toNat else Nat.beq b.toNat 0) &&
    startK C p (v + 1) bs

def bytesAtK (C : X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (b : Label × Nat × List UInt8) : Bool :=
  (adrOf lk b.1).any fun a ↦ (C.rels.hit (a + b.2.1) b.2.2.length).isEmpty && !dynK C.frm (a + b.2.1) b.2.2.length &&
    (segK ph (a + b.2.1) b.2.2.length).any fun p ↦ startK C p (a + b.2.1) b.2.2

def wordAtK (C : X64.Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (w : Label × Nat × Label) : Bool :=
  match adrOf lk w.1, adrOf lk w.2.2 with
  | some a, some t => (segK ph (a + w.2.1) 8).isSome && match C.rels.hit (a + w.2.1) 8 with
    | [r] => r.offset == a + w.2.1 && r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && r.addend.toBitVec.toNat == t
    | _ => false
  | _, _ => false

/-- A symbol with the name `k`, of the type `t`, is in a section. -/
def kindK (N : X64.Names) (k t : Nat) : Bool :=
  (symsOf N k).any fun v ↦ !Nat.beq (shndxOf v) 0 && Nat.blt (shndxOf v) 0xFF00 && Nat.beq (infoOf v % 16) t

def targetsK (C : X64.Ctx) (N : X64.Names) (ph : List Phdr) (lk : Nat → Option Nat) : Bool :=
  let run := labelKey "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable3run"
  let dso := labelKey "__dso_handle"
  kindK N run 2 && (lk run).any (execK C · 1) && kindK N dso 1 && (lk dso).any fun a ↦ (segK ph a 8).isSome

/-- The offset in the file of the first byte of a listed static, if it has one in the file (the rest of a `.bss` static is zeros). -/
def firstFilePos (ph : List Phdr) (lk : Nat → Option Nat) (b : Label × Nat × List UInt8) : Option Nat :=
  match adrOf lk b.1 with
  | some a => match segK ph (a + b.2.1) b.2.2.length with
    | some p => if a + b.2.1 < p.pVaddr + p.pFilesz then some (p.pOffset + (a + b.2.1 - p.pVaddr)) else none
    | none => none
  | none => none

/-- **The tests of `staticsOk`.** -/
def staticsK (C : X64.Ctx) (N : X64.Names) (ph : List Phdr) (lk : Nat → Option Nat) : Bool :=
  proveImageAll.statics.all (staticAtK ph lk) && staticBytes.all (bytesAtK C ph lk) && staticWords.all (wordAtK C ph lk) && targetsK C N ph lk &&
    (adrOf lk dtorsKeyStatic).any (· % 8 == 0)

end

public section

variable {f : File} {C : X64.Ctx} {N : X64.Names} {ph : List Phdr} {lk : Nat → Option Nat}

theorem seg_eq (hp : f.phdrs = ph) (a n : Nat) : staticSeg f a n = segK ph a n := by
  subst hp
  rfl

private theorem kind_ok (h : NameTab f C N) {l : Label} {t : UInt8} (hk : kindK N (labelKey l) t.toNat = true) :
    (f.symtab.any fun s ↦ s.name == l && s.shndx != SHN_UNDEF && decide (s.shndx < 0xFF00) && s.info &&& 0xF == t) = true := by
  obtain ⟨v, hv, hk⟩ := List.any_eq_true.mp hk
  obtain ⟨s, hs, e, h1, h2, -, -⟩ := sym_of h hv
  rw [h1, h2] at hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.beq_eq] at hk
  refine List.any_eq_true.mpr ⟨s, hs, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_iff]
  exact ⟨⟨⟨e, fun c ↦ hk.1.1 (congrArg UInt16.toNat c)⟩, UInt16.lt_iff_toNat_lt.mpr hk.1.2⟩, UInt8.toNat_inj.mp ((and_info _).trans hk.2)⟩

private theorem start_ok (h : FileTab f C) {p : Phdr} : ∀ {bs : List UInt8} {v : Nat}, startK C p v bs = true → ∀ i < bs.length,
    (if v + i < p.pVaddr + p.pFilesz then f.bytes.data[p.pOffset + (v + i - p.pVaddr)]? else some 0) = bs[i]?
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, v, hs, i, hi => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    cases i with
    | zero =>
      rw [Nat.add_zero, List.getElem?_cons_zero]
      by_cases hv : v < p.pVaddr + p.pFilesz
      · rw [Nat.blt_eq.mpr hv, Bool.cond_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
        rw [ite_eq_left hv, h.bytes]
        unfold img
        dsimp only
        rw [Array.getElem?_ofFn, dite_eq_left h1.1]
        refine congrArg some ?_
        rw [imgByte, h1.2]
        exact UInt8.ofNat_toNat
      · rw [Bool.eq_false_iff.mpr fun c ↦ hv (Nat.blt_eq.mp c), Bool.cond_false, Nat.beq_eq] at h1
        rw [ite_eq_right hv, show b = 0 from UInt8.toNat_inj.mp h1]
    | succ i =>
      have := start_ok h h2 i (by simpa using hi)
      rw [List.getElem?_cons_succ, ← this, Nat.add_assoc, Nat.add_comm 1 i]

private theorem bytesAt_ok (h : FileTab f C) (hp : f.phdrs = ph) {b : Label × Nat × List UInt8} (hb : bytesAtK C ph lk b = true) :
    bytesAtStart f (adrOf lk) b = true := by
  unfold bytesAtK at hb
  unfold bytesAtStart
  obtain ⟨a, ha, hb⟩ := any_some hb
  rw [ha, Option.any_some]
  dsimp only
  rw [h.free_eq, h.writes_eq, seg_eq hp]
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨p, hs, h2⟩ := any_some h2
  refine Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩
  rw [hs, Option.any_some]
  exact List.all_eq_true.mpr fun i hi ↦ beq_iff_eq.mpr (start_ok h h2 i (List.mem_range.mp hi))

/-- **`staticsOk`, from the tests.** -/
theorem staticsOk_of_fast (h : NameTab f C N) (hp : f.phdrs = ph) (hs : staticsK C N ph lk = true) : staticsOk f (adrOf lk) = true := by
  unfold staticsK at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  unfold staticsOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, h5⟩
  · refine List.all_eq_true.mpr fun s hm ↦ ?_
    have := List.all_eq_true.mp h1 s hm
    unfold staticAtK at this
    unfold staticAt
    simp only [seg_eq hp]
    exact this
  · exact List.all_eq_true.mpr fun b hm ↦ bytesAt_ok h.toFileTab hp (List.all_eq_true.mp h2 b hm)
  · refine List.all_eq_true.mpr fun w hm ↦ ?_
    have := List.all_eq_true.mp h3 w hm
    unfold wordAtK at this
    unfold wordAtStart
    simp only [seg_eq hp, h.toFileTab.hit_filter]
    exact this
  · unfold targetsK at h4
    simp only [Bool.and_eq_true] at h4
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h4
    unfold targetsOk
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨kind_ok h k1, ?_⟩, kind_ok h k3⟩, ?_⟩
    · obtain ⟨a, ha, he⟩ := any_some k2
      exact (by rw [show adrOf lk _ = some a from ha]; exact execK_ok h he)
    · simp only [seg_eq hp]
      exact k4

end

#guard_axioms staticsOk_of_fast

end ProverAsm.P02CertSrc
