module

public import ProverAsm.Runtime.X64.LoadedWords
import ProverAsm.Heavy

/-!
# The read-only objects of the loaded image, from checks on the file and one rule of the loader

- `FileLoaded f d`: **the one hypothesis on the process.** The memory `d` is the relocated file, where the program can not
  write: the file's bytes, and each relative relocation applied. `relocsOk f` is a check on the file. With it,
  `FileLoaded` gives `ReadOnlyLoaded` and `RelativeLoaded`.
- `imageOk f adr I`: the check on the file, for the addresses `adr` of the labels. The file has each table (aligned) and
  part, a relocation for each word, the distance of the target in each entry of a jump table, and each byte of `reads`.
- `fileAt_of_check`: then `FileAt I d`. `mapped_of_check`, `held_of_check`: the read-only objects are data memory, and
  the body of `held` for them.

The checks compare the objects with the file itself, not with the tables of the checker's specification. That list has
fixed bytes for each label, so it can not have a jump table, whose words depend on the linked addresses.

What stays: that no object is the runtime's, the heap's or the call's (`OffRun`), the loader's words (`got`, `weak`,
`tls`), the statics, the thread-locals, and `LinkOk`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt tableAlign tableRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The loader can write `[a, a + n)` with no relocation**: `PT_DYNAMIC`, and the words of lazy binding. -/
def loaderWrites (f : File) (a n : Nat) : Bool :=
  f.phdrs.any (fun p ↦ p.pType == PT_DYNAMIC && !decide (p.pVaddr + p.pMemsz ≤ a ∨ a + n ≤ p.pVaddr)) ||
    f.lazyBindWords.any fun w ↦ !decide (w + 8 ≤ a ∨ a + n ≤ w)

/-- **The loader's rule**, a hypothesis on the process: in the memory `d`, at the file's own addresses, the bytes that
the program can not write are the relocated file's.

- `bytes`: a range of a readable `PT_LOAD` segment that is not writable, or that `PT_GNU_RELRO` protects, holds the
  file's bytes, if no relocation touches it and the loader does not write it (`loaderWrites`);
- `word`: in a file that needs relocation (`ET_DYN`), the 8 bytes of a relative relocation in `PT_GNU_RELRO`, which no
  other relocation touches, hold its addend.

**Open beside it: the load base.** `d` has the file at base 0, and the labels are the layout's addresses. The process of
an `ET_DYN` file has it at a base that the kernel chose: the byte of `a` at `base + a`, and `base + addend` at
`base + offset`. No theorem ties a run of the model at base 0 to the run of the process. This is a premise on the model
as a whole, on code and pointers too, not on `d` alone. -/
structure FileLoaded (f : File) (d : DataMem) : Prop where
  bytes : ∀ p ∈ f.loadSegments, p.pFlags &&& PF_R ≠ 0 → ∀ o n, o + n ≤ p.pFilesz →
    (p.pFlags &&& PF_W = 0 ∨ f.inRelro (p.pVaddr + o) n = true) → f.noRelasInRange (p.pVaddr + o) n = true →
    loaderWrites f (p.pVaddr + o) n = false → ∀ i < n, ∀ b,
      f.bytes.data[p.pOffset + (o + i)]? = some b → d.get? (BitVec.ofNat 64 (p.pVaddr + (o + i))) = some b
  word : f.ehdr.eType = ET_DYN → ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → r.symIdx = 0 →
    f.inRelro r.offset 8 = true → f.relas.filter (f.relaTouches r.offset 8) = [r] → loaderWrites f r.offset 8 = false →
      WordAt d (BitVec.ofNat 64 r.offset) 8 r.addend.toBitVec.toNat

/-- **The file's segments and relocations agree with the rule**: no relative relocation is where the loader writes by
itself, nothing is written in a segment that is not writable, and no two segments are over one page. Without the last
part, two segments with different bytes at one address would make `FileLoaded f d` false for every `d`. -/
def relocsOk (f : File) : Bool :=
  (f.relas.all fun r ↦ r.rType != R_X86_64_RELATIVE || !loaderWrites f r.offset 8) &&
    (f.loadSegments.all fun p ↦ p.pFlags &&& PF_W != 0 ||
      (f.noRelasInRange p.pVaddr p.pFilesz && !loaderWrites f p.pVaddr p.pFilesz)) && f.loadSegmentsDisjoint

/-- **The `n` bytes of the file for the addresses from `a`**, if the program can not write them and nothing else does. -/
def fileBytes (f : File) (a n : Nat) : Option (List UInt8) :=
  match f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pFilesz) with
  | some p =>
    if (p.pFlags &&& PF_R != 0 && (p.pFlags &&& PF_W == 0 || f.inRelro a n) && f.noRelasInRange a n &&
        !loaderWrites f a n) = true then
      some (f.bytes.extract (p.pOffset + (a - p.pVaddr)) (p.pOffset + (a - p.pVaddr) + n)).data.toList
    else none
  | none => none

/-- The file has the bytes `bs` at the offset `o` of the object `l`. -/
def partOk (f : File) (adr : Label → Option Nat) (l : Label) (o : Nat) (bs : List UInt8) : Bool :=
  match adr l with
  | some a => fileBytes f (a + o) bs.length == some bs
  | none => false

/-- The table's address has its alignment. -/
def tableAlignOk (adr : Label → Option Nat) (l : Label) : Bool :=
  match adr l with
  | some a => a % tableAlign l == 0
  | none => false

/-- The byte at `a` is one of the file, or of a word that a relative relocation writes. -/
def byteOk (f : File) (a : Nat) : Bool :=
  (match fileBytes f a 1 with
    | some [_] => true
    | _ => false) ||
    f.relas.any fun r ↦ decide (r.offset ≤ a) && decide (a < r.offset + 8) && r.rType == R_X86_64_RELATIVE &&
      r.symIdx == 0 && f.ehdr.eType == ET_DYN && f.inRelro r.offset 8 &&
      decide (f.relas.filter (f.relaTouches r.offset 8) = [r])

/-- Each of the object's `n` bytes is such a byte. -/
def readOk (f : File) (adr : Label → Option Nat) (r : Label × Nat) : Bool :=
  match adr r.1 with
  | some a => (List.range r.2).all fun i ↦ byteOk f (a + i)
  | none => false

/-- The little-endian number of the bytes. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- **Each entry of the jump table is the signed distance of its target from the table.** -/
def jumpOk (f : File) (adr : Label → Option Nat) (j : Label × List Label) : Bool :=
  match adr j.1 with
  | some a => (List.range j.2.length).all fun i ↦
    match fileBytes f (a + 4 * i) 4, j.2[i]?.bind adr with
    | some bs, some t =>
      bs.length == 4 && BitVec.ofNat 64 a + (BitVec.ofNat 32 (leNat bs)).signExtend 64 == BitVec.ofNat 64 t
    | _, _ => false
  | none => false

/-- **The file has the read-only objects of the image `I`**, the labels at the addresses `adr`. -/
def imageOk (f : File) (adr : Label → Option Nat) (I : Image) : Bool :=
  relocsOk f && (I.tables.all fun t ↦ partOk f adr t.1 0 t.2 && tableAlignOk adr t.1) &&
    (I.parts.all fun p ↦ partOk f adr p.1 p.2.1 p.2.2) && I.slots.all (slotOk f adr) && I.jumps.all (jumpOk f adr) &&
    I.reads.all (readOk f adr)

end

public section

variable {f : File} {d : DataMem} {I : Image} {adr : Label → Option Nat}

/-! ## The two rules, from the one -/

theorem FileLoaded.relative (hL : FileLoaded f d) (h : relocsOk f = true) : RelativeLoaded f d := by
  intro ht r hr hty hsy hro hone
  refine hL.word ht r hr hty hsy hro hone ?_
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 r hr
  simpa [hty] using this

theorem FileLoaded.readOnly (hL : FileLoaded f d) (h : relocsOk f = true) : ReadOnlyLoaded f d := by
  intro p hp hR hW i hi b hb
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 p hp
  have hne : (p.pFlags &&& PF_W != 0) = false := by rw [hW]; rfl
  rw [hne, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  have := hL.bytes p hp hR 0 p.pFilesz (by omega) (.inl hW) h.1 h.2 i hi b
  rw [Nat.zero_add] at this
  exact this hb

/-! ## The objects -/

/-- **The file's bytes are in memory.** -/
theorem bytesAt_of_file (hL : FileLoaded f d) {a n : Nat} {bs : List UInt8} (h : fileBytes f a n = some bs) :
    BytesAt d (BitVec.ofNat 64 a) bs := by
  unfold fileBytes at h
  split at h
  · next p hp =>
    split at h
    · next hc =>
      injection h with h
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨hR, hw⟩, hr⟩, hl⟩ := hc
      have hb := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have e : p.pVaddr + (a - p.pVaddr) = a := by omega
      intro i hi
      have hget : bs[i]? = some bs[i] := List.getElem?_eq_getElem hi
      rw [← congrArg (·[i]?) h] at hget
      rw [Array.getElem?_toList, ByteArray.data_extract, Array.getElem?_extract] at hget
      split at hget
      · next hlt =>
        have := hL.bytes p (List.mem_of_find?_eq_some hp) hR (a - p.pVaddr) n (by omega) (by rwa [e]) (by rwa [e])
          (by rwa [e]) i (by omega) _ (by rw [← Nat.add_assoc]; exact hget)
        rwa [← Nat.add_assoc, e, BitVec.ofNat_add] at this
      · cases hget
    · cases h
  · cases h

/-- A byte that `byteOk` accepts is data memory. -/
theorem mapped_of_byteOk (hL : FileLoaded f d) (hf : relocsOk f = true) {a : Nat} (h : byteOk f a = true) :
    (d.get? (BitVec.ofNat 64 a)).isSome := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · next b hb =>
      have := bytesAt_of_file hL hb 0 (by simp)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]
      rfl
    · cases h
  · obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hty⟩, hsy⟩, ht⟩, hro⟩, hone⟩ := h
    have := (hL.relative hf ht r hr hty hsy hro hone).1 (a - r.offset) (by omega)
    rwa [← BitVec.ofNat_add, show r.offset + (a - r.offset) = a by omega] at this

theorem leNat_lt (bs : List UInt8) : leNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => exact Nat.one_pos
  | cons b bs ih =>
    have := b.toNat_lt
    rw [leNat, List.length_cons, Nat.pow_succ]
    omega

private theorem sum_shift (g : Nat → Nat) (l : List Nat) :
    (l.map fun i ↦ g i * 256 ^ (i + 1)).sum = 256 * (l.map fun i ↦ g i * 256 ^ i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc,
      Nat.mul_comm 256 (g i * _)]

theorem wordOf_bytes {bs : List UInt8} {A : BitVec 64} (h : BytesAt d A bs) : wordOf d A bs.length = leNat bs := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_cons_zero] at h0
    have ht : BytesAt d (A + 1#64) bs := fun i hi ↦ by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [List.getElem_cons_succ, Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have e : ∀ i : Nat, A + BitVec.ofNat 64 (i + 1) = A + 1#64 + BitVec.ofNat 64 i := fun i ↦ by
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [leNat, ← ih ht, wordOf, wordOf, ← sum_shift, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.map_map, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0, Nat.pow_zero, Nat.mul_one]
    refine congrArg (b.toNat + ·) (congrArg List.sum (List.map_congr_left fun i _ ↦ ?_))
    show ((d.get? (A + BitVec.ofNat 64 (i + 1))).getD 0).toNat * 256 ^ (i + 1) = _
    rw [e]

/-- A 32-bit word of the file. -/
theorem wordAt_leNat {A : BitVec 64} {bs : List UInt8} (h : BytesAt d A bs) (hn : bs.length = 4) :
    WordAt d A 4 (BitVec.ofNat 32 (leNat bs)).toNat := by
  have hlt := leNat_lt bs
  have hw := wordOf_bytes h
  have hm := mapped_of_bytes h
  rw [hn] at hlt hw hm
  refine ⟨hm, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide)), hw]

/-! ## The image -/

section
variable [Kraken.Labels] (hL : FileLoaded f d) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
include hadr

theorem addr_ofNat {l : Label} {a : Nat} (h : adr l = some a) : addrOf l = BitVec.ofNat 64 a := by
  rw [← hadr l a h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

include hL

theorem part_of_check {l : Label} {o : Nat} {bs : List UInt8} (h : partOk f adr l o bs = true) :
    BytesAt d (addrOf l + BitVec.ofNat 64 o) bs := by
  unfold partOk at h
  split at h
  · next a ha =>
    rw [addr_ofNat hadr ha, ← BitVec.ofNat_add]
    exact bytesAt_of_file hL (beq_iff_eq.mp h)
  · cases h

theorem jump_of_check {j : Label × List Label} (h : jumpOk f adr j = true) (i : Nat) (hi : i < j.2.length) :
    ∃ v : BitVec 32, WordAt d (addrOf j.1 + BitVec.ofNat 64 (4 * i)) 4 v.toNat ∧
      addrOf j.1 + v.signExtend 64 = addrOf j.2[i] := by
  unfold jumpOk at h
  split at h
  · next a ha =>
    have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    split at h
    · next bs t hb ht =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.getElem?_eq_getElem hi, Option.bind_some] at ht
      rw [addr_ofNat hadr ha, addr_ofNat hadr ht, ← BitVec.ofNat_add]
      exact ⟨_, wordAt_leNat (bytesAt_of_file hL hb) h.1, beq_iff_eq.mp h.2⟩
    · cases h
  · cases h

/-- **`FileAt I`**, from the check on the file and the loader's rule. -/
theorem fileAt_of_check (h : imageOk f adr I = true) : FileAt I d := by
  simp only [imageOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, ht⟩, hp⟩, hs⟩, hj⟩, -⟩ := h
  refine ⟨fun t h ↦ ⟨?_, ?_⟩, fun p h ↦ part_of_check hL hadr (hp p h),
    fun s h ↦ (word_of_loaded (hL.relative hf) hadr (hs s h)).1, fun j h ↦ jump_of_check hL hadr (hj j h)⟩
  · have := part_of_check hL hadr (ht t h).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · show (addrOf t.1).toNat % tableAlign t.1 = 0
    have := (ht t h).2
    unfold tableAlignOk at this
    split at this
    · next a ha =>
      rw [hadr _ _ ha]
      exact beq_iff_eq.mp this
    · cases this

/-- **The read-only objects are data memory.** -/
theorem mapped_of_check (h : imageOk f adr I = true) : ∀ r ∈ I.readOnly, Mapped d r.1 r.2 := by
  have hF := fileAt_of_check hL hadr h
  simp only [imageOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, -⟩, -⟩, -⟩, -⟩, hr⟩ := h
  intro r h
  simp only [Image.readOnly, tableRegions, List.mem_append, List.mem_map] at h
  rcases h with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · exact mapped_of_bytes (hF.table t ht).1
  · exact mapped_of_bytes (hF.part p hp)
  · exact (hF.slot s hs).1
  · intro i hi
    dsimp only at hi ⊢
    obtain ⟨v, hv, -⟩ := hF.jump j hj (i / 4) (by omega)
    have := hv.1 (i % 4) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  · have hl := hr l hl
    unfold readOk at hl
    split at hl
    · next a ha =>
      intro i hi
      have := mapped_of_byteOk hL hf (List.all_eq_true.mp hl i (List.mem_range.mpr hi))
      rwa [BitVec.ofNat_add, ← addr_ofNat hadr ha] at this
    · cases hl

end

/-- **The body of `held` for the read-only objects.** `ho`, that no byte is the runtime's, the heap's or the call's, is
the process's. -/
theorem held_of_check [Kraken.Labels] {m : MachineData} (hL : FileLoaded f m.dmem)
    (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : imageOk f adr I = true) {σ : RtState} {n unit cap : Nat}
    {R : BitVec 64 → Prop} {buf : BitVec 64}
    (ho : ∀ r ∈ I.readOnly, ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q) :
    ∀ r ∈ I.readOnly, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q := fun r hr ↦
  ⟨mapped_of_check hL hadr h r hr, ho r hr⟩

end

#guard_axioms FileLoaded.relative
#guard_axioms FileLoaded.readOnly
#guard_axioms fileAt_of_check
#guard_axioms mapped_of_check
#guard_axioms held_of_check

end ProverAsm.Runtime.X64
