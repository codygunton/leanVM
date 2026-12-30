module

public import ProverAsm.Runtime.X64.LoadedFile
import ProverAsm.Heavy

/-!
# The statics and the thread-locals at the first call, from the file

- `FirstLoaded f S T blk d`: **a hypothesis on the process at its first call.** No code has yet written the ranges `S` of
  the file's writable memory and the ranges `T` of the calling thread's block of thread-locals, at `blk`. So they hold
  what the loader put there: the file's bytes, then zeros, and the words of the relative relocations.
- `firstOk f adr k I`: the check on the file. Each value that `FirstState` asks is the file's.
- `firstState_of_file`, `scratch_of_file`: `FirstState I tb d`, and the dispatcher's empty `SCRATCH`.
- `writable_of_file`, `cells_of_file`: the statics and the thread-locals are data memory.

The labels `x@DTPOFF` can be offsets in the block (`k = 0`) or offsets from the thread pointer, modulo `2 ^ 64` (`k` the
size of the block): `tb = blk + k`.

`S` and `T` are only the image's own statics and thread-locals. Other writable memory of the file has other writers
before the call: the C run-time's start code, and `std`'s start function, which stores the program's arguments where a
build keeps it. The rule is false at a later call, and where the program itself has used this copy of `std`: that can
draw the random keys, take a number of `ThreadId`'s `COUNTER`, or set a thread-local, and a first thread sets `MIN` and
`DLSYM`. The run needs less there than the rule says: `StdUsable` takes the values after a first thread too.

The addresses are the file's, so the load base is 0, as in `FileLoaded`, which says what is open there.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The first bytes -/

/-- The `n` first bytes from the offset `o` of a segment: the file's, then zeros. -/
def firstBytes (f : File) (p : Phdr) (o n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ if o + i < p.pFilesz then (f.bytes.data[p.pOffset + (o + i)]?).getD 0 else 0

/-- **The first bytes of the `n` addresses from `a`**, in a writable segment, where no relocation is and the loader does
not write by itself. -/
def dataBytes (f : File) (a n : Nat) : Option (List UInt8) :=
  match f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pMemsz) with
  | some p =>
    if (p.pFlags &&& PF_R != 0 && p.pFlags &&& PF_W != 0 && f.noRelasInRange a n && !loaderWrites f a n) = true then
      some (firstBytes f p (a - p.pVaddr) n)
    else none
  | none => none

/-- **The first bytes of a thread's block** of thread-locals from the offset `v`: the file has one `PT_TLS` segment, of
type `7`, and no relocation is in its bytes. -/
def tlsBytesOf (f : File) (v n : Nat) : Option (List UInt8) :=
  match f.phdrs.filter fun p ↦ p.pType == 7 with
  | [p] => if (decide (v + n ≤ p.pMemsz) && f.noRelasInRange p.pVaddr p.pFilesz) = true then
      some (firstBytes f p v n) else none
  | _ => none

/-- The `n` numbers from `a` are in one of the ranges. -/
def within (S : List (Nat × Nat)) (a n : Nat) : Bool := S.any fun r ↦ Nat.ble r.1 a && Nat.ble (a + n) (r.1 + r.2)

/-- **The process at its first call**, a hypothesis: the ranges `S` of the writable memory, and the ranges `T` of the
calling thread's block at `blk`, are as the loader left them. -/
structure FirstLoaded (f : File) (S T : List (Nat × Nat)) (blk : BitVec 64) (d : DataMem) : Prop where
  data : ∀ a n bs, within S a n = true → dataBytes f a n = some bs → BytesAt d (BitVec.ofNat 64 a) bs
  word : f.ehdr.eType = ET_DYN → ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → r.symIdx = 0 →
    within S r.offset 8 = true → f.relas.filter (f.relaTouches r.offset 8) = [r] → loaderWrites f r.offset 8 = false →
      WordAt d (BitVec.ofNat 64 r.offset) 8 r.addend.toBitVec.toNat
  thread : ∀ v n bs, within T v n = true → tlsBytesOf f v n = some bs → BytesAt d (blk + BitVec.ofNat 64 v) bs

/-! ## The check on the file -/

/-- The statics of the image, at the addresses `adr`. -/
def staticsAt (adr : Label → Option Nat) (I : Image) : List (Nat × Nat) :=
  I.statics.filterMap fun s ↦ (adr s.1).map (·, s.2)

/-- The offset in the block of the thread-local with the label `l`. -/
def tlsOff (adr : Label → Option Nat) (k : Nat) (l : Label) : Option Nat := (adr l).map fun a ↦ (a + k) % 2 ^ 64

/-- The thread-locals of the image, in the block. -/
def cellsIn (adr : Label → Option Nat) (k : Nat) (I : Image) : List (Nat × Nat) :=
  I.locals.filterMap fun s ↦ (tlsOff adr k s.1).map (·, s.2)

section
variable (f : File) (adr : Label → Option Nat) (k : Nat) (I : Image)

/-- The first word of `n` bytes at the offset `o` of the static `l`. -/
def staticWord (l : Label) (o n : Nat) : Option Nat :=
  match adr l with
  | some a => if within (staticsAt adr I) (a + o) n = true then (dataBytes f (a + o) n).map leNat else none
  | none => none

/-- The first word of `n` bytes at the offset `o` of the thread-local `l`. -/
def cellWord (l : Label) (o n : Nat) : Option Nat :=
  match tlsOff adr k l with
  | some v => if within (cellsIn adr k I) (v + o) n = true then (tlsBytesOf f (v + o) n).map leNat else none
  | none => none

/-- A flag: `0` or `1`. -/
def isFlag : Option Nat → Bool
  | some v => Nat.ble v 1
  | none => false

/-- The byte at `a` is a first byte, or of a word that a relative relocation writes. -/
def dataByteOk (a : Nat) : Bool :=
  within (staticsAt adr I) a 1 && (dataBytes f a 1).isSome ||
    f.relas.any fun r ↦ decide (r.offset ≤ a) && decide (a < r.offset + 8) && r.rType == R_X86_64_RELATIVE &&
      r.symIdx == 0 && f.ehdr.eType == ET_DYN && within (staticsAt adr I) r.offset 8 && !loaderWrites f r.offset 8 &&
      decide (f.relas.filter (f.relaTouches r.offset 8) = [r])

/-- **The file's first values are those that `FirstState` asks**, and `SCRATCH` is empty; each byte of a static and of a
thread-local is there. -/
def firstOk : Bool :=
  (I.onces.all fun o ↦ staticWord f adr I o.1 o.2 4 == some 3) &&
    staticWord f adr I globalPanicCountLabel 0 8 == some 0 && staticWord f adr I envLockLabel 0 4 == some 0 &&
    (staticWord f adr I minStackDlsymLabel 0 8 == some 1 || staticWord f adr I minStackDlsymLabel 0 8 == some 0) &&
    staticWord f adr I spawnMinLabel 0 8 == some 0 &&
    isFlag (staticWord f adr I hrkAvail 0 1) && isFlag (staticWord f adr I hrkInsecure 0 1) &&
    (staticWord f adr I hrkDevice 0 4 == some 3 || staticWord f adr I hrkDevice 0 4 == some 0) &&
    cellWord f adr k I spawnHooksDtpoffLabel 0 8 == some 0 && isFlag (cellWord f adr k I spawnHooksDtpoffLabel 8 1) &&
    cellWord f adr k I inTaskDtpoffLabel 0 1 == some 0 && cellWord f adr k I workerIdDtpoffLabel 0 8 == some 0 &&
    (cellWord f adr k I scratchDtpoffLabel 0 8 == some 0 && cellWord f adr k I scratchDtpoffLabel 8 8 == some 0 &&
      cellWord f adr k I scratchDtpoffLabel 16 8 == some 64 && cellWord f adr k I scratchDtpoffLabel 24 8 == some 0 &&
      isFlag (cellWord f adr k I scratchDtpoffLabel 32 1) && (cellWord f adr k I scratchDtpoffLabel 0 40).isSome) &&
    (I.statics.all fun s ↦ match adr s.1 with
      | some a => (List.range s.2).all fun i ↦ dataByteOk f adr I (a + i)
      | none => false) &&
    I.locals.all fun s ↦ (cellWord f adr k I s.1 0 s.2).isSome

end

end

public section

variable {f : File} {adr : Label → Option Nat} {k : Nat} {I : Image} {d : DataMem} {blk tb : BitVec 64}

theorem wordAt_bytes {A : BitVec 64} {bs : List UInt8} (h : BytesAt d A bs) : WordAt d A bs.length (leNat bs) :=
  ⟨mapped_of_bytes h, wordOf_bytes h⟩

theorem firstBytes_length (p : Phdr) (o n : Nat) : (firstBytes f p o n).length = n := by simp [firstBytes]

theorem dataBytes_length {a n : Nat} {bs : List UInt8} (h : dataBytes f a n = some bs) : bs.length = n := by
  unfold dataBytes at h
  split at h
  · split at h
    · rw [← Option.some.inj h, firstBytes_length]
    · cases h
  · cases h

theorem tlsBytesOf_length {v n : Nat} {bs : List UInt8} (h : tlsBytesOf f v n = some bs) : bs.length = n := by
  unfold tlsBytesOf at h
  split at h
  · split at h
    · rw [← Option.some.inj h, firstBytes_length]
    · cases h
  · cases h

section
variable [Kraken.Labels] (hL : FirstLoaded f (staticsAt adr I) (cellsIn adr k I) blk d) (htb : tb = blk + BitVec.ofNat 64 k)
  (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
include hL hadr

/-- A word of a static. -/
theorem staticWord_at {l : Label} {o n v : Nat} (h : staticWord f adr I l o n = some v) :
    WordAt d (addrOf l + BitVec.ofNat 64 o) n v := by
  unfold staticWord at h
  split at h
  · next a ha =>
    split at h
    · next hS =>
      obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [addr_ofNat hadr ha, ← BitVec.ofNat_add]
      have := wordAt_bytes (hL.data _ _ _ hS hb)
      rwa [dataBytes_length hb] at this
    · cases h
  · cases h

theorem staticWord_zero {l : Label} {n v : Nat} (h : staticWord f adr I l 0 n = some v) : WordAt d (addrOf l) n v := by
  have := staticWord_at hL hadr h
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem staticFlag {l : Label} {n : Nat} (h : isFlag (staticWord f adr I l 0 n) = true) :
    ∃ b ≤ 1, WordAt d (addrOf l) n b := by
  unfold isFlag at h
  split at h
  · next v hv => exact ⟨v, Nat.le_of_ble_eq_true h, staticWord_zero hL hadr hv⟩
  · cases h

include htb

/-- A word of a thread-local. -/
theorem cellWord_at {l : Label} {o n v : Nat} (h : cellWord f adr k I l o n = some v) :
    WordAt d (tb + addrOf l + BitVec.ofNat 64 o) n v := by
  unfold cellWord at h
  split at h
  · next x hx =>
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
    split at h
    · next hS =>
      obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have e : tb + addrOf l + BitVec.ofNat 64 o = blk + BitVec.ofNat 64 ((a + k) % 2 ^ 64 + o) := by
        have e : BitVec.ofNat 64 ((a + k) % 2 ^ 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 k := by
          rw [← BitVec.ofNat_add]
          exact BitVec.eq_of_toNat_eq (by simp)
        rw [htb, addr_ofNat hadr ha, BitVec.ofNat_add, e, BitVec.add_comm (BitVec.ofNat 64 a), ← BitVec.add_assoc,
          ← BitVec.add_assoc]
      rw [e]
      have := wordAt_bytes (hL.thread _ _ _ hS hb)
      rwa [tlsBytesOf_length hb] at this
    · cases h
  · cases h

theorem cellWord_zero {l : Label} {n v : Nat} (h : cellWord f adr k I l 0 n = some v) :
    WordAt d (tb + addrOf l) n v := by
  have := cellWord_at hL htb hadr h
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem cellFlag {l : Label} {o n : Nat} (h : isFlag (cellWord f adr k I l o n) = true) :
    ∃ b ≤ 1, WordAt d (tb + addrOf l + BitVec.ofNat 64 o) n b := by
  unfold isFlag at h
  split at h
  · next v hv => exact ⟨v, Nat.le_of_ble_eq_true h, cellWord_at hL htb hadr hv⟩
  · cases h

/-- **`FirstState`**, from the check on the file and the rule. -/
theorem firstState_of_file (h : firstOk f adr k I = true) : FirstState I tb d := by
  simp only [firstOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, hp⟩, he⟩, hd⟩, hm⟩, ha⟩, hi⟩, hv⟩, h1⟩, h2⟩, ht⟩, hw⟩, -⟩, -⟩, -⟩ := h
  exact {
    once := fun o hx ↦ staticWord_at hL hadr (beq_iff_eq.mp (List.all_eq_true.mp ho o hx))
    panic := staticWord_zero hL hadr hp
    std := ⟨staticWord_zero hL hadr he, hd.elim (fun h ↦ .inl (staticWord_zero hL hadr h)) fun h ↦
      .inr (.inl (staticWord_zero hL hadr h)), cellWord_zero hL htb hadr h1, cellFlag hL htb hadr h2,
      .inl (staticWord_zero hL hadr hm)⟩
    random := ⟨staticFlag hL hadr ha, staticFlag hL hadr hi,
      hv.imp (staticWord_zero hL hadr) (staticWord_zero hL hadr)⟩
    inTask := cellWord_zero hL htb hadr ht
    worker := cellWord_zero hL htb hadr hw }

/-- **The dispatcher's `SCRATCH` is empty.** `hw`: its 40 bytes do not wrap around, a fact of the thread's block. -/
theorem scratch_of_file (h : firstOk f adr k I = true) {off : Nat} (hoff : ScratchDtpoff off)
    (hw : NoWrap (scratchCell tb off) scratchCellBytes) : ScratchAt d (scratchCell tb off) scratchEmpty := by
  simp only [firstOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩, -⟩, -⟩ := h
  have e : scratchCell tb off = tb + addrOf scratchDtpoffLabel := congrArg (tb + ·) hoff
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h5
  rw [e] at hw ⊢
  obtain ⟨b, hb, h4⟩ := cellFlag hL htb hadr h4
  exact ⟨cellWord_zero hL htb hadr h0, cellWord_at hL htb hadr h1, cellWord_at hL htb hadr h2,
    ⟨0, cellWord_at hL htb hadr h3, Nat.le_refl _⟩, ⟨b, h4, by omega⟩, rfl, (by unfold NoWrap; decide),
    fun i hi ↦ absurd hi (Nat.not_lt_zero i),
    (cellWord_zero hL htb hadr hv).1, hw⟩

/-- **The thread-locals are data memory.** -/
theorem cells_of_file (h : firstOk f adr k I = true) : ∀ r ∈ I.cells tb, Mapped d r.1 r.2 := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 s hs)
  exact (cellWord_zero hL htb hadr hv).1

omit htb in
/-- **The statics are data memory.** -/
theorem writable_of_file (h : firstOk f adr k I = true) : ∀ r ∈ I.writable, Mapped d r.1 r.2 := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 s hs
  split at h
  · next a ha =>
    intro i hi
    have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    dsimp only
    rw [addr_ofNat hadr ha, ← BitVec.ofNat_add]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨hS, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp h
      have := (wordAt_bytes (hL.data _ _ _ hS hb)).1 0 (by rw [dataBytes_length hb]; exact Nat.one_pos)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hty⟩, hsy⟩, ht⟩, hS⟩, hl⟩, hone⟩ := h
      have := (hL.word ht q hq hty hsy hS hone hl).1 (a + i - q.offset) (by omega)
      rwa [← BitVec.ofNat_add, show q.offset + (a + i - q.offset) = a + i by omega] at this
  · cases h

end

end

#guard_axioms firstState_of_file
#guard_axioms scratch_of_file
#guard_axioms cells_of_file
#guard_axioms writable_of_file

end ProverAsm.Runtime.X64
