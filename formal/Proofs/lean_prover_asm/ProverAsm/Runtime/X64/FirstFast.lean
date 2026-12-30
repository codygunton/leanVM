module

public import ProverAsm.Runtime.X64.FileFast
public import ProverAsm.Runtime.X64.LoadedBlock
import ProverAsm.Heavy

/-!
# The checks for the first call, for the kernel

`firstOk_of_fast`, `indexOk_of_fast`, `placesOk_of_fast`: tests on the literals `C` and `ph` of the file and on the look-up `lk` give the three
checks of `proverFirstOk`. `dataBytes`, `tlsBytesOf` and `noRelasInRange` are equal to their forms on the literals (`data_eq`, `cell_eq`, `free_eq`),
so the text of `firstOk` stays as it is (`valuesK`). Its test of each byte of a static is `staticK`: the static is one range of `staticsAt`, so no
search of that list is needed.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- The first bytes from the offset `o` of a segment (`firstBytes`). -/
def firstK (C : Ctx) (p : Phdr) (o n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ bif Nat.blt (o + i) p.pFilesz && Nat.blt (p.pOffset + (o + i)) C.n then imgByte C.t (p.pOffset + (o + i)) else 0

/-- `dataBytes`. -/
def dataK (C : Ctx) (ph : List Phdr) (a n : Nat) : Option (List UInt8) :=
  match (ph.filter fun p ↦ p.pType == PT_LOAD).find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pMemsz) with
  | some p => if (p.pFlags &&& PF_R != 0 && p.pFlags &&& PF_W != 0 && (C.rels.hit a n).isEmpty && !dynK C.frm a n) = true then
      some (firstK C p (a - p.pVaddr) n) else none
  | none => none

/-- `tlsBytesOf`. -/
def cellB (C : Ctx) (ph : List Phdr) (v n : Nat) : Option (List UInt8) :=
  match ph.filter fun p ↦ p.pType == 7 with
  | [p] => if (decide (v + n ≤ p.pMemsz) && (C.rels.hit p.pVaddr p.pFilesz).isEmpty) = true then some (firstK C p v n) else none
  | _ => none

/-- The layout's addresses, from the numbers of the labels. -/
abbrev adrOf (lk : Nat → Option Nat) (l : Label) : Option Nat := lk (labelKey l)

def staticWordK (C : Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (I : Image) (l : Label) (o n : Nat) : Option Nat :=
  match adrOf lk l with
  | some a => if within (staticsAt (adrOf lk) I) (a + o) n = true then (dataK C ph (a + o) n).map leNat else none
  | none => none

def cellWordK (C : Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (k : Nat) (I : Image) (l : Label) (o n : Nat) : Option Nat :=
  match tlsOff (adrOf lk) k l with
  | some v => if within (cellsIn (adrOf lk) k I) (v + o) n = true then (cellB C ph (v + o) n).map leNat else none
  | none => none

/-- The first values that `firstOk` asks, with the words `W` of the statics and `V` of the thread-locals. -/
def valuesK (W V : Label → Nat → Nat → Option Nat) (I : Image) : Bool :=
  (I.onces.all fun o ↦ W o.1 o.2 4 == some 3) &&
    W globalPanicCountLabel 0 8 == some 0 && W envLockLabel 0 4 == some 0 &&
    (W minStackDlsymLabel 0 8 == some 1 || W minStackDlsymLabel 0 8 == some 0) &&
    W spawnMinLabel 0 8 == some 0 &&
    isFlag (W hrkAvail 0 1) && isFlag (W hrkInsecure 0 1) &&
    (W hrkDevice 0 4 == some 3 || W hrkDevice 0 4 == some 0) &&
    V spawnHooksDtpoffLabel 0 8 == some 0 && isFlag (V spawnHooksDtpoffLabel 8 1) &&
    V inTaskDtpoffLabel 0 1 == some 0 && V workerIdDtpoffLabel 0 8 == some 0 &&
    (V scratchDtpoffLabel 0 8 == some 0 && V scratchDtpoffLabel 8 8 == some 0 &&
      V scratchDtpoffLabel 16 8 == some 64 && V scratchDtpoffLabel 24 8 == some 0 &&
      isFlag (V scratchDtpoffLabel 32 1) && (V scratchDtpoffLabel 0 40).isSome)

/-- The byte at `a` is a first byte, or of a word from `lo` to `hi` that a relative relocation writes. -/
def dataByteK (C : Ctx) (ph : List Phdr) (lo hi a : Nat) : Bool :=
  (dataK C ph a 1).isSome || match C.rels.hit a 1 with
    | r :: _ => r.rType == R_X86_64_RELATIVE && r.symIdx == 0 && Nat.ble lo r.offset && Nat.ble (r.offset + 8) hi && !dynK C.frm r.offset 8 &&
        Nat.beq (C.rels.hit r.offset 8).length 1
    | [] => false

def dataFrom (C : Ctx) (ph : List Phdr) (lo hi : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => dataByteK C ph lo hi a && dataFrom C ph lo hi (a + 1) n

/-- Each byte of the static `s` is there. -/
def staticK (C : Ctx) (ph : List Phdr) (lk : Nat → Option Nat) (s : Label × Nat) : Bool :=
  match adrOf lk s.1 with
  | some a => dataFrom C ph a (a + s.2) a s.2
  | none => false

/-- `indexOk`. -/
def indexK (C : Ctx) (lk : Nat → Option Nat) (I : Image) : Bool :=
  I.tls.all fun l ↦ match adrOf lk l with
    | some a => (placeK C a 16).isSome && partAt C (a + 8) (List.replicate 8 0)
    | none => false

/-- The region ends at most at `top`. -/
def topK (lk : Nat → Option Nat) (top : Nat) (r : Nat × Nat × Nat) : Bool :=
  okS r.1 && match lk r.1 with
    | some a => Nat.ble (a + r.2.1 + r.2.2) top
    | none => false

/-- `placesOk` without the read-only objects: `topK` tests those. -/
def placesK (lk : Nat → Option Nat) (k size top : Nat) (I : Image) : Bool :=
  Nat.blt top (2 ^ 64) &&
    ((gotRg (I.got ++ I.weak) ++ (tlsRg I ++ (stRg I ++ gotRg runtimeSyms))).all fun r ↦ match adrOf lk r.1 with
      | some a => Nat.ble (a + r.2.1 + r.2.2) top
      | none => false) &&
    (I.locals.all fun s ↦ match tlsOff (adrOf lk) k s.1 with
      | some v => Nat.ble (v + s.2) size
      | none => false) &&
    I.locals.all fun s ↦ I.locals.all fun s' ↦ decide (s = s') ||
      match tlsOff (adrOf lk) k s.1, tlsOff (adrOf lk) k s'.1 with
      | some v, some v' => Nat.ble (v + s.2) v' || Nat.ble (v' + s'.2) v
      | _, _ => false

end

public section

variable {f : File} {C : Ctx} {ph : List Phdr} {lk : Nat → Option Nat} {k : Nat} {I : Image}

theorem FileTab.free_eq (h : FileTab f C) (a n : Nat) : f.noRelasInRange a n = (C.rels.hit a n).isEmpty := by
  rw [← h.hit_filter, Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff]
  unfold File.noRelasInRange
  simp only [List.all_eq_true, Bool.not_eq_true']
  exact forall₂_congr fun _ _ ↦ Bool.eq_false_iff

theorem firstBytes_eq (h : FileTab f C) (p : Phdr) (o n : Nat) : firstBytes f p o n = firstK C p o n := by
  unfold firstBytes firstK
  refine List.map_congr_left fun i _ ↦ ?_
  rw [h.bytes]
  unfold img
  dsimp only
  rw [Array.getElem?_ofFn]
  by_cases h1 : o + i < p.pFilesz
  · by_cases h2 : p.pOffset + (o + i) < C.n
    · simp [h1, h2, Nat.blt_eq.mpr h1, Nat.blt_eq.mpr h2]
    · have : Nat.blt (p.pOffset + (o + i)) C.n = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h2
      simp [h2, this]
  · have : Nat.blt (o + i) p.pFilesz = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact h1
    simp [h1, this]

theorem data_eq (h : FileTab f C) (hp : f.phdrs = ph) (a n : Nat) : dataBytes f a n = dataK C ph a n := by
  subst hp
  unfold dataBytes dataK File.loadSegments
  simp only [h.free_eq, h.writes_eq, firstBytes_eq h]
  rfl

theorem cell_eq (h : FileTab f C) (hp : f.phdrs = ph) (v n : Nat) : tlsBytesOf f v n = cellB C ph v n := by
  subst hp
  unfold tlsBytesOf cellB
  simp only [h.free_eq, firstBytes_eq h]
  rfl

theorem staticWord_eq (h : FileTab f C) (hp : f.phdrs = ph) : staticWord f (adrOf lk) I = staticWordK C ph lk I := by
  funext l o n
  unfold staticWord staticWordK
  simp only [data_eq h hp]
  rfl

theorem cellWord_eq (h : FileTab f C) (hp : f.phdrs = ph) : cellWord f (adrOf lk) k I = cellWordK C ph lk k I := by
  funext l o n
  unfold cellWord cellWordK
  simp only [cell_eq h hp]
  rfl

/-- A range of a static is in the statics. -/
private theorem within_of {S : List (Nat × Nat)} {b s a n : Nat} (hm : (b, s) ∈ S) (h1 : b ≤ a) (h2 : a + n ≤ b + s) : within S a n = true :=
  List.any_eq_true.mpr ⟨_, hm, Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2⟩⟩

theorem dataByte_ok (h : FileTab f C) (hp : f.phdrs = ph) {adr : Label → Option Nat} {b s a : Nat} (hm : (b, s) ∈ staticsAt adr I)
    (h1 : b ≤ a) (h2 : a < b + s) (hb : dataByteK C ph b (b + s) a = true) : dataByteOk f adr I a = true := by
  unfold dataByteK at hb
  unfold dataByteOk
  rw [data_eq h hp, within_of hm h1 h2, Bool.true_and, Bool.or_eq_true]
  rcases Bool.or_eq_true_iff.mp hb with hb | hb
  · exact .inl hb
  · refine .inr ?_
    split at hb
    · next r rs hr =>
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
      obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hb
      have hin : r ∈ C.rels.hit a 1 := by rw [hr]; exact List.mem_cons_self
      rw [← h.hit_filter, List.mem_filter] at hin
      obtain ⟨hin, ht⟩ := hin
      rw [h.touch_eq hin, hits_iff] at ht
      have self : r ∈ C.rels.hit r.offset 8 := by
        rw [← h.hit_filter, List.mem_filter, h.touch_eq hin, hits_iff]
        exact ⟨hin, by omega⟩
      have one : C.rels.hit r.offset 8 = [r] := by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp t6
        rw [hx] at self ⊢
        rw [List.mem_singleton.mp self]
      refine List.any_eq_true.mpr ⟨r, hin, ?_⟩
      rw [h.hit_filter, one, h.writes_eq, h.dyn, within_of hm t3 t4, t1, t2, t5]
      simp only [Bool.and_true, beq_self_eq_true, decide_true, Bool.and_eq_true, decide_eq_true_iff]
      omega
    · cases hb

private theorem dataFrom_ok : ∀ {n lo hi a : Nat}, dataFrom C ph lo hi a n = true → ∀ i < n, dataByteK C ph lo hi (a + i) = true
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, _, _, a, h, i, hi => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => exact h1
    | succ i =>
      have := dataFrom_ok h2 i (by omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- **`firstOk`, from the tests.** -/
theorem firstOk_of_fast (h : FileTab f C) (hp : f.phdrs = ph) (hv : valuesK (staticWordK C ph lk I) (cellWordK C ph lk k I) I = true)
    (hs : I.statics.all (staticK C ph lk) = true) (hl : (I.locals.all fun s ↦ (cellWordK C ph lk k I s.1 0 s.2).isSome) = true) :
    firstOk f (adrOf lk) k I = true := by
  unfold firstOk
  rw [staticWord_eq h hp, cellWord_eq h hp]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hv, List.all_eq_true.mpr fun s hm ↦ ?_⟩, hl⟩
  have ht := List.all_eq_true.mp hs s hm
  unfold staticK at ht
  split at ht
  · next a ha =>
    rw [ha]
    refine List.all_eq_true.mpr fun i hi ↦ ?_
    have hi := List.mem_range.mp hi
    exact dataByte_ok h hp (List.mem_filterMap.mpr ⟨s, hm, by rw [ha]; rfl⟩) (Nat.le_add_right _ _) (by omega) (dataFrom_ok ht i hi)
  · cases ht

theorem indexOk_of_fast (h : FileTab f C) (hi : indexK C lk I = true) : indexOk f (adrOf lk) I = true := by
  unfold indexOk
  refine List.all_eq_true.mpr fun l hl ↦ ?_
  have ht := List.all_eq_true.mp hi l hl
  split at ht
  · next a ha =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h1
    have h2 := partAt_eq h h2
    rw [List.length_replicate] at h2
    rw [ha]
    dsimp only
    rw [h.place_bytes ho, h2]
    simp
  · cases ht

/-- **`placesOk`, from the tests.** `rows` has the read-only objects of both images. -/
theorem placesOk_of_fast {J : Image} {size top : Nat} {rows : List (Nat × Nat × Nat)}
    (hr : ∀ r ∈ roRg I ++ roRg J, r ∈ rows.map fun r ↦ (strK r.1, r.2)) (ht : rows.all (topK lk top) = true)
    (hp : placesK lk k size top I = true) : placesOk (adrOf lk) k size top I J = true := by
  unfold placesK at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := hp
  unfold placesOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true (Nat.blt_eq.mp p1), List.all_eq_true.mpr fun r hm ↦ ?_⟩, p3⟩, p4⟩
  have p2 := List.all_eq_true.mp p2
  have ro : r ∈ roRg I ++ roRg J → (match adrOf lk r.1 with
      | some a => Nat.ble (a + r.2.1 + r.2.2) top
      | none => false) = true := fun hm ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hr r hm)
    have := List.all_eq_true.mp ht x hx
    unfold topK at this
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp this
    show (match adrOf lk (strK x.1) with
      | some a => Nat.ble (a + x.2.1 + x.2.2) top
      | none => false) = true
    rw [adrOf, key_strK h1]
    exact h2
  unfold placedRg at hm
  simp only [List.mem_append] at hm ro p2
  rcases hm with (((hm | hm) | hm) | hm) | hm | hm
  · exact ro (.inl hm)
  · exact p2 r (.inl hm)
  · exact p2 r (.inr (.inl hm))
  · exact p2 r (.inr (.inr (.inl hm)))
  · exact ro (.inr hm)
  · exact p2 r (.inr (.inr (.inr hm)))

end

#guard_axioms firstOk_of_fast
#guard_axioms indexOk_of_fast
#guard_axioms placesOk_of_fast

end ProverAsm.Runtime.X64
