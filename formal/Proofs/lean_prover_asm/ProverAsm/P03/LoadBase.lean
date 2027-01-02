module

public import ProverAsm.P03.Loaded
public import ProverAsm.P02CertSrc.LoadedNames
public import ProverAsm.Runtime.X64.StructFast
import all ProverAsm.Runtime.X64.StructFast
import all Elf.X64.HostExt
import all Elf.X64.Linear
import all Bridge.Elf.ElfWitness
import ProverAsm.Heavy

/-!
# The program at any load base (x86-64)

The checks of the linked file have its sections at the file's own addresses. The kernel loads the program at a base `B` of its choice. Here are the layout, the host and the loader's rule at `B`, and what the checks at 0 give there:

- **`structuralOkExt_moved`**: a layout that is right at the file's addresses is right at `B`;
- **`host_moved`**: on the host at `B` each function is placed, and each label is at its moved address;
- **`fileAt_moved`**: the image's objects are in the memory of a process that has the file at `B`.

**Not all sections move.** The labels `x@DTPOFF` are offsets from the thread pointer. The layout has them as empty sections just below `2 ^ 64` (`moveHi`), and they stay.

**The C library** (`lib`) is at its real addresses and does not move. That the sections of the moved file and of the library are right together is the premise `h` of `host_moved` and `fileAt_moved`. No lemma here gives it from a check at 0.
-/

set_option linter.concreteInstances false

namespace ProverAsm.P03

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (tableAlign)

@[expose] public section

/-- From here on the layout has offsets from the thread pointer, not addresses. -/
def moveHi : Nat := 2 ^ 64 - 4096

/-- The address `a` of the file in a process with the load base `B`. An offset from the thread pointer stays. -/
def movedAddr (B a : Nat) : Nat := if a < moveHi then B + a else a

/-- The section `s` of the file at the load base `B`. -/
def movedSec (B : Nat) (s : FlatSec Instr ConstExpr) : FlatSec Instr ConstExpr := { s with vaddr := movedAddr B s.vaddr }

/-- The layout of the file at the load base `B`. -/
def movedLayout (B : Nat) (lay : X64ElfLayout) : X64ElfLayout :=
  { lay with
    codeAddrs := lay.codeAddrs.map (movedAddr B)
    rodataAddrs := lay.rodataAddrs.map (movedAddr B)
    gotAddrs := lay.gotAddrs.map fun e ↦ (e.1, movedAddr B e.2) }

/-- **The base `B` is a page's address, and the moved sections have room.** Strict, so that no moved section meets the offsets from the thread pointer. -/
structure BaseOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (B : Nat) : Prop where
  page : B % 4096 = 0
  room : ∀ s ∈ lay.rawSectionsExt spec X, s.vaddr < moveHi → B + s.vaddr + s.byteLen < moveHi

/-- **The host of the file at the load base `B`.** `X` are sections of the file and move; `lib` is the C library at its real addresses. -/
@[instance_reducible]
def mkX64HostExtAt (spec : X64ElfSpec) (lay : X64ElfLayout) (X lib : List (FlatSec Instr ConstExpr)) (B : Nat)
    (h : (movedLayout B lay).structuralOkExt spec (X.map (movedSec B) ++ lib) = true) : Host :=
  mkX64HostExt spec (movedLayout B lay) (X.map (movedSec B) ++ lib) h

/-- **The loader's rule at the base `B`** for the file with the bytes `bs`, a hypothesis on the process. -/
def BytesLoadedAt (bs : ByteArray) (B : Nat) (d : DataMem) : Prop :=
  ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → FileLoadedAt f (BitVec.ofNat 64 B) d

/-- The label `l` has an address below the offsets from the thread pointer. -/
def lowLabel (adr : Label → Option Nat) (l : Label) : Bool := match adr l with
  | some a => decide (a < moveHi)
  | none => false

/-- **Each label of the image's read-only objects is an address of the file**, and no offset from the thread pointer. -/
def lowOk (adr : Label → Option Nat) (I : Image) : Bool :=
  (I.tables.all fun t ↦ lowLabel adr t.1) && (I.parts.all fun p ↦ lowLabel adr p.1) && (I.slots.all fun s ↦ lowLabel adr s.1 && lowLabel adr s.2.2) &&
    I.jumps.all fun j ↦ lowLabel adr j.1 && j.2.all (lowLabel adr)

end

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X lib : List (FlatSec Instr ConstExpr)} {B : Nat}

private abbrev Sec := FlatSec Instr ConstExpr

/-! ## The sections move together -/

private theorem raw_moved (X : List Sec) : (movedLayout B lay).rawSectionsExt spec (X.map (movedSec B)) = (lay.rawSectionsExt spec X).map (movedSec B) := by
  unfold X64ElfLayout.rawSectionsExt X64ElfLayout.rawSections movedLayout
  simp only [List.map_append, List.map_map, List.zip_map_right, List.zip_map_left, List.append_cancel_right_eq]
  congr 1

/-- What is asked of two sections, for the order to stay. -/
private def Room (B : Nat) (s : Sec) : Prop := s.vaddr < moveHi → B + s.vaddr + s.byteLen < moveHi

private theorem moved_le {s t : Sec} (hs : Room B s) (ht : Room B t) : movedAddr B s.vaddr ≤ movedAddr B t.vaddr ↔ s.vaddr ≤ t.vaddr := by
  unfold Room at hs ht
  unfold movedAddr
  split <;> split <;> omega

private theorem insert_moved (s : Sec) (hs : Room B s) : ∀ xs : List Sec, (∀ x ∈ xs, Room B x) → insertByVaddr (movedSec B s) (xs.map (movedSec B)) = (insertByVaddr s xs).map (movedSec B)
  | [], _ => rfl
  | x :: xs, h => by
    have e := moved_le hs (h x List.mem_cons_self)
    rw [List.map_cons, insertByVaddr, insertByVaddr]
    by_cases hx : s.vaddr ≤ x.vaddr
    · rw [ite_eq_left hx, ite_eq_left (show (movedSec B s).vaddr ≤ (movedSec B x).vaddr from e.2 hx)]
      rfl
    · rw [ite_eq_right hx, ite_eq_right (show ¬ (movedSec B s).vaddr ≤ (movedSec B x).vaddr from fun h ↦ hx (e.1 h)), insert_moved s hs xs fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
      rfl

private theorem sort_moved : ∀ xs : List Sec, (∀ x ∈ xs, Room B x) → sortByVaddr (xs.map (movedSec B)) = (sortByVaddr xs).map (movedSec B)
  | [], _ => rfl
  | x :: xs, h => by
    have h' := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, sortByVaddr, sortByVaddr, sort_moved xs h']
    exact insert_moved x (h x List.mem_cons_self) _ fun y hy ↦ h' y ((mem_sortByVaddr _ y).mp hy)

private theorem dirs_moved : ∀ ss : List Sec, flattenDirSizes (ss.map (movedSec B)) = flattenDirSizes ss
  | [] => rfl
  | [_] => rfl
  | _ :: t :: ss => by
    have ih := dirs_moved (t :: ss)
    simp only [List.map_cons, flattenDirSizes] at ih ⊢
    rw [ih]
    rfl

private theorem bytes_same {l l' : Sizes} (h1 : l'.instrSize = l.instrSize) (h2 : l'.alignSize = l.alignSize) (p : Program) (k : Nat) : progByteSize l' p k = progByteSize l p k := by
  have e : (fun i (d : Directive) ↦ l'.size d i) = fun i d ↦ l.size d i := by
    funext i d
    unfold Sizes.size
    rw [h1, h2]
  unfold progByteSize
  rw [e]

private theorem secs_moved {l l' : Sizes} (h1 : l'.instrSize = l.instrSize) (h2 : l'.alignSize = l.alignSize) : ∀ (ss : List Sec) (k : Nat), (∀ s ∈ ss, Room B s) → flatSecsOk l ss k = true →
    flatSecsOk l' (ss.map (movedSec B)) k = true
  | [], _, _, _ => rfl
  | [s], k, hr, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil] at h ⊢
    refine ⟨(bytes_same h1 h2 _ _).trans h.1, ?_⟩
    have := hr s List.mem_cons_self
    unfold Room moveHi at this
    show movedAddr B s.vaddr + s.byteLen < 2 ^ 64
    unfold movedAddr moveHi
    split <;> omega
  | s :: t :: ss, k, hr, h => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, List.map_cons] at h ⊢
    refine ⟨⟨(bytes_same h1 h2 _ _).trans h.1.1, ?_⟩, secs_moved h1 h2 (t :: ss) _ (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)) h.2⟩
    have a := hr s List.mem_cons_self
    have b := h.1.2
    unfold Room at a
    show movedAddr B s.vaddr + s.byteLen ≤ movedAddr B t.vaddr
    unfold movedAddr
    split <;> split <;> omega

public section

/-- **A layout that is right at the file's addresses is right at each base.** -/
theorem structuralOkExt_moved (h0 : lay.structuralOkExt spec X = true) (hB : BaseOk spec lay X B) : (movedLayout B lay).structuralOkExt spec (X.map (movedSec B)) = true := by
  have hs : (movedLayout B lay).sortedSectionsExt spec (X.map (movedSec B)) = (lay.sortedSectionsExt spec X).map (movedSec B) := by
    unfold X64ElfLayout.sortedSectionsExt
    rw [raw_moved, sort_moved _ hB.room]
  have hr : ∀ s ∈ lay.sortedSectionsExt spec X, Room B s := fun s h ↦ hB.room s ((mem_sortByVaddr _ s).mp h)
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h0
  refine ⟨⟨⟨⟨⟨⟨by simpa [movedLayout] using h1, h2⟩, by simpa [movedLayout] using h3⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_map]
    exact h4
  · rw [hs, dirs_moved]
    exact h5
  · have e1 : ((movedLayout B lay).flatLayoutExt spec (X.map (movedSec B))).instrSize = (lay.flatLayoutExt spec X).instrSize := by
      unfold X64ElfLayout.flatLayoutExt
      dsimp only
      rw [hs, dirs_moved]
    have e2 : ((movedLayout B lay).flatLayoutExt spec (X.map (movedSec B))).alignSize = (lay.flatLayoutExt spec X).alignSize := by
      unfold X64ElfLayout.flatLayoutExt
      dsimp only
      rw [hs, dirs_moved]
    have h := secs_moved e1 e2 _ 0 hr h6
    rwa [← hs] at h
  · have e : progLabels ((movedLayout B lay).flatProgExt spec (X.map (movedSec B))) = progLabels (lay.flatProgExt spec X) := by
      unfold X64ElfLayout.flatProgExt
      rw [hs, flatten_labels, flatten_labels, List.flatMap_map]
      rfl
    rw [e]
    exact h7

end

/-! ## The labels -/

/-- The bytes of each section are those of its directives. -/
private theorem bytes_of_flat (l : Sizes) : ∀ (ss : List Sec) (k : Nat), (∀ s ∈ ss, s.dirSizes.length = s.prog.length) → flatSecsOk l ss k = true →
    (∀ i (hi : i < (flattenDirSizes ss).length), l.instrSize (k + i) = max 1 (flattenDirSizes ss)[i]) → (∀ i (hi : i < (flattenDirSizes ss).length), l.alignSize (k + i) = max 1 (flattenDirSizes ss)[i]) →
    ∀ s ∈ ss, (s.prog.zipWith directiveBytes s.dirSizes).sum = s.byteLen
  | [], _, _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | s :: ss, k, hn, h, hr, ha => by
    have head : progByteSize l s.prog k = (s.prog.zipWith directiveBytes s.dirSizes).sum := by
      refine progByteSize_eq l s.prog s.dirSizes k (hn s List.mem_cons_self).symm (fun i hi ↦ ?_) fun i hi ↦ ?_
      · obtain ⟨hj, e⟩ := startSizes s ss i hi
        rw [hr i hj, e]
      · obtain ⟨hj, e⟩ := startSizes s ss i hi
        rw [ha i hj, e]
    cases ss with
    | nil =>
      simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      intro t ht
      obtain rfl := List.mem_singleton.1 ht
      exact head.symm.trans h.1
    | cons t ss =>
      simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl := hn s List.mem_cons_self
      refine fun x hx ↦ (List.mem_cons.1 hx).elim (fun e ↦ e ▸ head.symm.trans h.1.1) (bytes_of_flat l (t :: ss) _ (fun y hy ↦ hn y (List.mem_cons_of_mem _ hy)) h.2 (fun i hi ↦ ?_) (fun i hi ↦ ?_) x)
      · obtain ⟨hj, e⟩ := tailSizes s t ss i hi
        rw [← hl, show k + s.dirSizes.length + 1 + i = k + (s.dirSizes.length + 1 + i) by omega, hr _ hj, e]
      · obtain ⟨hj, e⟩ := tailSizes s t ss i hi
        rw [← hl, show k + s.dirSizes.length + 1 + i = k + (s.dirSizes.length + 1 + i) by omega, ha _ hj, e]

/-- A place in a section is not behind its end. -/
private theorem offset_le (h0 : lay.structuralOkExt spec X = true) {s : Sec} (hs : s ∈ lay.rawSectionsExt spec X) (j : Nat) : secOffset s j ≤ s.byteLen := by
  have hb : (flattenDirSizes (lay.sortedSectionsExt spec X)).length ≤ 1048576 := by
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.2
  have e := bytes_of_flat _ _ 0 (dirSizes_ext h0) (sections_ok h0) (fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).1)
    (fun i hi ↦ by rw [Nat.zero_add]; exact (flatLayoutExt_size hb (List.getElem?_eq_getElem hi)).2) s ((mem_sortByVaddr _ s).mpr hs)
  have h := congrArg List.sum (List.take_append_drop j (s.prog.zipWith directiveBytes s.dirSizes))
  rw [List.sum_append] at h
  unfold secOffset
  omega

public section

/-- A label of the file's layout is in the moved one, at its moved address. -/
theorem labelAt_moved (h0 : lay.structuralOkExt spec X = true) (hB : BaseOk spec lay X B) {l : Label} {a : Nat} (h : LabelAt spec lay X l a) :
    LabelAt spec (movedLayout B lay) (X.map (movedSec B) ++ lib) l (movedAddr B a) := by
  obtain ⟨s, hs, j, hj, rfl⟩ := h
  refine ⟨movedSec B s, ?_, j, hj, ?_⟩
  · have h : movedSec B s ∈ (movedLayout B lay).rawSectionsExt spec (X.map (movedSec B)) := raw_moved (B := B) X ▸ List.mem_map_of_mem hs
    exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
  · have h1 := hB.room s hs
    have h2 := offset_le h0 hs j
    show movedAddr B (s.vaddr + secOffset s j) = movedAddr B s.vaddr + secOffset s j
    unfold movedAddr
    split <;> split <;> omega

/-- **Every function is placed, and every label is at its moved address.** -/
theorem host_moved (h0 : lay.structuralOkExt spec X = true) (hB : BaseOk spec lay X B) (h : (movedLayout B lay).structuralOkExt spec (X.map (movedSec B) ++ lib) = true) :
    letI : Host := mkX64HostExtAt spec lay X lib B h
    (∀ s ∈ lay.rawSectionsExt spec X, ∃ k, Placed s.prog k ∧ ∀ j ≤ s.prog.length, Host.addrOf (k + j) = Int64.ofNat (movedAddr B s.vaddr + secOffset s j)) ∧
      ∀ l a, layoutAddr spec lay X l = some a → (addrOf l).toNat = movedAddr B a := by
  let : Host := mkX64HostExtAt spec lay X lib B h
  refine ⟨fun s hs ↦ ?_, fun l a hl ↦ ?_⟩
  · have hm : movedSec B s ∈ (movedLayout B lay).rawSectionsExt spec (X.map (movedSec B)) := raw_moved (B := B) X ▸ List.mem_map_of_mem hs
    exact X64ElfLayout.structuralOkExt_addrOf h ((List.mem_append.1 hm).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h))
  · obtain ⟨hat, hlt⟩ := layoutAddr_at hl
    refine labelAt_addr h (labelAt_moved h0 hB hat) ?_
    obtain ⟨s, hs, j, -, rfl⟩ := hat
    have h1 := hB.room s hs
    have h2 := offset_le h0 hs j
    unfold moveHi at h1
    unfold movedAddr moveHi
    split <;> omega

end

/-! ## The image -/

private theorem low_some {adr : Label → Option Nat} {l : Label} (h : lowLabel adr l = true) : ∃ a, adr l = some a ∧ a < moveHi := by
  unfold lowLabel at h
  split at h
  · next a ha => exact ⟨a, ha, of_decide_eq_true h⟩
  · cases h

/-- Each alignment of a table divides a page. -/
private theorem align_page (l : Label) : tableAlign l ∣ 4096 := by
  unfold tableAlign
  split_ifs <;> decide

public section

/-- **The image in the memory of a process that has the file at `B`**, from the checks at the file's addresses. -/
theorem fileAt_moved {f : File} {d : DataMem} {I : Image} (h0 : lay.structuralOkExt spec X = true) (hB : BaseOk spec lay X B) (h : (movedLayout B lay).structuralOkExt spec (X.map (movedSec B) ++ lib) = true)
    (hi : imageOk f (layoutAddr spec lay X) I = true) (hlow : lowOk (layoutAddr spec lay X) I = true) (hL : FileLoadedAt f (BitVec.ofNat 64 B) d) :
    letI : Host := mkX64HostExtAt spec lay X lib B h
    FileAt I d := by
  -- the objects at the addresses `A0` of the host at 0
  obtain ⟨A0, g0, a1, a2, a3, a4⟩ : ∃ A0 : Label → BitVec 64, (∀ l a, layoutAddr spec lay X l = some a → (A0 l).toNat = a) ∧ (∀ t ∈ I.tables, BytesAt d (BitVec.ofNat 64 B + A0 t.1) t.2) ∧
      (∀ p ∈ I.parts, BytesAt d (BitVec.ofNat 64 B + A0 p.1 + BitVec.ofNat 64 p.2.1) p.2.2) ∧
      (∀ s ∈ I.slots, ProverAsm.Runtime.WordAt d (BitVec.ofNat 64 B + A0 s.1 + BitVec.ofNat 64 s.2.1) 8 (BitVec.ofNat 64 B + A0 s.2.2).toNat) ∧
      ∀ j ∈ I.jumps, ∀ i (h : i < j.2.length), ∃ v : BitVec 32, ProverAsm.Runtime.WordAt d (BitVec.ofNat 64 B + A0 j.1 + BitVec.ofNat 64 (4 * i)) 4 v.toNat ∧ A0 j.1 + v.signExtend 64 = A0 j.2[i] := by
    let : Host := mkX64HostExt spec lay X h0
    have A := imageAt_base hL (layoutAddr_host h0) hi
    exact ⟨addrOf, layoutAddr_host h0, A.table, A.part, A.slot, A.jump⟩
  have g1 := (host_moved h0 hB h).2
  let : Host := mkX64HostExtAt spec lay X lib B h
  -- a label of the image is moved by the base
  have key : ∀ l, lowLabel (layoutAddr spec lay X) l = true → BitVec.ofNat 64 B + A0 l = addrOf l := fun l hl ↦ by
    obtain ⟨a, ha, hlt⟩ := low_some hl
    have e0 := g0 l a ha
    have e1 := g1 l a ha
    rw [movedAddr, ite_eq_left hlt] at e1
    apply BitVec.eq_of_toNat_eq
    have := (addrOf l).isLt
    rw [BitVec.toNat_add, e0, BitVec.toNat_ofNat]
    omega
  simp only [lowOk, Bool.and_eq_true, List.all_eq_true] at hlow
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlow
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun p hp ↦ ?_, fun s hs ↦ ?_, fun j hj i hi' ↦ ?_⟩
  · have := a1 t ht
    rwa [key _ (l1 t ht)] at this
  · show (addrOf t.1).toNat % tableAlign t.1 = 0
    simp only [imageOk, Bool.and_eq_true, List.all_eq_true] at hi
    have hal := (hi.1.1.1.1.2 t ht).2
    obtain ⟨a, ha, hlt⟩ := low_some (l1 t ht)
    unfold tableAlignOk at hal
    rw [ha] at hal
    rw [g1 _ _ ha, movedAddr, ite_eq_left hlt]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right ((align_page _).trans (Nat.dvd_of_mod_eq_zero hB.page))).2 (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hal)))
  · have := a2 p hp
    rwa [key _ (l2 p hp)] at this
  · have := a3 s hs
    rwa [key _ (l3 s hs).1, key _ (l3 s hs).2] at this
  · obtain ⟨v, h1, h2⟩ := a4 j hj i hi'
    rw [key _ (l4 j hj).1] at h1
    refine ⟨v, h1, ?_⟩
    rw [← key _ (l4 j hj).1, ← key _ ((l4 j hj).2 _ (List.getElem_mem hi')), BitVec.add_assoc, h2]

end

end ProverAsm.P03

#guard_axioms ProverAsm.P03.structuralOkExt_moved
#guard_axioms ProverAsm.P03.host_moved
#guard_axioms ProverAsm.P03.fileAt_moved
