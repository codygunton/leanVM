module

public import ProverAsm.P02CertSrc.TargetImage
public import ProverAsm.P02CertSrc.RawLists
public import ProverAsm.Runtime.X64.ApartFast
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# The relocated objects, the statics and the pinned tables are apart

The old checker's `ImageSectionsApart` and `LinkedPlaces.apart` are about the places of objects of different labels: no byte of a relocated word, a plain part of a table that has words, a jump table or a static is in another label's object, nor in a pinned read-only table
(two pinned tables may share bytes: the linker merges equal constants). Held `P02M` (`docs/ai/prover-fv/drafts/w1l-cuttables/held/src/ProverAsm/Held/P02OnMain.lean:564-580`):

- `ownPlaces`: the regions of the words (`proveImageAll`, `execOnly` and `targetImage` slots, `staticWords`), the plain parts of the tables that have words, `targetImage.parts`, `staticBytes`, the statics of `proveImageAll` and the jump tables, as `(label, offset, size)`.
- `objsAt adr rs`: the regions with the number of the label and the start and end addresses, `none` if a label has no address.
- `placesApartRaw adr`: `ownPlaces`, and the pinned read-only tables as the lists they are made of (`rawLists`, every pinned table is in one of them, `pinned_sub`), are apart (`apartAll`: of two regions with different labels, one ends before the other starts; regions of one label may meet; the pinned tables, which may share bytes, only have to be off every region of `ownPlaces`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce ProverAsm.Runtime.X64

@[expose] public section

/-- The regions of the held relocated objects and statics. -/
def ownPlaces : List (Label × Nat × Nat) :=
  let words := proveImageAll.slots ++ execOnly.slots ++ targetImage.slots
  let parts := (proveImageAll.parts ++ execOnly.parts).filter fun b ↦ words.any fun w ↦ w.1 == b.1
  words.map (fun w ↦ (w.1, w.2.1, 8)) ++ (parts ++ targetImage.parts ++ staticBytes).map (fun b ↦ (b.1, b.2.1, b.2.2.length)) ++
    staticWords.map (fun w ↦ (w.1, w.2.1, 8)) ++ proveImageAll.statics.map (fun s ↦ (s.1, 0, s.2)) ++
    (proveImageAll.jumps ++ execOnly.jumps ++ targetImage.jumps).map fun j ↦ (j.1, 0, 4 * j.2.length)

/-- The regions with their names and their places: `none` if a label has no address. -/
def objsAt (adr : Label → Option Nat) (rs : List (Label × Nat × Nat)) : Option (List NamedRange) :=
  rs.mapM fun r ↦ (adr r.1).map fun a ↦ (labelKey r.1, a + r.2.1, a + r.2.1 + r.2.2)

/-- The pinned read-only tables, as the lists of `rawLists`: label, offset 0, length. -/
def pinnedRegions : List (Label × Nat × Nat) := rawLists.flatMap fun l ↦ l.map fun t ↦ (t.1, 0, t.2.length)

/-- The test with the witness `W`, a chain of intervals (name, start, end) of the objects of one label, and with name 0 of the pinned tables. -/
def placesApartK (W : KTree) (adr : Label → Option Nat) : Bool :=
  match objsAt adr ownPlaces, objsAt adr pinnedRegions with
  | some A, some B => apartFast W A B
  | _, _ => false

/-- **The relocated objects and the statics are apart** from each other and from the pinned tables. -/
def PlacesApart (adr : Label → Option Nat) : Prop :=
  ∃ A B, objsAt adr ownPlaces = some A ∧ objsAt adr pinnedRegions = some B ∧ apartAll A B = true

theorem placesApart_of {W : KTree} {adr : Label → Option Nat} (h : placesApartK W adr = true) : PlacesApart adr := by
  unfold placesApartK at h
  split at h
  · next A B hA hB => exact ⟨A, B, hA, hB, apartAll_of_fast h⟩
  · cases h

end

#guard_axioms placesApart_of

end ProverAsm.P02CertSrc
