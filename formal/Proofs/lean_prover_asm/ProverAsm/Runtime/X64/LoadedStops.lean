module

public import ProverAsm.Runtime.X64.LoadedLayout
public import ProverAsm.Runtime.X64.ProverLayout
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import Bridge.ProverAsm.Statement.Runtime.Setup
import ProverAsm.Heavy

/-!
# Each stop entry has an address of its own

The end theorems let a run end at a stop entry: `AtStop`, `AtAllocFailure` and the stops of the setups compare the
machine's `pc` with the entry's address, not with its name. With another function at that address, a run that calls this
function would count as stopped. `stopsApart` refuses such a layout: no other label is at a stop entry's address, and no
two stop entries are at one address.

- `stop_unique`: a label at a stop entry's address is that entry.
- `resume_apart`, `handleError_apart`: the premises of `allocAbort_not_resume` and `joinStop_least`; `other_entry`'s
  premise is `stop_ne`.

`abort` and `_Unwind_Resume` are functions of the library. The check allows that the layout does not have them; then no
theorem here speaks of their addresses.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (allocFailureEntries)

@[expose] public section

/-- The stop entries that the file imports. -/
def importedStops : List Label := ["abort", "_Unwind_Resume"]

/-- The number `k` of a stop entry, or of none, is at the address `a` alone. -/
def aloneAt (es : List (Nat × Nat)) (k a : Nat) : Bool := es.all fun e ↦ !Nat.beq e.2 a || Nat.beq e.1 k

/-- The labels `ls` are each alone at their address, for the addresses `adr` and all labels `es` with their addresses; a label
with no address is one of `imp`. -/
def apartIn (ls imp : List Label) (adr : Label → Option Nat) (es : List (Nat × Nat)) : Bool :=
  ls.all fun s ↦ match adr s with
    | some a => aloneAt es (labelKey s) a
    | none => imp.contains s

/-- `apartIn` for the labels of a layout. -/
def apartOf (ls imp : List Label) (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  apartIn ls imp (layoutAddr spec lay X) (labelTab (dataSecs spec lay X) ++ codeTab (lay.rawSectionsExt spec X))

/-- **No other label of the layout is at the address of a stop entry**, and each stop entry but the imported ones has an
address. -/
def stopsApart (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  apartOf stopEntries importedStops spec lay X

/-- The three functions of std at which `POOL`'s setup can end and that are no stop entries: a used up count of thread ids, a
failed thread-local key, and the print of a message on keys. -/
def poolEnds : List Label := [PoolInit.idExhaustedLabel, Spawn.keyFailLabel, Spawn.stderrFmtLabel]

/-- The two functions of std at which `TOPOLOGY`'s setup can end and that are no stop entries (`Topo.findMountLabel`, `Topo.PathFwd.startsWithLabel`): their own code is in the file. Its other ends are requests to the C library. -/
def topoStd : List Label := [Topo.findMountLabel, Topo.PathFwd.startsWithLabel]

/-- **No other label of the layout is at the address of one of `poolEnds`**, and each has an address. -/
def endsApart (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Bool :=
  apartOf poolEnds [] spec lay X

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- An address of the layout is in its two lists. -/
theorem layoutAddr_mem {l : Label} {a : Nat} (h : layoutAddr spec lay X l = some a) :
    (labelKey l, a) ∈ labelTab (dataSecs spec lay X) ++ codeTab (lay.rawSectionsExt spec X) := by
  have key {es : List (Nat × Nat)} {b : Nat} (h : keyIn es (labelKey l) = some b) : (labelKey l, b) ∈ es := by
    obtain ⟨⟨k, v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hk := Nat.eq_of_beq_eq_true (List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) hf)
    rw [show labelKey l = k from hk]
    exact List.mem_of_find?_eq_some hf
  unfold layoutAddr addrTab at h
  dsimp only at h
  split at h
  · next b hb =>
    split at h
    · obtain rfl := Option.some.inj h
      exact List.mem_append_left _ (key hb)
    · cases h
  · split at h
    · next b hb =>
      split at h
      · obtain rfl := Option.some.inj h
        exact List.mem_append_right _ (key hb)
      · cases h
    · cases h

/-- **A label at a stop entry's address is that entry.** -/
theorem stop_unique (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ s ∈ stopEntries, (layoutAddr spec lay X s).isSome → ∀ l, (layoutAddr spec lay X l).isSome →
      Kraken.label! l = Kraken.label! s → l = s := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  intro s hs hb l ha e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ha
  have h := List.all_eq_true.mp h s hs
  rw [hb] at h
  have hab : a = b := by
    rw [← layoutAddr_host hX l a ha, ← layoutAddr_host hX s b hb]
    unfold addrOf
    rw [e]
  have h := List.all_eq_true.mp h _ (layoutAddr_mem ha)
  rw [hab, Nat.beq_refl, Bool.not_true, Bool.false_or] at h
  exact labelKey_inj (Nat.eq_of_beq_eq_true h)

/-- **Another label is at no stop entry's address**: the premise of `other_entry`. -/
theorem stop_ne (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) {s l : Label}
    (hs : s ∈ stopEntries) (hi : s ∉ importedStops) (hl : (layoutAddr spec lay X l).isSome) (hne : l ≠ s) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    Kraken.label! l ≠ Kraken.label! s := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  exact fun e ↦ hne (stop_unique hX h s hs (stop_some h hs hi) l hl e)
where
  stop_some (h : stopsApart spec lay X = true) {s : Label} (hs : s ∈ stopEntries) (hi : s ∉ importedStops) :
      (layoutAddr spec lay X s).isSome := by
    have h := List.all_eq_true.mp h s hs
    split at h
    · next a ha => rw [ha]; rfl
    · exact absurd (List.contains_iff_mem.mp h) hi

/-- `resume_unwind` is at none of the allocation failures' addresses: the premise of `allocAbort_not_resume`. -/
theorem resume_apart (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ l ∈ allocFailureEntries, Kraken.label! resumeUnwindLabel ≠ Kraken.label! l := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have key : ∀ l ∈ allocFailureEntries, l ∈ stopEntries ∧ l ∉ importedStops ∧ resumeUnwindLabel ≠ l := by decide +kernel
  exact fun l hl ↦ stop_ne hX h (key l hl).1 (key l hl).2.1
    (stop_ne.stop_some h (by decide +kernel) (by decide +kernel)) (key l hl).2.2

/-- `raw_vec::handle_error` is at none of the aborting entries' addresses: the premise of `joinStop_least`. `ha`: the C library's `abort` has an
address in the layout. -/
theorem handleError_apart (hX : lay.structuralOkExt spec X = true) (h : stopsApart spec lay X = true) (ha : (layoutAddr spec lay X "abort").isSome) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ l ∈ abortEntries, Kraken.label! rawVecHandleErrorLabel ≠ Kraken.label! l := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have key : ∀ l ∈ abortEntries, l ∈ stopEntries ∧ (l ∉ importedStops ∨ l = "abort") ∧ l ≠ rawVecHandleErrorLabel := by decide +kernel
  intro l hl
  have hs : (layoutAddr spec lay X l).isSome := (key l hl).2.1.elim (stop_ne.stop_some h (key l hl).1) fun e ↦ e ▸ ha
  exact (stop_ne hX h (s := rawVecHandleErrorLabel) (by decide +kernel) (by decide +kernel) hs (key l hl).2.2).symm

end

#guard_axioms stop_unique
#guard_axioms stop_ne
#guard_axioms resume_apart
#guard_axioms handleError_apart

end ProverAsm.Runtime.X64
