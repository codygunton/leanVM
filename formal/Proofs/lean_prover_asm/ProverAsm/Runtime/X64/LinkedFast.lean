module

public import ProverAsm.Runtime.X64.KeyTree
public import ProverAsm.Runtime.X64.ProverLayout
import ProverAsm.Heavy

/-!
# `linkedOk` with search trees

`linkedOk` searches the lists of all labels and of all sections for each object. `linkedFast` has a tree in the place of
each list. `linkedOk_of_fast`: it gives `linkedOk`. The sections come in as rows of numbers (`rowOf`), so the kernel makes
the number of each label once, and in parts (`rows_append`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Bus.X64.LayoutTables (inPrefixLabel)
open ProverAsm.Statement.Bus (keccakHeadLabel)

@[expose] public section

/-- A section in numbers: its address, its bytes, the label that begins it, its labels with their addresses. -/
structure Row where
  va : Nat
  len : Nat
  head : Option Nat
  labels : List (Nat × Nat)

def rowOf (s : FlatSec Instr ConstExpr) : Row := ⟨s.vaddr, s.byteLen, headKey s, labelsFrom s.prog s.dirSizes s.vaddr⟩

/-- The two lists of pairs are the same. -/
def pairsEq : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && pairsEq as bs
  | _, _ => false

/-- **The rows are the sections'.** The kernel makes the labels' numbers here, and nowhere else for a section. -/
def rowsOk : List (FlatSec Instr ConstExpr) → List Row → Bool
  | [], [] => true
  | s :: ss, r :: rs =>
    Nat.beq s.vaddr r.va && Nat.beq s.byteLen r.len &&
      (match headKey s, r.head with
        | some a, some b => Nat.beq a b
        | none, none => true
        | _, _ => false) &&
      pairsEq (labelsFrom s.prog s.dirSizes s.vaddr) r.labels && rowsOk ss rs
  | _, _ => false

def labelRows (rows : List Row) : List (Nat × Nat) := rows.flatMap (·.labels)

def headRows (rows : List Row) : List (Nat × Nat) := rows.filterMap fun r ↦ r.head.map (·, r.len)

/-- The key is in the tree. -/
def KTree.has (T : KTree) (k : Option Nat) : Bool :=
  match k with
  | some k => (T.get k).isSome
  | none => false

/-- The tree has the keys `ks`, and no other. -/
def keysOk (T : KTree) (ks : List Nat) : Bool :=
  ks.all (fun k ↦ (T.get k).isSome) && T.entries.all fun e ↦ ks.any (Nat.beq e.1)

/-- The sections that are not empty and that no key of `O` begins. -/
def freeRows (O : KTree) (rows : List Row) : List (Nat × Nat) :=
  rows.filterMap fun r ↦ bif !O.has r.head && Nat.blt 0 r.len then some (r.va, r.va + r.len) else none

/-- The sections that a key of `U` begins. -/
def tlsRows (U : KTree) (rows : List Row) : List (Nat × Nat) :=
  rows.filterMap fun r ↦ bif U.has r.head then some (r.va, r.va + r.len) else none

/-- `covered`, in the intervals of a tree. -/
def coveredT (F : KTree) : Nat → Nat → Nat → Bool
  | 0, lo, hi => Nat.ble hi lo
  | f + 1, lo, hi => Nat.ble hi lo ||
    match F.floor lo with
    | some e => coveredT F f e.2 hi
    | none => false

/-- The address of `l`. -/
def KTree.addr (T : KTree) (l : Label) : Option Nat := (T.get (labelKey l)).map (·.2)

def coverT (T F : KTree) (r : Rg) : Bool :=
  match T.addr r.1 with
  | some a => Nat.blt 0 r.2.2 && coveredT F r.2.2 (a + r.2.1) (a + r.2.1 + r.2.2)
  | none => false

def spanT (H : KTree) (r : Rg) : Bool :=
  match H.addr r.1 with
  | some n => Nat.ble (r.2.1 + r.2.2) n
  | none => false

/-! The other tests, with the look-up `adr` in the place of the list. -/

def coverA (adr : Label → Option Nat) (free : List (Nat × Nat)) (r : Rg) : Bool :=
  match adr r.1 with
  | some a => Nat.blt 0 r.2.2 && covered free r.2.2 (a + r.2.1) (a + r.2.1 + r.2.2)
  | none => false

def alignA (adr : Label → Option Nat) (a : Label × Nat) : Bool :=
  match adr a.1 with
  | some v => Nat.blt v (2 ^ 64) && Nat.beq (v % a.2) 0
  | none => false

def posA (adr : Label → Option Nat) (l : Label) : Bool :=
  match adr l with
  | some a => Nat.blt 0 a && Nat.blt a (2 ^ 64)
  | none => false

def endA (adr : Label → Option Nat) (p : Label × Nat) : Bool :=
  match adr p.1 with
  | some a => Nat.blt (a + p.2) (2 ^ 64)
  | none => false

def apartA (adr : Label → Option Nat) (p p' : Label × Nat) : Bool :=
  match adr p.1, adr p'.1 with
  | some a, some b => Nat.blt a (2 ^ 64) && Nat.blt b (2 ^ 64) && (Nat.ble (a + p.2) b || Nat.ble (b + p'.2) a)
  | _, _ => false

def secA (adr : Label → Option Nat) (rows : List Row) (p : Label × Nat) : Bool :=
  match adr p.1 with
  | some a => Nat.blt a (2 ^ 64) && rows.any fun r ↦ Nat.beq r.va a && Nat.ble p.2 r.len
  | none => false

def groupA (adr : Label → Option Nat) (g : List (Label × List UInt8) × List (Label × Nat)) : Bool :=
  ((groupRg g).all fun r ↦ (adr r.1).isSome) && decide (GroupNum (fun l ↦ (adr l).getD 0) g)

/-- **The trees stand for the lists of the rows**: `T` the labels, `H` the labels that begin a section, `O` the keys of
the objects with a section of their own, `U` those of the `tls_index`es, `F` the free sections. -/
def treesOk (T H O U F : KTree) (rows : List Row) (I : Image) : Bool :=
  isTab T (labelRows rows) && isTab H (headRows rows) && keysOk O (rgKeys (otherRg I)) && keysOk U (rgKeys (tlsRg I)) &&
    isTab F (freeRows O rows)

/-- The tests that are few. -/
def smallFast (T H U : KTree) (rows : List Row) (I J : Image) : Bool :=
  let adr := T.addr
  (ownRg I).all (spanT H) && (tlsRg I).all (coverA adr (tlsRows U rows)) &&
    I.statics.all (fun s ↦ Nat.blt 0 s.2) && I.aligns.all (alignA adr) && J.aligns.all (alignA adr) &&
    (buildNames.all fun p ↦ threadNames.all (apartA adr p)) &&
    [hrkPathError, dlogTableLabel, gPowTablesLabel].all (posA adr) && alignA adr (dlogTableLabel, 8) &&
    [(claimOnceVtableLabel, vtableCallMut + 8), (gPowInitVtableLabel, 40)].all (endA adr) &&
    [inPrefixLabel, keccakHeadLabel].all (posA adr) &&
    [(inPrefixLabel, 0), (keccakHeadLabel, 288), (strWriteVtLabel, 32)].all (secA adr rows)

end

public section

variable {secs : List (FlatSec Instr ConstExpr)} {rows : List Row} {T H O U F : KTree} {I J : Image}

private theorem eq_of_pairsEq : ∀ {as bs : List (Nat × Nat)}, pairsEq as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (_, _) :: as, (_, _) :: bs, h => by
    simp only [pairsEq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [eq_of_pairsEq h]

theorem rows_of_ok : ∀ {ss : List (FlatSec Instr ConstExpr)} {rs : List Row}, rowsOk ss rs = true → ss.map rowOf = rs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | s :: ss, ⟨va, len, head, labels⟩ :: rs, h => by
    simp only [rowsOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h3 : headKey s = head := by
      revert h3
      cases headKey s <;> cases head <;> intro h3
      · rfl
      · cases h3
      · cases h3
      · exact congrArg some (Nat.eq_of_beq_eq_true h3)
    rw [List.map_cons, rows_of_ok h5, rowOf, eq_of_pairsEq h4, h1, h2, h3]

/-- The rows in two parts. -/
theorem rows_append {a b : List (FlatSec Instr ConstExpr)} {ra rb : List Row} (ha : a.map rowOf = ra)
    (hb : b.map rowOf = rb) : (a ++ b).map rowOf = ra ++ rb := by rw [List.map_append, ha, hb]

private theorem labelRows_eq : labelRows (secs.map rowOf) = labelTab secs := by
  unfold labelRows labelTab
  rw [List.flatMap_map]
  rfl

private theorem headRows_eq : headRows (secs.map rowOf) = headTab secs := by
  unfold headRows headTab
  rw [List.filterMap_map]
  rfl

private theorem has_eq {ks : List Nat} (h : keysOk O ks = true) (s : FlatSec Instr ConstExpr) :
    O.has (headKey s) = startsIn ks s := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  unfold KTree.has startsIn
  cases headKey s with
  | none => rfl
  | some k =>
    refine Bool.eq_iff_iff.mpr ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      exact List.all_eq_true.mp h2 _ (KTree.get_mem hv)
    · obtain ⟨k', hk', e⟩ := List.any_eq_true.mp hk
      rw [Nat.eq_of_beq_eq_true e]
      exact List.all_eq_true.mp h1 k' hk'

private theorem freeRows_sub {ks : List Nat} (h : keysOk O ks = true) :
    freeRows O (secs.map rowOf) ⊆ pickTab (fun s ↦ !startsIn ks s) secs := by
  intro e he
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  refine List.mem_filterMap.mpr ⟨s, hs, ?_⟩
  rw [show (rowOf s).head = headKey s from rfl, has_eq h] at he
  cases hc : !startsIn ks s with
  | false => rw [hc] at he; cases he
  | true =>
    rw [hc, Bool.true_and] at he
    cases hn : Nat.blt 0 (rowOf s).len with
    | false => rw [hn] at he; cases he
    | true =>
      rw [hn] at he
      change (bif !startsIn ks s then _ else _) = _
      rw [hc]
      exact he

private theorem tlsRows_eq {ks : List Nat} (h : keysOk U ks = true) :
    tlsRows U (secs.map rowOf) = pickTab (startsIn ks) secs := by
  unfold tlsRows pickTab
  rw [List.filterMap_map]
  refine congrArg (fun f ↦ List.filterMap f secs) (funext fun s ↦ ?_)
  change (bif U.has (headKey s) then _ else _) = _
  rw [has_eq h]
  rfl

private theorem addr_eq (h : isTab T (labelTab secs) = true) : T.addr = addrIn (labelTab secs) :=
  funext fun l ↦ (isTab_find h (labelKey l)).symm

/-- Bytes that are each in an interval are covered. -/
private theorem covered_of_bytes {free : List (Nat × Nat)} : ∀ {f lo hi : Nat}, hi - lo ≤ f →
    (∀ x, lo ≤ x → x < hi → ∃ e ∈ free, e.1 ≤ x ∧ x < e.2) → covered free f lo hi = true
  | 0, lo, hi, hf, _ => Nat.ble_eq.mpr (by omega)
  | f + 1, lo, hi, hf, h => by
    unfold covered
    by_cases hle : hi ≤ lo
    · rw [Nat.ble_eq.mpr hle]
      rfl
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      split
      · next e he =>
        have hp := List.find?_some he
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hp
        exact covered_of_bytes (by omega) fun x h1 h2 ↦ h x (by omega) h2
      · next he =>
        obtain ⟨e, hm, h1, h2⟩ := h lo (Nat.le_refl _) (by omega)
        refine absurd ?_ (List.find?_eq_none.mp he e hm)
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
        exact ⟨h1, h2⟩

private theorem bytes_of_coveredT {free : List (Nat × Nat)} (hF : ∀ x ∈ F.entries, (x.1, x.2.2) ∈ free) :
    ∀ {f lo hi : Nat}, coveredT F f lo hi = true → ∀ x, lo ≤ x → x < hi → ∃ e ∈ free, e.1 ≤ x ∧ x < e.2
  | 0, lo, hi, h, x, h1, h2 => absurd (Nat.ble_eq.mp h) (by omega)
  | f + 1, lo, hi, h, x, h1, h2 => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd (Nat.ble_eq.mp h) (by omega)
    · split at h
      · next e he =>
        obtain ⟨g1, g2, i, hi⟩ := KTree.floor_mem he
        by_cases hx : x < e.2
        · exact ⟨_, hF _ hi, Nat.le_trans g1 h1, hx⟩
        · exact bytes_of_coveredT hF h x (by omega) h2
      · cases h

private theorem cover_of_fast {free : List (Nat × Nat)} (hT : isTab T (labelTab secs) = true)
    (hF : ∀ x ∈ F.entries, (x.1, x.2.2) ∈ free) {r : Rg} (h : coverT T F r = true) :
    coverOk (labelTab secs) free r = true := by
  unfold coverT at h
  unfold coverOk
  rw [addr_eq hT] at h
  revert h
  cases addrIn (labelTab secs) r.1 with
  | none => exact id
  | some a =>
    intro h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨h1, covered_of_bytes (f := r.2.2) (lo := a + r.2.1) (hi := a + r.2.1 + r.2.2) (by omega)
      (bytes_of_coveredT hF h2)⟩

private theorem span_of_fast (hH : isTab H (headTab secs) = true) {r : Rg} (h : spanT H r = true) :
    spanOk (headTab secs) r = true := by
  unfold spanT KTree.addr at h
  cases e : H.get (labelKey r.1) with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    exact List.any_eq_true.mpr ⟨_, isTab_entry hH (KTree.get_mem e), Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _, h⟩⟩

/-- **`linkedOk` from the trees.** The read-only objects and the groups can be done in parts. -/
theorem linkedOk_of_fast (hr : secs.map rowOf = rows) (ht : treesOk T H O U F rows I = true)
    (hI : (roRg I).all (coverT T F) = true) (hJ : (roRg J).all (coverT T F) = true)
    (hg : I.groups.all (groupA T.addr) = true) (hs : smallFast T H U rows I J = true) : linkedOk secs I J = true := by
  subst hr
  simp only [treesOk, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hT, hH⟩, hO⟩, hU⟩, hF⟩ := ht
  rw [labelRows_eq] at hT
  rw [headRows_eq] at hH
  have hF := fun x hx ↦ freeRows_sub (secs := secs) hO (isTab_entry hF (x := x) hx)
  have hrow : ∀ p : Label × Nat, secA (addrIn (labelTab secs)) (secs.map rowOf) p = secOk (labelTab secs) secs p :=
    fun p ↦ by
      unfold secA secOk
      cases addrIn (labelTab secs) p.1 with
      | none => rfl
      | some a => simp only [List.any_map]; rfl
  simp only [smallFast, Bool.and_eq_true, addr_eq hT, tlsRows_eq hU] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩ := hs
  rw [addr_eq hT] at hg
  rw [show secA (addrIn (labelTab secs)) (secs.map rowOf) = secOk (labelTab secs) secs from funext hrow] at s11
  have c1 := List.all_eq_true.mpr fun r hr ↦ cover_of_fast hT hF (List.all_eq_true.mp hI r hr)
  have c2 := List.all_eq_true.mpr fun r hr ↦ cover_of_fast hT hF (List.all_eq_true.mp hJ r hr)
  have c3 := List.all_eq_true.mpr fun r hr ↦ span_of_fast hH (List.all_eq_true.mp s1 r hr)
  simp only [linkedOk, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, s2⟩, s3⟩, s4⟩, s5⟩, hg⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩

/-- **`proverLayoutOk` from the trees**, for a specification that has the functions. -/
theorem proverLayoutOk_of_fast {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
    (hc : proverCodeOk spec X = true) (h : linkedOk (dataSecs spec lay X) proveImageAll
      ProverX64V3Clmul.Execute.ExecOnce.execOnly = true) : proverLayoutOk spec lay X = true :=
  Bool.and_eq_true_iff.mpr ⟨hc, h⟩

end

#guard_axioms linkedOk_of_fast

end ProverAsm.Runtime.X64
