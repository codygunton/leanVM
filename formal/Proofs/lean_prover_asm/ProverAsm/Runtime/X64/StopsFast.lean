module

public import ProverAsm.Runtime.X64.LoadedStops
public import ProverAsm.Runtime.X64.LabelTable
import all ProverAsm.Runtime.X64.KeyName
import all ProverAsm.Runtime.X64.LayoutShards
import ProverAsm.Heavy

/-!
# `stopsApart` by search trees

`stopsApart` compares each label of a layout with each stop entry. Here the layout is certified by parts (`LayoutShards`), `A` is its tree of labels, and
`B` is a small tree from an address to the number of the stop entry there:

- `stopsK`: each stop entry has an address and `B` gives the entry back, or it is imported;
- `aloneK B`, on each entry of `A`: if `B` has the label's address, the label is that stop entry. `KTree.all_node` cuts this walk into subtrees.

**`stopsApart_of_parts`**: these two give `stopsApart`. No separate assumption that `B` is correct is needed for this implication.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

@[expose] public section

/-- The test `p` of each key and its value. -/
def KTree.all (p : Nat → Nat → Bool) : KTree → Bool
  | .tip => true
  | .node k _ a l r => p k a && l.all p && r.all p

/-- The label `k` at `a` is the stop entry that `B` has at `a`, if any. -/
def aloneK (B : KTree) (k a : Nat) : Bool :=
  match B.get a with
  | some s => Nat.beq s.2 k
  | none => true

/-- Each number of `ks` is an ASCII name with an address, where `B` has it, or the name of one of `imp`. -/
def stopsKIn (imp : List Label) (adr : Nat → Option Nat) (B : KTree) (ks : List Nat) : Bool :=
  ks.all fun k ↦ okS k && match adr k with
    | some a => (match B.get a with
      | some s => Nat.beq s.2 k
      | none => false)
    | none => imp.contains (strK k)

/-- `stopsKIn` for the stop entries: the imported ones need no address. -/
def stopsK (adr : Nat → Option Nat) (B : KTree) (ks : List Nat) : Bool := stopsKIn importedStops adr B ks

end

public section

theorem KTree.all_mem {p : Nat → Nat → Bool} : ∀ {T : KTree}, T.all p = true → ∀ x ∈ T.entries, p x.1 x.2.2 = true
  | .tip, _, _, hx => by cases hx
  | .node k i a l r, h, x, hx => by
    obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hx with hx | hx
    · exact all_mem h2 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact all_mem h3 x hx

/-- The walk in pieces: one for each subtree. -/
theorem KTree.all_node {p : Nat → Nat → Bool} {k i a : Nat} {l r : KTree} (h : p k a = true) (hl : l.all p = true) (hr : r.all p = true) :
    (KTree.node k i a l r).all p = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h, hl⟩, hr⟩

variable {S A B : KTree} {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {i j n : Nat}

/-- **`apartIn` of a certified layout**, from its tree of labels `A` and a tree `B` of the labels `ls` by their addresses. `ks`: the numbers of the labels `ls`. -/
theorem apartIn_of_parts (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) {adr : Nat → Option Nat}
    (ha : ∀ l, layoutAddr (specOf fs ts) (layOf fs ts) X l = adr (labelKey l)) {ls imp : List Label} {ks : List Nat} (hs : ls = ks.map strK)
    (h1 : stopsKIn imp adr B ks = true) (h2 : A.all (aloneK B) = true) :
    apartOf ls imp (specOf fs ts) (layOf fs ts) X = true := by
  have sub : labelTab (dataSecs (specOf fs ts) (layOf fs ts) X) ⊆ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X) := fun x hx ↦ by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨s, dataSecs_sub hs, labelsFrom_sub _ _ _ hx⟩
  have alone : ∀ x ∈ codeTab ((layOf fs ts).rawSectionsExt (specOf fs ts) X), aloneK B x.1 x.2 = true := fun x hx ↦ by
    rw [raw_eq] at hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    exact KTree.all_mem h2 _ (KTree.get_mem (passOk_get h.labels m hm))
  unfold apartOf apartIn
  rw [hs, List.all_map, List.all_eq_true]
  intro k hk
  obtain ⟨o, t⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 k hk)
  simp only [Function.comp_apply]
  rw [ha, key_strK o]
  cases e : adr k with
  | none =>
    rw [e] at t
    exact t
  | some a =>
    rw [e] at t
    dsimp only at t ⊢
    refine List.all_eq_true.mpr fun x hx ↦ ?_
    have q := alone x ((List.mem_append.mp hx).elim (sub ·) id)
    show (!Nat.beq x.2 a || Nat.beq x.1 k) = true
    cases hb : Nat.beq x.2 a with
    | false => rfl
    | true =>
      rw [Nat.eq_of_beq_eq_true hb] at q
      unfold aloneK at q
      cases f : B.get a with
      | none =>
        rw [f] at t
        exact absurd t Bool.false_ne_true
      | some s =>
        rw [f] at t q
        have u : x.1 = k := (Nat.eq_of_beq_eq_true q).symm.trans (Nat.eq_of_beq_eq_true t)
        exact (congrArg (Nat.beq · k) u).trans (Nat.beq_refl k)

/-- **`stopsApart` of a certified layout**, from its tree of labels `A` and a tree `B` of the stop entries by their addresses. `ks`: the numbers of the stop entries. -/
theorem stopsApart_of_parts (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) {adr : Nat → Option Nat}
    (ha : ∀ l, layoutAddr (specOf fs ts) (layOf fs ts) X l = adr (labelKey l)) {ks : List Nat} (hs : stopEntries = ks.map strK)
    (h1 : stopsK adr B ks = true) (h2 : A.all (aloneK B) = true) : stopsApart (specOf fs ts) (layOf fs ts) X = true :=
  apartIn_of_parts h ha hs h1 h2

/-- **`endsApart` of a certified layout**: the same walk `h2` over the labels, with `B` having the three functions of `poolEnds` by their
addresses, each with an address (`ks`: their numbers). -/
theorem endsApart_of_parts (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) {adr : Nat → Option Nat}
    (ha : ∀ l, layoutAddr (specOf fs ts) (layOf fs ts) X l = adr (labelKey l)) {ks : List Nat} (hs : poolEnds = ks.map strK)
    (h1 : stopsKIn [] adr B ks = true) (h2 : A.all (aloneK B) = true) : endsApart (specOf fs ts) (layOf fs ts) X = true :=
  apartIn_of_parts h ha hs h1 h2

end

#guard_axioms apartIn_of_parts
#guard_axioms stopsApart_of_parts
#guard_axioms endsApart_of_parts

end ProverAsm.Runtime.X64
