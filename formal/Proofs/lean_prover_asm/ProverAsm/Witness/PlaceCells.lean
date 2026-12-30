module

public import ProverAsm.Witness.PlaceHost
import ProverAsm.Heavy

/-!
# Labels with small addresses in front of the functions

A host needs an address for each GOT slot and for each thread-local's offset (`@DTPOFF`). Such a label has no code. It
is a `Fn` of its own, a cell: the label and its bytes. The cells come first, so their addresses are small numbers that
do not depend on the functions.

- `starts`: the address of each cell of a list, from the sizes of the cells before it.
- `place_cell`: on the host of the cells and any functions after them, each cell's label is at that address.
-/

namespace ProverAsm.Witness.PlaceCells

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost

@[expose] public section

/-- The function starts with its own symbol's label. -/
def isCell (f : Fn) : Bool :=
  match f.code with
  | .label l :: _ => l == f.sym
  | _ => false

theorem cell_head {f : Fn} (h : isCell f = true) : f.code[0]? = some (.label f.sym) := by
  unfold isCell at h
  split at h
  · rename_i l t hc
    have e : l = f.sym := beq_iff_eq.mp h
    subst e
    exact (congrArg (·[0]?) hc).trans rfl
  · exact absurd h (by decide)

/-- The symbols of a list of functions with their addresses, the first at `a`. -/
def starts : Nat → List Fn → List (Label × Nat)
  | _, [] => []
  | a, f :: fs => (f.sym, a) :: starts (a + bytes f.code) fs

theorem starts_split : ∀ {a : Nat} {fs : List Fn} {l : Label} {k : Nat}, (l, k) ∈ starts a fs →
    ∃ as f bs, fs = as ++ f :: bs ∧ l = f.sym ∧ k = a + bytes (joined as)
  | _, [], _, _, h => absurd h List.not_mem_nil
  | a, f :: fs, l, k, h => by
    rcases List.mem_cons.mp h with e | h
    · exact ⟨[], f, fs, rfl, congrArg Prod.fst e, congrArg Prod.snd e⟩
    · obtain ⟨as, g, bs, h1, h2, h3⟩ := starts_split h
      refine ⟨f :: as, g, bs, congrArg (f :: ·) h1, h2, ?_⟩
      rw [h3, joined_cons, bytes_append, Nat.add_assoc]

variable {fs : List Fn} {L : List Label}

/-- `place_label` for a list that is known to split. -/
theorem place_at {as bs : List Fn} {f : Fn} (hs : fs = as ++ f :: bs) (hb : bytes (joined fs) ≤ dataAt)
    (hc : L.length ≤ 2 ^ 20) (ho : (fs.flatMap (·.own)).Nodup) (hd : ∀ l ∈ L, ownOf l ∉ fs.flatMap (·.own))
    {l : Label} {j : Nat} (hj : f.code[j]? = some (.label l)) :
    @addrOf (@instLabelsOfHost (placeHost fs L hb hc)) l =
      BitVec.ofNat 64 (bytes (joined as) + bytes (f.code.take j)) := by
  subst hs
  exact place_label hb hc ho hd hj

/-- **Each cell's label is at its address** on the host of the cells and the functions `rest`. -/
theorem place_cell {cells rest : List Fn} (hb : bytes (joined (cells ++ rest)) ≤ dataAt) (hc : L.length ≤ 2 ^ 20)
    (ho : ((cells ++ rest).flatMap (·.own)).Nodup) (hd : ∀ l ∈ L, ownOf l ∉ (cells ++ rest).flatMap (·.own))
    (hcell : cells.all isCell = true) {l : Label} {k : Nat} (h : (l, k) ∈ starts 0 cells) :
    @addrOf (@instLabelsOfHost (placeHost (cells ++ rest) L hb hc)) l = BitVec.ofNat 64 k := by
  obtain ⟨as, f, bs, h1, h2, h3⟩ := starts_split h
  have hf : isCell f = true :=
    List.all_eq_true.mp hcell f (by rw [h1]; exact List.mem_append_right as List.mem_cons_self)
  have e : cells ++ rest = as ++ f :: (bs ++ rest) := by rw [h1, List.append_assoc, List.cons_append]
  rw [h2, h3, Nat.zero_add]
  exact place_at e hb hc ho hd (cell_head hf)

/-- The address of the label `l` in a list of addresses, `0` if it has none. -/
def startOf (A : List (Label × Nat)) (l : Label) : Nat :=
  match A.find? fun c ↦ c.1 == l with
  | some c => c.2
  | none => 0

end

#guard_axioms place_cell

end ProverAsm.Witness.PlaceCells
