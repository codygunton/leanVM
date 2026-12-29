module

public import ProverAsm.Model.Segments.Stale.Twin
import ProverAsm.Heavy

/-!
# A memory without its stale links

`cut m` is `m` with each stale link turned to a link of the cell to itself, and no unwritten read. It has `m`'s cells and live links (`sim_cut`: the stale links of `m` are all that
is lost), and it is related to a memory of the statement (`exists_spec`), whose link classes are the components of the live links. So what is proved of the segments from a memory
that the statement's run tracks holds from `cut m`, for each `m` that the serial walk reaches.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Mem Cell CellState Run MemRel StRelG sstate)

@[expose] public section

/-- `m` without its stale links and unwritten reads. -/
def cut {T : Type} (m : Mem T) : Mem T :=
  { m with
    links := fun x ↦ if (m.cells x).state = .written then [] else (m.links x).map fun y ↦ if (m.cells y).state = .written then x else y
    unwrittenReads := #[] }

end

public section

variable {T : Type} {m : Mem T}

theorem mem_cut {x y : Nat} : y ∈ (cut m).links x ↔ ¬ Wr m x ∧ ((¬ Wr m y ∧ y ∈ m.links x) ∨ (y = x ∧ ∃ z ∈ m.links x, Wr m z)) := by
  unfold cut Wr
  dsimp only
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [List.mem_map, h, not_false_eq_true, true_and]
    constructor
    · rintro ⟨z, hz, he⟩
      split at he
      · rename_i hw; exact .inr ⟨he.symm, z, hz, hw⟩
      · rename_i hw; subst he; exact .inl ⟨hw, hz⟩
    · rintro (⟨hw, hy⟩ | ⟨rfl, z, hz, hw⟩)
      · exact ⟨y, hy, by simp [hw]⟩
      · exact ⟨z, hz, by simp [hw]⟩

theorem cut_dead {x : Nat} (h : Wr m x) : (cut m).links x = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ hy ↦ (mem_cut.1 hy).1 h

theorem cut_no_ob (x : Nat) (w : E) : ¬ Ob (cut m) x w := by
  rintro ⟨hx, y, hy, hw, -⟩
  have hw' : Wr m y := hw
  rcases (mem_cut.1 hy).2 with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact h hw'
  · exact hx hw

theorem good_cut (h : Good m) : Good (cut m) := by
  have hne : ∀ {x y}, y ∈ (cut m).links x → (m.cells x).state ≠ .unwritten := fun {x y} hy ↦ by
    rcases (mem_cut.1 hy).2 with ⟨-, h1⟩ | ⟨-, z, h1, -⟩
    · exact h.linked x y h1
    · exact h.linked x z h1
  refine ⟨⟨h.ok.1, h.ok.2.1, fun x hx ↦ ?_⟩, fun x y hy ↦ hne hy, fun x y hy ↦ ?_, fun x y hy hxy ↦ ?_, h.blank, h.cover⟩
  · have hx' : (m.cells x).state = .linked := hx
    obtain ⟨z, hz⟩ := h.ok.2.2 x hx'
    have hw : ¬ Wr m x := fun hw ↦ by unfold Wr at hw; rw [hx'] at hw; cases hw
    by_cases hzw : Wr m z
    · exact ⟨x, mem_cut.2 ⟨hw, .inr ⟨rfl, z, hz, hzw⟩⟩⟩
    · exact ⟨z, mem_cut.2 ⟨hw, .inl ⟨hzw, hz⟩⟩⟩
  · show y < m.used
    rcases (mem_cut.1 hy).2 with ⟨-, h1⟩ | ⟨rfl, -⟩
    · exact h.below x y h1
    · by_contra hn
      exact hne hy (by rw [h.ok.1 y (Nat.le_of_not_lt hn)]; rfl)
  · obtain ⟨hx, h0⟩ := mem_cut.1 hxy
    rcases h0 with ⟨h1, h2⟩ | ⟨rfl, -⟩
    · exact mem_cut.2 ⟨h1, .inl ⟨hx, h.sym x y h1 h2⟩⟩
    · exact hxy

/-- **`m` against its cut**: the same but for `m`'s stale links and unwritten reads. -/
theorem sim_cut {m : Mem GPow} (h : Good m) (hg : m.g.Inv) : Sim (Ob m) m.unwrittenReads m (cut m) where
  cells := rfl
  used := rfl
  counts := rfl
  live x y := by
    unfold Live
    rw [mem_cut]
    exact ⟨fun ⟨a, b, d, e⟩ ↦ ⟨a, b, d, a, .inl ⟨b, e⟩⟩, fun ⟨a, b, d, _, e⟩ ↦ ⟨a, b, d, e.elim (·.2) fun h ↦ absurd h.1.symm d⟩⟩
  goodM := h
  goodN := good_cut h
  obN _ _ hx := .inr hx
  obM x w hx := absurd hx (cut_no_ob x w)
  reads := by show m.unwrittenReads = m.unwrittenReads ++ #[]; rw [Array.append_empty]
  tableM := hg
  tableN := hg

/-! ## The statement's memory -/

section Spec

variable (m)

/-- The cells that links reach from `x`. -/
private def Rch (x y : Nat) : Prop := Relation.ReflTransGen (fun a b ↦ b ∈ m.links a) x y

/-- The least cell of `x`'s component. -/
private noncomputable def rep (x : Nat) : Nat := sInf {y | Rch m x y}

private noncomputable def cellOf (x : Nat) : Exec.Cell :=
  match (m.cells x).state with
  | .written => .lit (m.cells x).word
  | .linked => .cls (rep m x)
  | .unwritten => .free

open Classical in
/-- The statement's memory: a class for each component of the links. -/
private noncomputable def specMem : Exec.Mem :=
  ⟨Array.ofFn (n := m.used) fun i ↦ cellOf m i, Array.replicate m.used none,
    Array.ofFn (n := m.used) fun k ↦ ((List.range m.used).filter fun x ↦ decide ((m.cells x).state = .linked ∧ rep m x = k)).toArray, #[], m.used⟩

variable {m}

private theorem rep_rch (x : Nat) : Rch m x (rep m x) := Nat.sInf_mem (s := {y | Rch m x y}) ⟨x, .refl⟩

private theorem rep_le (x : Nat) : rep m x ≤ x := Nat.sInf_le (show Rch m x x from .refl)

private theorem cellD_eq (hc : m.Clean) (x : Nat) : (specMem m).cellD x = cellOf m x := by
  unfold Exec.Mem.cellD specMem
  dsimp only
  by_cases hx : x < m.used
  · rw [Array.getElem?_eq_getElem (by simpa using hx)]
    simp
  · rw [Array.getElem?_eq_none (by simpa using hx)]
    unfold cellOf
    rw [hc x (Nat.le_of_not_lt hx)]
    rfl

private theorem clsOf_eq (hc : m.Clean) {x k : Nat} : (specMem m).clsOf x = some k ↔ (m.cells x).state = .linked ∧ rep m x = k := by
  rw [Exec.Mem.clsOf_eq_some, cellD_eq hc]
  unfold cellOf
  cases (m.cells x).state <;> simp

private theorem vals_none (k : Nat) : ((specMem m).vals[k]?).join = none := by
  show ((Array.replicate m.used (none : Option E))[k]?).join = none
  rw [Array.getElem?_replicate]
  split <;> rfl

private theorem get_eq (hc : m.Clean) (x : Nat) : (specMem m).get x = if (m.cells x).state = .written then some (m.cells x).word else none := by
  rw [ProverAsm.SpecMem.get_eq, cellD_eq hc]
  unfold cellOf
  cases h : (m.cells x).state
  · simp
  · simpa using vals_none _
  · simp

/-- **A memory without stale links is one of the statement's.** -/
theorem exists_spec (h : Good m) (hob : ∀ x w, ¬ Ob m x w) (hdead : ∀ x, Wr m x → m.links x = []) (hr : m.unwrittenReads = #[]) : ∃ σ, MemRel m σ := by
  have hc := h.ok.1
  have hlk : ∀ {x y}, y ∈ m.links x → (m.cells x).state = .linked ∧ ¬ Wr m x ∧ ¬ Wr m y := fun {x y} hy ↦ by
    have hx : ¬ Wr m x := fun hw ↦ by rw [hdead x hw] at hy; cases hy
    exact ⟨linked_of h.within hy hx, hx, fun hw ↦ hob x _ ⟨hx, y, hy, hw, rfl⟩⟩
  have hs1 : ∀ {x y}, y ∈ m.links x → x ∈ m.links y := fun hy ↦ h.sym _ _ (hlk hy).2.2 hy
  have hsym : ∀ {x y}, Rch m x y → Rch m y x := fun hxy ↦ by
    induction hxy with
    | refl => exact .refl
    | tail _ hab ih => exact ih.head (hs1 hab)
  have hrep : ∀ {x y}, Rch m x y → rep m x = rep m y := fun {x y} hxy ↦
    congrArg sInf (Set.ext fun z ↦ ⟨fun hz ↦ (hsym hxy).trans hz, fun hz ↦ hxy.trans hz⟩)
  have hlt : ∀ {x}, (m.cells x).state = .linked → x < m.used := fun hx ↦ hc.linked_lt hx
  refine ⟨specMem m, rfl, h.cover, ⟨by simp [specMem], fun c k hk ↦ ?_, fun k c hk ↦ ?_⟩, fun c ↦ ?_, fun c ↦ ?_, fun c hcu ↦ ?_, fun x y hy ↦ ?_, fun x y k hx hy _ ↦ ?_, hr⟩
  · obtain ⟨h1, rfl⟩ := (clsOf_eq hc).1 hk
    have h2 : rep m c < m.used := (rep_le c).trans_lt (hlt h1)
    refine ⟨by simpa [specMem] using h2, ?_⟩
    show c ∈ (Array.ofFn (n := m.used) _)[rep m c]?.getD #[]
    rw [Array.getElem?_eq_getElem (by simpa using h2)]
    simpa using ⟨hlt h1, h1⟩
  · change c ∈ (Array.ofFn (n := m.used) _)[k]?.getD #[] at hk
    by_cases hku : k < m.used
    · rw [Array.getElem?_eq_getElem (by simpa using hku)] at hk
      simp at hk
      exact (clsOf_eq hc).2 hk.2
    · rw [Array.getElem?_eq_none (by simpa using hku)] at hk
      simp at hk
  · unfold sstate
    rw [get_eq hc]
    cases hs : (m.cells c).state
    · have : (specMem m).clsOf c = none := Option.eq_none_iff_forall_ne_some.2 fun k hk ↦ by
        have := ((clsOf_eq hc).1 hk).1; rw [hs] at this; cases this
      simp [this]
    · rw [(clsOf_eq hc).2 ⟨hs, rfl⟩]
      simp
    · simp
  · rw [Exec.Mem.peek_eq, get_eq hc]
    split
    · rfl
    · rename_i hw; exact h.blank c hw
  · have hu : (m.cells c).state = .unwritten := by rw [hc c hcu]; rfl
    refine ⟨by rw [get_eq hc, hu]; rfl, Option.eq_none_iff_forall_ne_some.2 fun k hk ↦ ?_⟩
    have := ((clsOf_eq hc).1 hk).1
    rw [hu] at this
    cases this
  · obtain ⟨h1, -, -⟩ := hlk hy
    obtain ⟨h2, -, -⟩ := hlk (hs1 hy)
    refine ⟨⟨rep m x, (clsOf_eq hc).2 ⟨h1, rfl⟩, vals_none _⟩, ?_⟩
    rw [(clsOf_eq hc).2 ⟨h1, rfl⟩, (clsOf_eq hc).2 ⟨h2, (hrep (.single hy)).symm⟩]
  · obtain ⟨-, h1⟩ := (clsOf_eq hc).1 hx
    obtain ⟨-, h2⟩ := (clsOf_eq hc).1 hy
    have e := rep_rch (m := m) x
    have e' := rep_rch (m := m) y
    rw [h1] at e
    rw [h2] at e'
    exact e.trans (hsym e')

end Spec

/-- **A memory without stale links, with a run in the address space, is a state of the statement's**, over no stream. -/
theorem exists_state {m : Mem GPow} {r : Run} (C : Exec.Ctx) (h : Good m) (hob : ∀ x w, ¬ Ob m x w) (hdead : ∀ x, Wr m x → m.links x = []) (hr : m.unwrittenReads = #[]) (hg : m.g.Inv)
    (hrun : RunOk r) : ∃ σ, StRelG #[] C m r σ := by
  obtain ⟨σ, hσ⟩ := exists_spec h hob hdead hr
  exact ⟨⟨σ, Exec.Dlog.empty, r.pc, r.fp, r.nextFree, ∅, r.steps⟩,
    ⟨hσ, Execute.Dlog.good_empty, rfl, rfl, rfl, rfl, fun _ _ h ↦ by simp at h, hrun.1, hrun.2⟩, hg⟩

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.exists_state
