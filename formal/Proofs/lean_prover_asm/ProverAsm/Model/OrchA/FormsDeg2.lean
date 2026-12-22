module

public import ProverAsm.Model.OrchA.Table
public import ProverAsm.Model.OrchA.BusFollows.Side
import ProverAsm.Heavy

/-!
# The verifier's bus forms have degree two

`BusFormsDeg2`, proved structurally: the forms the bus phase returns are the fold of
`accumulateSide` over the layout's push, pull and count blocks, from the empty forms. Each step adds a
block's form (`blockForm`: the constant `β`, then the block's coordinates at the side's weights) to one
form at a selector, and `addScaled` of forms of degree at most two is of degree at most two
(`deg2_addScaled`). The layout's blocks are `busBlocks`' (`buildLayout`), whose coordinates are the
tables' flushes (checked on the finite table list) and the count columns.

The same shape of proof as lean_vm's `accFold_deg2` (`Complete/BusSide.lean`); lean_prover_asm does
not import lean_vm's end-to-end proof.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction LeanVM.Protocol.Compile ProverAsm.Model.Orch
open LeanVM.Prover.Script (VReturns)
open ProverAsm.Model.OrchA.BusFollows (vstep getD_modify_list accumulateSide_fst)

@[expose] public section

/-- Monomials of degree at most two. -/
abbrev Deg2 (f : Form) : Prop := ∀ t ∈ f.terms, t.1.length ≤ 2

theorem deg2_addTerm : ∀ (terms : List (List Nat × E)) (m : List Nat) (c : E),
    (∀ t ∈ terms, t.1.length ≤ 2) → m.length ≤ 2 → ∀ t ∈ addTerm terms m c, t.1.length ≤ 2
  | [], m, c, _, hm => by simp [addTerm, hm]
  | (m', c') :: rest, m, c, h, hm => by
    unfold addTerm
    split_ifs
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact h (m', c') List.mem_cons_self
      · exact h t (by simp [ht])
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact h _ (by simp)
      · exact deg2_addTerm rest m c (fun t' ht' ↦ h t' (by simp [ht'])) hm t ht

theorem deg2_foldl_addTerm (w : E) : ∀ (ts acc : List (List Nat × E)),
    (∀ t ∈ acc, t.1.length ≤ 2) → (∀ t ∈ ts, t.1.length ≤ 2) →
      ∀ t ∈ ts.foldl (fun acc t ↦ addTerm acc t.1 (w * t.2)) acc, t.1.length ≤ 2
  | [], _, hacc, _ => hacc
  | t :: ts, acc, hacc, hts => by
    rw [List.foldl_cons]
    exact deg2_foldl_addTerm w ts _ (deg2_addTerm acc t.1 _ hacc (hts t (by simp)))
      fun t' ht' ↦ hts t' (by simp [ht'])

theorem deg2_addScaled {f g : Form} (hf : Deg2 f) (hg : Deg2 g) (w : E) :
    Deg2 (f.addScaled g w) :=
  deg2_foldl_addTerm w g.terms f.terms hf hg

/-- A block's form has degree at most two when its coordinates do. -/
theorem deg2_blockForm (b : BusBlock) (w : List E) (β : E) (h : ∀ c ∈ b.coordinates, Deg2 c) :
    Deg2 (blockForm b w β) := by
  unfold blockForm
  have : ∀ (l : List (Form × Nat)) (init : Form), Deg2 init → (∀ cs ∈ l, Deg2 cs.1) →
      Deg2 (l.foldl (fun form (cs : Form × Nat) ↦ form.addScaled cs.1 (w.getD cs.2 0)) init) := by
    intro l
    induction l with
    | nil => intro _ h _; exact h
    | cons cs l ih =>
      intro init hi hl
      rw [List.foldl_cons]
      exact ih _ (deg2_addScaled hi (hl cs (by simp)) _) fun cs' h' ↦ hl cs' (by simp [h'])
  exact this _ _ (by simp [Form.const]) fun cs hcs ↦ h cs.1 (List.fst_mem_of_mem_zipIdx hcs)

/-- A list's `modify` holds only entries of the list and images of one of them. -/
theorem mem_modify {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α}
    (h : x ∈ l.modify i f) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  split
  · exact .inr ⟨_, List.getElem_mem _, rfl⟩
  · exact .inl (List.getElem_mem _)

/-- Every form of every row has degree at most two. -/
def RowsDeg2 (V : List (List Form)) : Prop := ∀ t, ∀ g ∈ V.getD t [], Deg2 g

theorem rowsDeg2_vstep (s : Nat) (w : List E) (β : E) {V : List (List Form)} (p : E × BusBlock)
    (hV : RowsDeg2 V) (hb : ∀ c ∈ p.2.coordinates, Deg2 c) : RowsDeg2 (vstep s w β V p) := by
  intro t g hg
  rw [vstep, getD_modify_list] at hg
  split_ifs at hg
  · rcases mem_modify hg with hg | ⟨z, hz, rfl⟩
    · exact hV t g hg
    · exact deg2_addScaled (hV t z hz) (deg2_blockForm p.2 w β hb) _
  · exact hV t g hg

theorem rowsDeg2_foldl (s : Nat) (w : List E) (β : E) :
    ∀ (L : List (E × BusBlock)) (V : List (List Form)), RowsDeg2 V →
      (∀ x ∈ L, ∀ c ∈ x.2.coordinates, Deg2 c) → RowsDeg2 (L.foldl (vstep s w β) V)
  | [], _, h, _ => h
  | x :: L, V, h, hL => by
    rw [List.foldl_cons]
    exact rowsDeg2_foldl s w β L _ (rowsDeg2_vstep s w β x h (hL x (by simp)))
      fun y hy ↦ hL y (by simp [hy])

/-- **A side's accumulation keeps the forms at degree two**, given its blocks' coordinates. -/
theorem rowsDeg2_accumulateSide {V : List (List Form)} (side : Nat) (blocks : List BusBlock)
    (lay : BusLayout) (fps sw : List E) (sβ : E) (point : List E) (tv : E) (hV : RowsDeg2 V)
    (hb : ∀ b ∈ blocks, ∀ c ∈ b.coordinates, Deg2 c) :
    RowsDeg2 (accumulateSide V side blocks lay fps sw sβ point tv).1 := by
  rw [accumulateSide_fst]
  exact rowsDeg2_foldl side sw sβ _ V hV fun x hx ↦ hb x.2 (List.of_mem_zip hx).2

/-- The tables' flushes have coordinates of degree at most two. -/
theorem tables_flush_deg2 :
    (tables.all fun t ↦ (t.flushes.push.all fun cs ↦ cs.all fun f ↦
        f.terms.all fun term ↦ decide (term.1.length ≤ 2)) &&
      (t.flushes.pull.all fun cs ↦ cs.all fun f ↦
        f.terms.all fun term ↦ decide (term.1.length ≤ 2))) = true := by
  heavy_decide

/-- **The layout's blocks have coordinates of degree at most two**: the tables' flushes, and the
count columns. -/
theorem busBlocks_deg2 (heights rows : List Nat) :
    (∀ b ∈ (busBlocks heights rows).1, ∀ c ∈ b.coordinates, Deg2 c) ∧
    (∀ b ∈ (busBlocks heights rows).2.1, ∀ c ∈ b.coordinates, Deg2 c) ∧
    (∀ b ∈ (busBlocks heights rows).2.2, ∀ c ∈ b.coordinates, Deg2 c) := by
  have h := List.all_eq_true.1 tables_flush_deg2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · intro b hb c hc term hterm
    simp only [busBlocks, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨⟨t, h1, n⟩, hmem, cs, hcs, rfl⟩ := hb
    exact (h t (List.of_mem_zip hmem).1).1 cs hcs c hc term hterm
  · intro b hb c hc term hterm
    simp only [busBlocks, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨⟨t, h1, n⟩, hmem, cs, hcs, rfl⟩ := hb
    exact (h t (List.of_mem_zip hmem).1).2 cs hcs c hc term hterm
  · intro b hb c hc term hterm
    simp only [busBlocks, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨⟨t, h1, n⟩, hmem, l, hl, rfl⟩ := hb
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [Form.col, List.mem_singleton] at hterm
    subst hterm
    simp

/-- **The verifier's bus forms have degree two** (`BusFormsDeg2`): the forms the bus phase returns
on the layout of a witness are folds of degree-two block forms. -/
theorem verifyBusBalance_forms_deg2 {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : BusFormsDeg2 W := by
  intro a ha t _ g hg term hterm
  have hB := witness_buildLayout hW
  obtain ⟨-, -, -, hBl, -⟩ := Layout.buildLayout_some hB
  obtain ⟨hp, hq, hc⟩ := busBlocks_deg2 W.layout.tableLogHeights W.rows
  rw [hBl] at hp hq hc
  unfold verifyBusBalance at ha
  obtain ⟨w, -, ha⟩ := vreturns_bind ha
  obtain ⟨beta, -, ha⟩ := vreturns_bind ha
  obtain ⟨⟨root, point, tree⟩, -, ha⟩ := vreturns_bind ha
  obtain ⟨_, -, ha⟩ := vreturns_bind ha
  obtain ⟨mem, -, ha⟩ := vreturns_bind ha
  obtain ⟨_, -, ha⟩ := vreturns_bind ha
  obtain ⟨_, -, ha⟩ := vreturns_bind ha
  obtain ⟨⟨_, _, _⟩, -, ha⟩ := vreturns_bind ha
  have := vreturns_pure ha
  subst this
  have h0 : RowsDeg2 (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) := by
    intro t g hg
    have hr : ∀ r ∈ (tables.map fun _ ↦ ([{}, {}, {}] : List Form)), ∀ g ∈ r, Deg2 g := by
      intro r hr g hg
      obtain ⟨-, -, rfl⟩ := List.mem_map.1 hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp
    rw [List.getD_eq_getElem?_getD] at hg
    cases h : (tables.map fun _ ↦ ([{}, {}, {}] : List Form))[t]? with
    | none =>
      rw [h, Option.getD_none] at hg
      simp at hg
    | some r =>
      rw [h, Option.getD_some] at hg
      exact hr r (List.mem_of_getElem? h) g hg
  -- the framework's layout, fingerprints and tree values do not reach a side's forms
  have key : RowsDeg2 (accumulateSide
      (accumulateSide (accumulateSide (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) 0
        W.layout.push (busLayout [0, W.layout.logMemory, W.layout.logBytecode] W.layout.push) []
        w beta point 0).1 1 W.layout.pull
        (busLayout [0, W.layout.logMemory, W.layout.logBytecode] W.layout.pull) [] w beta point 0).1
      2 W.layout.count (busLayout [] W.layout.count) [] [1] 0 point 0).1 :=
    rowsDeg2_accumulateSide _ _ _ _ _ _ _ _
      (rowsDeg2_accumulateSide _ _ _ _ _ _ _ _
        (rowsDeg2_accumulateSide _ _ _ _ _ _ _ _ h0 hp) hq) hc
  exact key t g hg term hterm

end

end ProverAsm.Model.OrchA
