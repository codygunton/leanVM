module

public import ProverAsm.Model.OrchA.Bus
public import ProverAsm.Model.Bus.Leaves.BalanceBlocks
import Mathlib.Tactic.Ring

/-!
# A table block's form, the Rust's and the verifier's

The verifier adds a table block's form to its owner's (`Form.addScaled`, `blockForm`); the Rust
accumulates the block's coordinates into its owner's `BusForm` (`tableBlockForm`,
`accumulate_form`). Both are linear in the block: at any row `col`, the verifier's form gains
`sel · (β + Σ_i w_i·f_i(col))` (`evaluate_blockStep`), the Rust's `eqHi · (β + Σ_i w_i·f_i(col))`
(`bev_tableBlockForm`), for a block whose forms are shaped and read only their table's columns.
The Rust's form keeps its table's width (`Wd`).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Orch

@[expose] public section

variable (col : Nat → E)

/-! ## Sums -/

theorem foldl_add_eq_sum (l : List E) (a : E) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

theorem sumE_eq (l : List E) : sumE l = l.sum := by
  rw [sumE, foldl_add_eq_sum, zero_add]

/-! ## The verifier's forms -/

/-- A term's value at `col`. -/
def tv (t : List Nat × E) : E := t.1.foldl (fun acc i ↦ acc * col i) t.2

theorem foldl_mul_init (m : List Nat) (a : E) :
    m.foldl (fun acc i ↦ acc * col i) a = a * m.foldl (fun acc i ↦ acc * col i) 1 := by
  induction m generalizing a with
  | nil => simp
  | cons i m ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (1 * col i)]; ring

theorem tv_add (m : List Nat) (a b : E) : tv col (m, a + b) = tv col (m, a) + tv col (m, b) := by
  simp only [tv]
  rw [foldl_mul_init col m (a + b), foldl_mul_init col m a, foldl_mul_init col m b]; ring

theorem tv_mul (m : List Nat) (a b : E) : tv col (m, a * b) = a * tv col (m, b) := by
  simp only [tv]
  rw [foldl_mul_init col m (a * b), foldl_mul_init col m b]; ring

theorem tv_zero (m : List Nat) : tv col (m, 0) = 0 := by
  simp only [tv]; rw [foldl_mul_init, zero_mul]

theorem evaluate_eq (f : Form) : f.evaluate col = (f.terms.map (tv col)).sum := by
  rw [Form.evaluate, sumE_eq]; rfl

theorem sum_addTerm : ∀ (acc : List (List Nat × E)) (m : List Nat) (c : E),
    ((addTerm acc m c).map (tv col)).sum = (acc.map (tv col)).sum + tv col (m, c)
  | [], m, c => by simp [addTerm, zero_add]
  | (m', c') :: rest, m, c => by
    unfold addTerm
    split
    · rename_i h
      subst h
      simp only [List.map_cons, List.sum_cons, tv_add]; ring
    · simp only [List.map_cons, List.sum_cons, sum_addTerm rest m c]; ring

theorem evaluate_addScaled (f g : Form) (w : E) :
    (f.addScaled g w).evaluate col = f.evaluate col + w * g.evaluate col := by
  rw [evaluate_eq, evaluate_eq, evaluate_eq, Form.addScaled]
  dsimp only
  generalize f.terms = acc
  induction g.terms generalizing acc with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, sum_addTerm, List.map_cons, List.sum_cons, tv_mul]; ring

theorem evaluate_const (v : E) : (Form.const v).evaluate col = v := by
  simp [evaluate_eq, Form.const, tv]

theorem evaluate_empty : ({} : Form).evaluate col = 0 := by
  simp [evaluate_eq]

/-- `Σ_i w_i·f_i(col)` over a block's coordinates. -/
def wsum (w : List E) (cs : List Form) : E :=
  (cs.zipIdx.map fun ci ↦ w.getD ci.2 0 * ci.1.evaluate col).sum

/-- **A block's verifier form** at `col`: `β + Σ_i w_i·f_i(col)`. -/
theorem evaluate_blockForm (b : BusBlock) (w : List E) (β : E) :
    (blockForm b w β).evaluate col = β + wsum col w b.coordinates := by
  unfold blockForm wsum
  have : ∀ (l : List (Form × Nat)) (f : Form), (l.foldl (fun form (cs : Form × Nat) ↦
      form.addScaled cs.1 (w.getD cs.2 0)) f).evaluate col =
        f.evaluate col + (l.map fun ci ↦ w.getD ci.2 0 * ci.1.evaluate col).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro f; rw [List.foldl_cons, ih, evaluate_addScaled]; simp; ring
  rw [this, evaluate_const]

/-! ## The Rust's forms -/

/-- A Rust form's value at `col`. -/
def bev (f : Bus.Balance.BusForm) : E := OrchA.busFormEval (OrchA.busFormOf f) col

/-- The Rust form of a table of `width` columns: its coefficients, one per column, and its products
of its columns. -/
def Wd (width : Nat) (f : Bus.Balance.BusForm) : Prop :=
  f.coeffs.size = width ∧ ∀ p ∈ f.prods, p.1 < width ∧ p.2.1 < width

theorem sum_zipIdx_modify (d : E) : ∀ (l : List E) (n i : Nat), i < l.length →
    (((l.modify i (· + d)).zipIdx n).map fun ci ↦ ci.1 * col ci.2).sum =
      ((l.zipIdx n).map fun ci ↦ ci.1 * col ci.2).sum + d * col (n + i)
  | [], _, _, h => absurd h (by simp)
  | x :: l, n, 0, _ => by
    have e : (x :: l).modify 0 (· + d) = (x + d) :: l := by simp
    rw [e]; simp; ring
  | x :: l, n, i + 1, h => by
    rw [List.modify_succ_cons, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, sum_zipIdx_modify d l (n + 1) i (by simpa using h)]
    rw [show n + 1 + i = n + (i + 1) by omega]; ring

theorem bev_eq (f : Bus.Balance.BusForm) :
    bev col f = f.constant + ((f.coeffs.toList.zipIdx.map fun ci ↦ ci.1 * col ci.2).sum) +
      (f.prods.map fun p ↦ p.2.2 * col p.1 * col p.2.1).sum := by
  simp only [bev, OrchA.busFormEval, OrchA.busFormOf, sumE_eq]

theorem bev_coeff (f : Bus.Balance.BusForm) (i : Nat) (d : E) (hi : i < f.coeffs.size) :
    bev col { f with coeffs := f.coeffs.modify i (· + d) } = bev col f + d * col i := by
  rw [bev_eq, bev_eq]
  dsimp only
  rw [Array.toList_modify, sum_zipIdx_modify col d _ 0 i (by simpa using hi), Nat.zero_add]; ring

theorem bev_const (f : Bus.Balance.BusForm) (d : E) :
    bev col { f with constant := f.constant + d } = bev col f + d := by
  rw [bev_eq, bev_eq]; ring

theorem bev_prod (f : Bus.Balance.BusForm) (p : Nat × Nat × E) :
    bev col { f with prods := f.prods ++ [p] } = bev col f + p.2.2 * col p.1 * col p.2.1 := by
  rw [bev_eq, bev_eq]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  ring

/-! ## A term -/

open ProverAsm.Model.Bus.Leaves (termB)

/-- A term `tables::coord` turns into a coordinate: of degree two at most, its coefficient in `K`,
its columns below `width`. -/
def TermOK (width : Nat) (t : List Nat × E) : Prop :=
  t.1.length ≤ 2 ∧ ProverAsm.Model.Layout.InK t.2 ∧ ∀ i ∈ t.1, i < width

theorem offsetCoord_termB (base : Nat) (t : List Nat × E) :
    Bus.Balance.offsetCoord base (termB t) = Bus.Balance.offsetAtom base (termB t) := by
  unfold termB
  split
  · rfl
  · split <;> rfl
  · rfl
  · rfl

theorem accumulateForm_atom (base : Nat) (t : List Nat × E) (w : E) (f : Bus.Balance.BusForm) :
    Bus.Balance.accumulateForm base (Bus.Balance.offsetAtom base (termB t)) w f =
      Bus.Balance.accumulateAtom base (Bus.Balance.offsetAtom base (termB t)) w f := by
  unfold termB
  split
  · rfl
  · split <;> rfl
  · rfl
  · rfl

/-- **A term's accumulation** adds the term's value at the weight, and keeps the width. -/
theorem bev_accumulateAtom {width : Nat} (base : Nat) (t : List Nat × E) (ht : TermOK width t) (w : E)
    (f : Bus.Balance.BusForm) (hf : Wd width f) :
    bev col (Bus.Balance.accumulateAtom base (Bus.Balance.offsetAtom base (termB t)) w f) =
        bev col f + w * tv col t ∧
      Wd width (Bus.Balance.accumulateAtom base (Bus.Balance.offsetAtom base (termB t)) w f) := by
  obtain ⟨m, c⟩ := t
  obtain ⟨hl, hk, hc⟩ := ht
  have hc0 : ofK c.c0 = c := hk.ofK_c0
  match m, hl with
  | [], _ =>
    simp only [termB, Bus.Balance.offsetAtom, Bus.Balance.accumulateAtom]
    refine ⟨?_, hf.1, hf.2⟩
    rw [bev_const, hc0]; simp [tv]
  | [i], _ =>
    have hi : i < width := hc i (by simp)
    have hsz : i < f.coeffs.size := by rw [hf.1]; exact hi
    simp only [termB]
    split
    · rename_i h1
      simp only [Bus.Balance.offsetAtom, Bus.Balance.accumulateAtom, Nat.add_sub_cancel_left]
      refine ⟨?_, by simpa using hf.1, hf.2⟩
      rw [bev_coeff col f i w hsz]
      have : c = 1 := by rw [← hc0, beq_iff_eq.mp h1]; exact map_one ofKHom
      simp [tv, this]
    · simp only [Bus.Balance.offsetAtom, Bus.Balance.accumulateAtom, Nat.add_sub_cancel_left]
      refine ⟨?_, by simpa using hf.1, hf.2⟩
      rw [bev_coeff col f i _ hsz, hc0]; simp [tv]; ring
  | [i, j], _ =>
    simp only [termB, Bus.Balance.offsetAtom, Bus.Balance.accumulateAtom, Nat.add_sub_cancel_left]
    refine ⟨?_, hf.1, fun p hp ↦ ?_⟩
    · rw [bev_prod, hc0]; simp [tv]; ring
    · rcases List.mem_append.mp hp with hp | hp
      · exact hf.2 p hp
      · simp only [List.mem_singleton] at hp
        subst hp
        exact ⟨hc i (by simp), hc j (by simp)⟩

/-- A form `tables::coord` turns into a coordinate. -/
def FormOK (width : Nat) (f : Form) : Prop := ∀ t ∈ f.terms, TermOK width t

theorem coordOfForm_eq' (f : Form) : Bus.Balance.coordOfForm f =
    match (f.terms.filter fun t ↦ t.2 != 0).map termB with
    | [t] => t
    | ts => .sum ts := by
  unfold Bus.Balance.coordOfForm termB
  generalize List.filter (fun t ↦ t.2 != 0) f.terms = ts
  rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- **A form's accumulation** (`accumulate_form` of `offset_coord(coord(f))`) adds the form's value
at the weight, and keeps the width. -/
theorem bev_accumulateForm {width : Nat} (base : Nat) (f : Form) (hf : FormOK width f) (w : E)
    (F : Bus.Balance.BusForm) (hF : Wd width F) :
    bev col (Bus.Balance.accumulateForm base
        (Bus.Balance.offsetCoord base (Bus.Balance.coordOfForm f)) w F) =
        bev col F + w * f.evaluate col ∧
      Wd width (Bus.Balance.accumulateForm base
        (Bus.Balance.offsetCoord base (Bus.Balance.coordOfForm f)) w F) := by
  have hev : f.evaluate col = ((f.terms.filter fun t ↦ t.2 != 0).map (tv col)).sum := by
    rw [evaluate_eq]
    have : ∀ ts : List (List Nat × E), (ts.map (tv col)).sum =
        ((ts.filter fun t ↦ t.2 != 0).map (tv col)).sum := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [List.filter_cons]
        by_cases h0 : t.2 = 0
        · obtain ⟨m, c⟩ := t
          simp only at h0
          subst h0
          simp [tv_zero, ih]
        · have : (t.2 != 0) = true := bne_iff_ne.mpr h0
          simp [this, ih]
    exact this _
  have hok : ∀ t ∈ f.terms.filter (fun t ↦ t.2 != 0), TermOK width t :=
    fun t ht ↦ hf t (List.mem_filter.mp ht).1
  rw [hev, coordOfForm_eq']
  generalize f.terms.filter (fun t ↦ t.2 != 0) = ts at hok
  match ts, hok with
  | [], _ =>
    simp only [List.map_nil, Bus.Balance.offsetCoord, Bus.Balance.accumulateForm, List.foldl_nil,
      List.sum_nil, mul_zero, add_zero]
    exact ⟨by simp, hF⟩
  | [t], hok =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [offsetCoord_termB, accumulateForm_atom]
    exact bev_accumulateAtom col base t (hok t (by simp)) w F hF
  | t :: u :: rest, hok =>
    simp only [List.map_cons, Bus.Balance.offsetCoord, Bus.Balance.accumulateForm]
    have key : ∀ (l : List (List Nat × E)), (∀ x ∈ l, TermOK width x) → ∀ G, Wd width G →
        bev col ((l.map fun x ↦ Bus.Balance.offsetAtom base (termB x)).foldl
          (fun G c ↦ Bus.Balance.accumulateAtom base c w G) G) =
          bev col G + w * (l.map (tv col)).sum ∧
        Wd width ((l.map fun x ↦ Bus.Balance.offsetAtom base (termB x)).foldl
          (fun G c ↦ Bus.Balance.accumulateAtom base c w G) G) := by
      intro l
      induction l with
      | nil => intro _ G hG; simp [hG]
      | cons x l ih =>
        intro hl G hG
        obtain ⟨e1, w1⟩ := bev_accumulateAtom col base x (hl x (by simp)) w G hG
        obtain ⟨e2, w2⟩ := ih (fun y hy ↦ hl y (by simp [hy])) _ w1
        simp only [List.map_cons, List.foldl_cons]
        refine ⟨?_, w2⟩
        rw [e2, e1, List.sum_cons]; ring
    have := key (t :: u :: rest) hok F hF
    simpa [List.map_map, Function.comp_def] using this

end

end ProverAsm.Model.OrchA.BusFollows
