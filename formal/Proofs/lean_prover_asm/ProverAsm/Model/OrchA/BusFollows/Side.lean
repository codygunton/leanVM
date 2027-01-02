module

public import ProverAsm.Model.OrchA.BusFollows.Forms
import Mathlib.Tactic.Ring

/-!
# A side's forms, the Rust's and the verifier's

`decompose_prove` walks a side's blocks and adds each table block to its owner's `BusForm`; the
verifier's `accumulateSide` adds it to its owner's form for the side. `rel_side`: from forms that
agree (`Rel`: the Rust's form of each table, at any row, the verifier's form of that table and
side, and of its table's width), the two walks end in forms that agree, when each block's
selector `eq_hi` is the verifier's (`SelAgree`).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Orch

@[expose] public section

/-- Table `t`'s width. -/
abbrev widthOf (t : Nat) : Nat := (tables.getD t default).width

/-- **The Rust's forms agree with the verifier's on side `s`**: six forms, each of its table's
width, each at any row the verifier's form of its table and side `s`. -/
def Rel (s : Nat) (F : Array Bus.Balance.BusForm) (V : List (List Form)) : Prop :=
  F.size = 6 ∧ V.length = 6 ∧ (∀ t < 6, (V.getD t []).length = 3) ∧
    ∀ t (ht : t < F.size), Wd (widthOf t) F[t] ∧
      ∀ col, bev col F[t] = ((V.getD t []).getD s {}).evaluate col

/-- A block of the layout: its forms are shaped and read their table's columns, its owner is a
table. -/
def BlockOK (b : BusBlock) : Prop :=
  b.owner < 6 ∧ ∀ f ∈ b.coordinates, FormOK (widthOf b.owner) f

theorem blockOK_of_mem {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2) :
    BlockOK b := by
  obtain ⟨hfc, -⟩ := Bus.Leaves.busBlocks_cols hb
  refine ⟨?_, fun f hf t ht ↦ ?_⟩
  · simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
    rcases hb with (⟨⟨t, h, n⟩, ht, c, -, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, -, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, -, rfl⟩ <;>
      exact (Bus.Leaves.tables_opcode t (List.of_mem_zip ht).1).1
  · have hs := ProverAsm.Model.Layout.busBlocks_shaped heights rows b hb f hf t ht
    have hok := hfc f hf
    unfold Bus.Leaves.formColsOK at hok
    exact ⟨hs.1, hs.2, fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hok t ht) i hi)⟩

theorem formOK_ofForm {w : Nat} {f : Form} (h : FormOK w f) :
    FormOK w ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩ :=
  fun t ht ↦ h t ((ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).mem_iff.mp ht)

theorem evaluate_ofForm (col : Nat → E) (f : Form) :
    (⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩ : Form).evaluate col = f.evaluate col :=
  ProverAsm.Model.Layout.Verifier.FormRs.evaluate_ofForm f col

/-! ## One block -/

/-- The Rust's selector of block `idx` of a side laid out by `lay`. -/
def eqHiOf (lay : Bus.Balance.LeafLayout) (zeta : List E) (idx : Nat) (kappa : Nat) : E :=
  eqEval (Bus.Balance.selBits (lay.offsets.getD idx 0 >>> kappa) (lay.mu - kappa)) (zeta.drop kappa)

/-- **A table block's Rust form** at any row: the old form plus `eq_hi · (β + Σ_i w_i·f_i)`. -/
theorem bev_tableBlockForm (col : Nat → E) (lay : Bus.Balance.LeafLayout) (zeta w : List E) (beta : E)
    (b : BusBlock) (hb : BlockOK b) (idx : Nat) (F : Bus.Balance.BusForm) (hF : Wd (widthOf b.owner) F) :
    bev col (Bus.Balance.tableBlockForm lay zeta w beta (globalColumnBases.getD b.owner 0)
        (Bus.Balance.tableBlock b) idx F) =
        bev col F + eqHiOf lay zeta idx b.logRows * (beta + wsum col w b.coordinates) ∧
      Wd (widthOf b.owner) (Bus.Balance.tableBlockForm lay zeta w beta (globalColumnBases.getD b.owner 0)
        (Bus.Balance.tableBlock b) idx F) := by
  unfold Bus.Balance.tableBlockForm
  simp only [Bus.Balance.tableBlock]
  rw [show eqEval (Bus.Balance.selBits (lay.offsets.getD idx 0 >>> b.logRows) (lay.mu - b.logRows))
    (zeta.drop b.logRows) = eqHiOf lay zeta idx b.logRows from rfl]
  generalize eqHiOf lay zeta idx b.logRows = e
  have h0 : bev col { F with constant := F.constant + e * beta } = bev col F + e * beta := bev_const col F _
  have w0 : Wd (widthOf b.owner) { F with constant := F.constant + e * beta } := hF
  unfold wsum
  have key : ∀ (cs : List Form) (n : Nat), (∀ f ∈ cs, FormOK (widthOf b.owner) f) →
      ∀ G, Wd (widthOf b.owner) G →
      bev col (((cs.map fun f ↦ Bus.Balance.offsetCoord (globalColumnBases.getD b.owner 0)
          (Bus.Balance.coordOfForm ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩)).zipIdx n).foldl
          (fun f ci ↦ Bus.Balance.accumulateForm (globalColumnBases.getD b.owner 0) ci.1 (e * w.getD ci.2 0) f) G) =
        bev col G + e * ((cs.zipIdx n).map fun ci ↦ w.getD ci.2 0 * ci.1.evaluate col).sum ∧
      Wd (widthOf b.owner) (((cs.map fun f ↦ Bus.Balance.offsetCoord (globalColumnBases.getD b.owner 0)
          (Bus.Balance.coordOfForm ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩)).zipIdx n).foldl
          (fun f ci ↦ Bus.Balance.accumulateForm (globalColumnBases.getD b.owner 0) ci.1 (e * w.getD ci.2 0) f) G) := by
    intro cs
    induction cs with
    | nil => intro n _ G hG; simp [hG]
    | cons f cs ih =>
      intro n hcs G hG
      obtain ⟨e1, w1⟩ := bev_accumulateForm col (globalColumnBases.getD b.owner 0) _
        (formOK_ofForm (hcs f (by simp))) (e * w.getD n 0) G hG
      obtain ⟨e2, w2⟩ := ih (n + 1) (fun g hg ↦ hcs g (by simp [hg])) _ w1
      simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
      refine ⟨?_, w2⟩
      rw [e2, e1, evaluate_ofForm, List.sum_cons]; ring
  obtain ⟨e2, w2⟩ := key b.coordinates 0 hb.2 _ w0
  refine ⟨?_, w2⟩
  rw [e2, h0]; ring

/-- The verifier's step on one block: its owner's form for side `s` gains the block's form at
the selector. -/
def vstep (s : Nat) (w : List E) (β : E) (V : List (List Form)) (p : E × BusBlock) : List (List Form) :=
  V.modify p.2.owner fun row ↦ row.modify s fun f ↦ f.addScaled (blockForm p.2 w β) p.1

theorem getD_modify_list {α : Type} (l : List α) (i j : Nat) (g : α → α) (d : α) :
    (l.modify i g).getD j d = if i = j ∧ j < l.length then g (l.getD j d) else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem length_vstep (s : Nat) (w : List E) (β : E) (V : List (List Form)) (p : E × BusBlock) :
    (vstep s w β V p).length = V.length := by simp [vstep]

theorem vstep_row_length (s : Nat) (w : List E) (β : E) (V : List (List Form)) (p : E × BusBlock) (t : Nat) :
    ((vstep s w β V p).getD t []).length = (V.getD t []).length := by
  rw [vstep, getD_modify_list]
  split <;> simp

/-- The verifier's step leaves the other sides. -/
theorem vstep_other (s s' : Nat) (hs : s ≠ s') (w : List E) (β : E) (V : List (List Form)) (p : E × BusBlock)
    (t : Nat) : ((vstep s w β V p).getD t []).getD s' {} = (V.getD t []).getD s' {} := by
  rw [vstep, getD_modify_list]
  split
  · rw [getD_modify_list, Bus.Leaves.ite_f (fun h ↦ hs h.1)]
  · rfl

/-- **One table block, both sides**: the Rust's owner form and the verifier's owner form for side
`s` gain the same, at the same selector. -/
theorem rel_step (s : Nat) (hs : s < 3) (lay : Bus.Balance.LeafLayout) (zeta w wV : List E)
    (hwt : ∀ i, w.getD i 0 = wV.getD i 0) (beta : E) (b : BusBlock) (hb : BlockOK b) (idx : Nat) (sel : E) (hsel : sel = eqHiOf lay zeta idx b.logRows)
    (F : Array Bus.Balance.BusForm) (V : List (List Form)) (h : Rel s F V) :
    Rel s (F.modify b.owner (Bus.Balance.tableBlockForm lay zeta w beta (globalColumnBases.getD b.owner 0)
        (Bus.Balance.tableBlock b) idx)) (vstep s wV beta V (sel, b)) := by
  obtain ⟨hF, hV, hrow, hR⟩ := h
  refine ⟨by simp [hF], by rw [length_vstep, hV], fun t ht ↦ by rw [vstep_row_length]; exact hrow t ht,
    fun t ht ↦ ?_⟩
  have ht' : t < F.size := by simpa using ht
  simp only [Array.getElem_modify]
  obtain ⟨hw, hev⟩ := hR t ht'
  by_cases hto : b.owner = t
  · subst hto
    simp only [↓reduceIte]
    refine ⟨(bev_tableBlockForm (fun _ ↦ 0) lay zeta w beta b hb idx _ hw).2, fun col ↦ ?_⟩
    rw [(bev_tableBlockForm col lay zeta w beta b hb idx _ hw).1, hev col, vstep, getD_modify_list,
      Bus.Leaves.ite_t ⟨rfl, by rw [hV, ← hF]; exact ht'⟩, getD_modify_list,
      Bus.Leaves.ite_t ⟨rfl, by rw [hrow _ (by rw [← hF]; exact ht')]; exact hs⟩, evaluate_addScaled,
      evaluate_blockForm, hsel]
    unfold wsum
    simp only [hwt]
  · simp only [hto, ↓reduceIte]
    refine ⟨hw, fun col ↦ ?_⟩
    rw [hev col, vstep, getD_modify_list, Bus.Leaves.ite_f (fun h ↦ hto h.1)]

/-! ## A side -/

/-- **The table blocks of a side, both walks**: the forms stay in agreement. -/
theorem rel_fold (s : Nat) (hs : s < 3) (lay : Bus.Balance.LeafLayout) (zeta w wV : List E)
    (hw : ∀ i, w.getD i 0 = wV.getD i 0) (beta : E)
    (owners : List (Option (Nat × Nat))) (claims : List LeanVM.Protocol.Verifier.ColumnClaim) :
    ∀ (l : List BusBlock) (m : Nat) (sels : List E) (acc : Array Bus.Balance.BusForm × List (Nat × Nat))
      (V : List (List Form)), (∀ b ∈ l, BlockOK b) → sels.length = l.length →
      (∀ k (hk : k < l.length), owners.getD (m + k) none = some (l[k].owner, globalColumnBases.getD l[k].owner 0)) →
      (∀ k (hk : k < l.length), sels.getD k 0 = eqHiOf lay zeta (m + k) l[k].logRows) →
      Rel s acc.1 V →
      Rel s (((l.map Bus.Balance.tableBlock).zipIdx m).foldl
          (Bus.Balance.decomposeStep lay zeta w beta owners claims) acc).1
        ((List.zip sels l).foldl (vstep s wV beta) V)
  | [], _, _, _, _, _, _, _, _, h => by simpa using h
  | b :: l, m, sels, acc, V, hok, hlen, hown, hsel, h => by
    obtain ⟨sel, sels, rfl⟩ : ∃ sel sels', sels = sel :: sels' := by
      cases sels with
      | nil => simp at hlen
      | cons x xs => exact ⟨x, xs, rfl⟩
    simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    have ho := hown 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at ho
    have hstep : Bus.Balance.decomposeStep lay zeta w beta owners claims acc (Bus.Balance.tableBlock b, m) =
        (acc.1.modify b.owner (Bus.Balance.tableBlockForm lay zeta w beta (globalColumnBases.getD b.owner 0)
          (Bus.Balance.tableBlock b) m), acc.2) := by
      simp only [Bus.Balance.decomposeStep, ho]
    rw [hstep]
    have hs0 := hsel 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getD_cons_zero] at hs0
    refine rel_fold s hs lay zeta w wV hw beta owners claims l (m + 1) sels _ _
      (fun c hc ↦ hok c (by simp [hc])) (by simpa using hlen) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      (rel_step s hs lay zeta w wV hw beta b (hok b (by simp)) m sel hs0 _ _ h)
    · have := hown (k + 1) (by simpa using hk)
      simpa [show m + (k + 1) = m + 1 + k by omega] using this
    · have := hsel (k + 1) (by simpa using hk)
      simpa [show m + (k + 1) = m + 1 + k by omega] using this

/-- A framework block owns no form. -/
theorem fold_framework (lay : Bus.Balance.LeafLayout) (zeta w : List E) (beta : E)
    (owners : List (Option (Nat × Nat))) (claims : List LeanVM.Protocol.Verifier.ColumnClaim) :
    ∀ (fw : List Bus.Balance.Block) (m : Nat) (acc : Array Bus.Balance.BusForm × List (Nat × Nat)),
      (∀ k < fw.length, owners.getD (m + k) none = none) →
      ((fw.zipIdx m).foldl (Bus.Balance.decomposeStep lay zeta w beta owners claims) acc).1 = acc.1
  | [], _, _, _ => rfl
  | b :: fw, m, acc, h => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    rw [fold_framework lay zeta w beta owners claims fw (m + 1) _ (fun k hk ↦ by
      have := h (k + 1) (by simpa using hk); rwa [show m + (k + 1) = m + 1 + k by omega] at this)]
    simp only [Bus.Balance.decomposeStep, h0]

/-- `block_owners`: a side's framework blocks own nothing, its table blocks their table. -/
theorem ownersOf_fw (n : Nat) (blocks : List BusBlock) (k : Nat) (hk : k < n) :
    (Bus.Balance.ownersOf n blocks).getD (0 + k) none = none := by
  simp only [Bus.Balance.ownersOf, Nat.zero_add, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

theorem ownersOf_tbl (n : Nat) (blocks : List BusBlock) (k : Nat) (hk : k < blocks.length) :
    (Bus.Balance.ownersOf n blocks).getD (n + k) none =
      some (blocks[k].owner, globalColumnBases.getD blocks[k].owner 0) := by
  simp [Bus.Balance.ownersOf, List.getD_eq_getElem?_getD, List.getElem?_append_right,
    List.getElem?_eq_getElem hk]

/-- The verifier's forms after a side: its table blocks' steps. -/
theorem accumulateSide_fst (forms : List (List Form)) (side : Nat) (blocks : List BusBlock)
    (sideLayout : BusLayout) (fps sw : List E) (sβ : E) (point : List E) (tv : E) :
    (accumulateSide forms side blocks sideLayout fps sw sβ point tv).1 =
      (List.zip (sideLayout.tables.map (·.eqAbove point)) blocks).foldl (vstep side sw sβ) forms := by
  unfold accumulateSide
  dsimp only
  generalize List.zip (sideLayout.tables.map (·.eqAbove point)) blocks = L
  have : ∀ (L : List (E × BusBlock)) (F : List (List Form)) (x : E),
      (L.foldl (fun (acc : List (List Form) × E) (p : E × BusBlock) ↦
        (acc.1.modify p.2.owner fun row ↦ row.modify side fun f ↦ f.addScaled (blockForm p.2 sw sβ) p.1,
          acc.2 + p.1 * paddingWeight (point.take p.2.logRows) p.2.rows *
            ((blockForm p.2 sw sβ).evaluate ((tables.getD p.2.owner default).padding.getD · 0) + 1))) (F, x)).1 =
        L.foldl (vstep side sw sβ) F := by
    intro L
    induction L with
    | nil => intro F x; rfl
    | cons p L ih => intro F x; rw [List.foldl_cons, List.foldl_cons, ih]; rfl
  exact this L forms 0

end

end ProverAsm.Model.OrchA.BusFollows
