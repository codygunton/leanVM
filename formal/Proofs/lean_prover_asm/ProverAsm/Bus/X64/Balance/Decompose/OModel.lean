module

public import ProverAsm.Bus.X64.Balance.Decompose.JobsBound
public import ProverAsm.Bus.X64.LeafFns.Contract
import ProverAsm.Bus.X64.Balance.Decompose.Kappa

/-!
# `decompose_prove`'s blocks loop: what an owned block adds

Block `b` of side `s` with the owner `(t, c)` (`ownT`, `ownC`) goes into form `t`: its constant takes `eq_hi · β`, then each coordinate `i` goes in at `eq_hi · w[i]` (`blkForm`, the form after the first `i`
coordinates), `eq_hi` (`eqHi`) the selector's bits' `eq` at the point's last `μ - κ` scalars. `accO`: the forms and the jobs so far, form `t` after `i` coordinates; after all of them the pass is done (`accO_last`).

What the code asks of such a block: its table is one of the forms' (`own_lt`), and each coordinate is one that `accumulate_form` takes (`own_fit`), by the verifier's table schema (`LayoutBuilt`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LeafFns (CoordFit AtomFit atoms)
open ProverAsm.Contract.Bus.Callees (coordHeight coordHeights)

@[expose] public section

/-- The owner of block `b` of side `s`: its table, its table's first column. -/
def ownT (a : BalanceArgs) (s b : Nat) : Nat := (((sideOwners a s).getD b none).getD (0, 0)).1
def ownC (a : BalanceArgs) (s b : Nat) : Nat := (((sideOwners a s).getD b none).getD (0, 0)).2

/-- The block's selector: its offset over its size. -/
def blkSel (a : BalanceArgs) (s b : Nat) : Nat := (sideLay a s).offsets.getD b 0 >>> (blkOf a s b).kappa

/-- The selector's bits' count, `μ - κ`. -/
def selLen (a : BalanceArgs) (s b : Nat) : Nat := (sideLay a s).mu - (blkOf a s b).kappa

/-- The block's weight, `eq` of its selector's bits at the point's last `μ - κ` scalars. -/
def eqHi (a : BalanceArgs) (r : List E × E × List E) (s b : Nat) : E :=
  eqEval (selBits (blkSel a s b) (selLen a s b)) (r.2.2.drop (blkOf a s b).kappa)

/-- **The owner's form after the block's constant and its first `i` coordinates**, from the form `f`. -/
def blkForm (a : BalanceArgs) (r : List E × E × List E) (s b i : Nat) (f : BusForm) : BusForm :=
  ((blkOf a s b).coords.zipIdx.take i).foldl (fun f ci ↦ accumulateForm (ownC a s b) ci.1 (eqHi a r s b * (sideW r.1 s).getD ci.2 0) f)
    { f with constant := f.constant + eqHi a r s b * sideBeta r.2.1 s }

/-- **The forms and the jobs in an owned block**, its owner's form after `i` coordinates. -/
def accO (a : BalanceArgs) (s b i : Nat) (r : List E × E × List E) (cs : List ColumnClaim) : Array BusForm × List (Nat × Nat) :=
  ((blocksRun a r s cs b).1.modify (ownT a s b) (blkForm a r s b i), (blocksRun a r s cs b).2)

/-- **A coordinate**: the form after one more. -/
theorem blkForm_succ {a : BalanceArgs} {r : List E × E × List E} {s b i : Nat} (hi : i < (blkOf a s b).coords.length) (f : BusForm) :
    blkForm a r s b (i + 1) f = accumulateForm (ownC a s b) (blkOf a s b).coords[i] (eqHi a r s b * (sideW r.1 s).getD i 0) (blkForm a r s b i f) := by
  have hz : i < (blkOf a s b).coords.zipIdx.length := by rw [List.length_zipIdx]; exact hi
  rw [blkForm, blkForm, List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, Nat.zero_add]

/-- The owner of an owned block. -/
theorem own_eq {a : BalanceArgs} {s b : Nat} {q : Nat × Nat} (h : (sideOwners a s).getD b none = some q) : (sideOwners a s).getD b none = some (ownT a s b, ownC a s b) := by
  rw [ownT, ownC, h]; rfl

/-- **After all the coordinates the pass is done.** -/
theorem accO_last {a : BalanceArgs} {r : List E × E × List E} {s b : Nat} {cs : List ColumnClaim} (hb : b < (sideBlks a s).length) (hown : (sideOwners a s).getD b none = some (ownT a s b, ownC a s b)) :
    accO a s b (blkOf a s b).coords.length r cs = blocksRun a r s cs (b + 1) := by
  have hbk : (sideBlks a s)[b] = blkOf a s b := by rw [blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [blocksRun_succ hb, decomposeStep]
  simp only [hown, hbk]
  rw [accO]
  congr 2
  funext f
  rw [blkForm, List.take_of_length_le (by rw [List.length_zipIdx]), tableBlockForm]
  rfl

/-! ## The forms' sizes -/

/-- A form of each table, with a coefficient for each of its columns. -/
def FormsSz (fs : Array BusForm) : Prop := fs.size = tableSpans.length ∧ ∀ t f, fs[t]? = some f → f.coeffs.size = (tableSpans.getD t (0, 0)).2

theorem accumulateAtom_size (base : Nat) (c : Coord) (w : E) (f : BusForm) : (accumulateAtom base c w f).coeffs.size = f.coeffs.size := by
  cases c <;> simp [accumulateAtom]

theorem accumulateForm_size (base : Nat) (c : Coord) (w : E) (f : BusForm) : (accumulateForm base c w f).coeffs.size = f.coeffs.size := by
  have hl : ∀ (cs : List Coord) (f : BusForm), (cs.foldl (fun f c ↦ accumulateAtom base c w f) f).coeffs.size = f.coeffs.size := fun cs ↦ by
    induction cs with
    | nil => exact fun _ ↦ rfl
    | cons c cs ih => exact fun f ↦ (ih _).trans (accumulateAtom_size ..)
  cases c with
  | sum cs => exact hl cs f
  | _ => exact accumulateAtom_size ..

theorem foldl_forms_size (base : Nat) (W : Coord × Nat → E) : ∀ (l : List (Coord × Nat)) (f : BusForm),
    (l.foldl (fun f ci ↦ accumulateForm base ci.1 (W ci) f) f).coeffs.size = f.coeffs.size
  | [], _ => rfl
  | _ :: l, _ => (foldl_forms_size base W l _).trans (accumulateForm_size ..)

theorem blkForm_size {a : BalanceArgs} {r : List E × E × List E} {s b i : Nat} {f : BusForm} : (blkForm a r s b i f).coeffs.size = f.coeffs.size :=
  foldl_forms_size _ (fun ci ↦ eqHi a r s b * (sideW r.1 s).getD ci.2 0) _ _

theorem FormsSz.modify {fs : Array BusForm} (h : FormsSz fs) {t : Nat} {F : BusForm → BusForm} (hF : ∀ f, (F f).coeffs.size = f.coeffs.size) : FormsSz (fs.modify t F) := by
  refine ⟨by rw [Array.size_modify]; exact h.1, fun t' f hf ↦ ?_⟩
  rw [Array.getElem?_modify] at hf
  split at hf
  · obtain ⟨f', hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    exact (hF f').trans (h.2 t' f' hf')
  · exact h.2 t' f hf

/-- **The forms of the blocks loop** keep their sizes. -/
theorem blocksRun_sz {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} : ∀ b ≤ (sideBlks a s).length, FormsSz (blocksRun a r s cs b).1
  | 0, _ => by
    refine ⟨by simp [blocksRun, forms0], fun t f hf ↦ ?_⟩
    have hf : ((tableSpans.map fun t ↦ BusForm.new t.2).toArray)[t]? = some f := hf
    rw [List.getElem?_toArray, List.getElem?_map] at hf
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [List.getD_eq_getElem?_getD, hx]
    simp [BusForm.new]
  | b + 1, hb => by
    have ih := blocksRun_sz (a := a) (r := r) (s := s) (cs := cs) b (by omega)
    rw [blocksRun_succ (by omega), decomposeStep]
    split
    · refine ih.modify fun f ↦ ?_
      unfold tableBlockForm
      exact foldl_forms_size _ (fun ci : Coord × Nat ↦ eqEval _ _ * (sideW r.1 s).getD ci.2 0) _ _
    · exact ih

theorem accO_sz {a : BalanceArgs} {r : List E × E × List E} {s b i : Nat} {cs : List ColumnClaim} (hb : b < (sideBlks a s).length) : FormsSz (accO a s b i r cs).1 :=
  (blocksRun_sz b (by omega)).modify fun _ ↦ blkForm_size

/-! ## The block is a table's -/

/-- **An owned block is a block of the verifier's tables**, its owner that table. -/
theorem own_block {a : BalanceArgs} {s b : Nat} (hs : s < 3) {q : Nat × Nat} (hown : (sideOwners a s).getD b none = some q) :
    ∃ bb ∈ a.L.push ++ a.L.pull ++ a.L.count, blkOf a s b = tableBlock bb ∧ ownT a s b = bb.owner ∧ ownC a s b = globalColumnBases.getD bb.owner 0 := by
  have go : ∀ (n : Nat) (fw : List Block) (bbs : List BusBlock), fw.length = n → (ownersOf n bbs).getD b none = some q →
      ∃ bb ∈ bbs, (fw ++ bbs.map tableBlock).getD b default = tableBlock bb ∧ (((ownersOf n bbs).getD b none).getD (0, 0)) = (bb.owner, globalColumnBases.getD bb.owner 0) := by
    intro n fw bbs hn hq
    rcases Nat.lt_or_ge b n with hbn | hbn
    · rw [ownersOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_replicate]; exact hbn)] at hq
      simp [hbn] at hq
    · rw [hq]
      rw [ownersOf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; exact hbn), List.length_replicate, List.getElem?_map] at hq
      rcases hx : bbs[b - n]? with _ | bb
      · rw [hx] at hq; cases hq
      · rw [hx] at hq
        simp only [Option.map_some, Option.getD_some, Option.some.injEq] at hq
        refine ⟨bb, List.mem_of_getElem? hx, ?_, by rw [← hq]; rfl⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, List.getElem?_map, hx]
        rfl
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · obtain ⟨bb, hm, h1, h2⟩ := go 3 (frameworkPush a.L.logMemory a.L.logBytecode) a.L.push rfl hown
    exact ⟨bb, by simp [hm], h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · obtain ⟨bb, hm, h1, h2⟩ := go 3 (frameworkPull a.L.logMemory a.L.logBytecode) a.L.pull rfl hown
    exact ⟨bb, by simp [hm], h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · obtain ⟨bb, hm, h1, h2⟩ := go 0 [] a.L.count rfl hown
    exact ⟨bb, by simp [hm], h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- **An owned block's table has a form.** -/
theorem own_lt {a : BalanceArgs} (hL : LayoutBounded a.L) {s b : Nat} (hs : s < 3) {q : Nat × Nat} (hown : (sideOwners a s).getD b none = some q) : ownT a s b < tableSpans.length := by
  obtain ⟨bb, hm, -, h1, -⟩ := own_block hs hown
  rw [h1]
  exact hL.2.2.2.2.2.2.2.2.1 bb hm

/-- **An owned block's coordinates** are at most sixteen. -/
theorem own_len {a : BalanceArgs} (hL : LayoutBounded a.L) {s b : Nat} (hs : s < 3) {q : Nat × Nat} (hown : (sideOwners a s).getD b none = some q) : (blkOf a s b).coords.length ≤ 16 := by
  obtain ⟨bb, hm, h1, -⟩ := own_block hs hown
  rw [h1, tableBlock, List.length_map]
  exact hL.2.2.2.2.2.2.2.2.2 bb hm

/-! ## The schema -/

/-- A form whose terms name columns below `n`. -/
def TermsIn (n : Nat) (f : Form) : Prop := ∀ t ∈ f.terms, ∀ i ∈ t.1, i < n

/-- **The schema's forms name their table's columns**, and a table's width is its span's. -/
theorem tables_terms : ∀ t ∈ tables, (tableSpans.getD t.opcode (0, 0)).2 = t.width ∧
    ∀ c ∈ t.flushes.push ++ t.flushes.pull, ∀ f ∈ c, (f.terms.length ≤ 2 ^ 20 ∧ ∀ x ∈ f.terms, ∀ i ∈ x.1, i < t.width) := by
  decide +kernel

/-- A term's coordinate, in global columns. -/
theorem atomFit_offset {base n : Nat} {c : Coord} (h : AtomFit 0 n c) : AtomFit base n (offsetAtom base c) := by
  cases c <;> simp only [AtomFit, offsetAtom] at h ⊢ <;> omega

/-- **The coordinate of a form in the table's columns** is one that `accumulate_form` takes. -/
theorem fit_coordOfForm {n m : Nat} {f : Form} (hf : TermsIn n f) (hm : f.terms.length ≤ m) (h1 : 1 ≤ m) (base : Nat) :
    CoordFit base n (offsetCoord base (coordOfForm f)) ∧ coordHeight (offsetCoord base (coordOfForm f)) ≤ 1 ∧ atoms (offsetCoord base (coordOfForm f)) ≤ m := by
  unfold coordOfForm
  dsimp only
  generalize hts : List.map _ (f.terms.filter _) = ts
  have hall : ∀ c ∈ ts, AtomFit 0 n c ∧ ∀ cs, c ≠ .sum cs := fun c hc ↦ by
    rw [← hts] at hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have hi := hf t (List.mem_filter.mp ht).1
    split
    · exact ⟨trivial, fun _ h ↦ nomatch h⟩
    · rename_i i hti
      have := hi i (by rw [hti]; exact List.mem_singleton_self i)
      split
      · exact ⟨⟨Nat.zero_le _, by omega⟩, fun _ h ↦ nomatch h⟩
      · exact ⟨⟨Nat.zero_le _, by omega⟩, fun _ h ↦ nomatch h⟩
    · exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ h ↦ nomatch h⟩
    · exact ⟨trivial, fun _ h ↦ nomatch h⟩
  have hlen : ts.length ≤ m := by rw [← hts, List.length_map]; exact (List.length_filter_le _ _).trans hm
  have hh : ∀ cs : List Coord, (∀ c ∈ cs, ∀ ds, c ≠ .sum ds) → coordHeights (cs.map (offsetAtom base)) = 0 := fun cs ↦ by
    induction cs with
    | nil => exact fun _ ↦ by simp [coordHeights]
    | cons c cs ih =>
      intro h
      rw [List.map_cons, coordHeights, ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')]
      have := h c List.mem_cons_self
      cases c <;> simp_all [offsetAtom, coordHeight]
  split
  · rename_i _ t
    obtain ⟨h2, h3⟩ := hall t (List.mem_singleton_self t)
    have := atomFit_offset (base := base) h2
    cases t <;> simp_all [offsetCoord, offsetAtom, CoordFit, coordHeight, atoms]
  · refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact atomFit_offset (hall c' hc').1
    · show coordHeights (ts.map (offsetAtom base)) + 1 ≤ 1
      rw [hh ts fun c hc ↦ (hall c hc).2]
    · show (ts.map (offsetAtom base)).length ≤ m
      rw [List.length_map]
      exact hlen

/-- **An owned block's coordinates** are ones that `accumulate_form` takes for its table's form. -/
theorem own_fit {a : BalanceArgs} {n : Nat} (hB : LayoutBuilt a.L n) {s b : Nat} (hs : s < 3) {q : Nat × Nat} (hown : (sideOwners a s).getD b none = some q) :
    ∀ c ∈ (blkOf a s b).coords, CoordFit (ownC a s b) (tableSpans.getD (ownT a s b) (0, 0)).2 c ∧ coordHeight c ≤ 1 ∧ atoms c ≤ 2 ^ 20 := by
  obtain ⟨bb, hm, h1, h2, h3⟩ := own_block hs hown
  rw [h1, h2, h3]
  intro c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨heights, rows, hbb⟩, -⟩ := hB
  have hm' : bb ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2 := by rw [hbb]; exact hm
  have key : TermsIn (tableSpans.getD bb.owner (0, 0)).2 f ∧ f.terms.length ≤ 2 ^ 20 := by
    simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hm'
    rcases hm' with (⟨⟨t, h, n⟩, ht, c, hcc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hcc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, hl, rfl⟩
    · have hS := tables_terms t (List.of_mem_zip ht).1
      have := hS.2 c (List.mem_append_left _ hcc) f hf
      exact ⟨fun x hx i hi ↦ by rw [show (tableSpans.getD t.opcode (0, 0)).2 = t.width from hS.1]; exact this.2 x hx i hi, this.1⟩
    · have hS := tables_terms t (List.of_mem_zip ht).1
      have := hS.2 c (List.mem_append_right _ hcc) f hf
      exact ⟨fun x hx i hi ↦ by rw [show (tableSpans.getD t.opcode (0, 0)).2 = t.width from hS.1]; exact this.2 x hx i hi, this.1⟩
    · have hS := tables_terms t (List.of_mem_zip ht).1
      obtain rfl := List.mem_singleton.mp hf
      refine ⟨fun x hx i hi ↦ ?_, (by decide : 1 ≤ 2 ^ 20)⟩
      rw [show (tableSpans.getD t.opcode (0, 0)).2 = t.width from hS.1]
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hi
      unfold Table.countColumns at hl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact List.snd_lt_of_mem_zipIdx (List.mem_filter.mp hy).1
  have hp := (ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f)
  exact fit_coordOfForm (fun t ht ↦ key.1 t (hp.mem_iff.mp ht)) (hp.length_eq.le.trans key.2) (by decide) _

/-! ## The products -/

/-- **The forms so far hold few products.** -/
theorem blocksRun_prods {a : BalanceArgs} {r : List E × E × List E} {s b : Nat} {cs : List ColumnClaim} : FormsProdsLe (blocksProds (sideBlks a s)) (blocksRun a r s cs b).1 := by
  have h := foldl_decomposeStep_prods (lay := sideLay a s) (zeta := r.2.2) (w := sideW r.1 s) (beta := sideBeta r.2.1 s) (owners := sideOwners a s) (claims := cs)
    ((sideBlks a s).zipIdx.take b) (forms0, []) 0 (forms0_prods tableSpans)
  refine h.mono ?_
  have h1 : (((sideBlks a s).zipIdx.take b).map fun bb ↦ blockProds bb.1).sum ≤ ((sideBlks a s).zipIdx.map fun bb ↦ blockProds bb.1).sum := by
    rw [List.map_take]
    conv => rhs; rw [← List.take_append_drop b ((sideBlks a s).zipIdx.map fun bb ↦ blockProds bb.1), List.sum_append]
    exact Nat.le_add_right _ _
  have h2 : ((sideBlks a s).zipIdx.map fun bb ↦ blockProds bb.1) = (sideBlks a s).map blockProds := by
    rw [show (fun bb : Block × Nat ↦ blockProds bb.1) = blockProds ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
  rw [h2] at h1
  rw [Nat.zero_add]
  exact h1

/-- **The owner's form in the block** holds at most `2 ^ 21` products. -/
theorem blkForm_prods {a : BalanceArgs} {n : Nat} (hB : LayoutBuilt a.L n) {r : List E × E × List E} {s b i t : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length) {cs : List ColumnClaim} {f : BusForm}
    (hf : (blocksRun a r s cs b).1[t]? = some f) : (blkForm a r s b i f).prods.length ≤ 2 ^ 21 := by
  obtain ⟨⟨heights, rows, hbb⟩, -⟩ := hB
  obtain ⟨p0, p1, p2⟩ := layout_prods_le hbb
  have hside : blocksProds (sideBlks a s) ≤ 2 ^ 20 := by
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    exacts [p0, p1, p2]
  have h1 := blocksRun_prods t f hf
  have h2 : (blkForm a r s b i f).prods.length = f.prods.length + (((blkOf a s b).coords.zipIdx.take i).map fun ci ↦ coordProds ci.1).sum :=
    foldl_forms_prods (ownC a s b) (fun ci ↦ eqHi a r s b * (sideW r.1 s).getD ci.2 0) _ _
  have h3 : (((blkOf a s b).coords.zipIdx.take i).map fun ci ↦ coordProds ci.1).sum ≤ blockProds (blkOf a s b) := by
    have e : ((blkOf a s b).coords.zipIdx.map fun ci ↦ coordProds ci.1) = (blkOf a s b).coords.map coordProds := by
      rw [show (fun ci : Coord × Nat ↦ coordProds ci.1) = coordProds ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
    unfold blockProds
    rw [← e, List.map_take]
    conv => rhs; rw [← List.take_append_drop i ((blkOf a s b).coords.zipIdx.map fun ci ↦ coordProds ci.1), List.sum_append]
    exact Nat.le_add_right _ _
  have h4 : blockProds (blkOf a s b) ≤ blocksProds (sideBlks a s) := by
    refine List.le_sum_of_mem (List.mem_map_of_mem ?_)
    rw [blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    exact List.getElem_mem hb
  omega

end

end ProverAsm.Bus.X64.Balance.Decompose
