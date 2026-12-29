module

public import ProverAsm.Bus.X64.Balance.Bounded
public import ProverAsm.Bus.X64.Balance.Build.CoordL
public import ProverAsm.Bus.X64.Balance.Build.Values

/-!
# `prove_balance`'s `LeafBlock`s: the model's values

Side `s`'s block `b` becomes a `LeafBlock` (`lbOf`): its side, its offset in the side's layout, its `kappa` and rows,
and the terms and the constant part that `push_terms` folds over its coordinates (`termsAt`). `lbsUp a s b`: the
`LeafBlock`s of the sides before `s` and of the first `b` blocks of side `s`, in the order the code pushes them.

- `termsAt_succ`: one more coordinate is one call of `push_terms`;
- `coords_le16`: a side's block has at most `2 ^ busBits = 16` coordinates (`LayoutBounded`);
- `lbsUp_ok`: at most `201` blocks, each of `kappa` below 64 and at most `2 ^ 40` terms: a coordinate gives at most one
  term for each term of its form (`pieces_le`), and a form of the schema has at most `2 ^ 20`;
- `publics_lt`: the publics' columns, numbered from the columns' count, are below `2 ^ 64`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Model.Bus.Balance (Coord Block coordOfForm offsetAtom offsetCoord tableBlock frameworkPush frameworkPull
  bytecodeBlock tableSpans)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term pushTerms addTerm pushPiece)
open LeanVM.Protocol.Verifier (Form Table busBits)

@[expose] public section

/-- Side `s`'s block `b`. -/
def blkOf (a : BalanceArgs) (s b : Nat) : Block := (sideBs a s).getD b default

/-- **The terms and the constant part after the first `i` coordinates** of side `s`'s block `b`: the model's
`push_terms` fold (`leafBlock`'s) from no terms and the side's `β`, coordinate `j` at the side's weight `j`, the
publics' first column the columns' count. -/
def termsAt (a : BalanceArgs) (s b i : Nat) : Array Term × LeanVM.Parameters.E :=
  ((blkOf a s b).coords.zipIdx.take i).foldl
    (fun st ci => pushTerms a.cols.length (wtOf a s ci.2) (toLC ci.1) st) (#[], betaOf a s)

theorem termsAt_zero (a : BalanceArgs) (s b : Nat) : termsAt a s b 0 = (#[], betaOf a s) := by
  simp only [termsAt, List.take_zero, List.foldl_nil]

/-- **One more coordinate** is one call of `push_terms`. -/
theorem termsAt_succ (a : BalanceArgs) (s b : Nat) {i : Nat} (hi : i < (blkOf a s b).coords.length) :
    termsAt a s b (i + 1) = pushTerms a.cols.length (wtOf a s i) (toLC (blkOf a s b).coords[i]) (termsAt a s b i) := by
  unfold termsAt
  rw [List.take_succ_eq_append_getElem (by rw [List.length_zipIdx]; exact hi), List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.getElem_zipIdx, Nat.zero_add]

/-- **Side `s`'s block `b` as a `LeafBlock`.** -/
def lbOf (a : BalanceArgs) (s b : Nat) : LeafBlock :=
  { side := s, offset := (ProverAsm.Model.Bus.Balance.layout (sideBs a s)).offsets.getD b 0
    kappa := (blkOf a s b).kappa, rows := (blkOf a s b).rows
    constPart := (termsAt a s b (blkOf a s b).coords.length).2
    terms := (termsAt a s b (blkOf a s b).coords.length).1, onto := false }

/-- Side `s`'s first `b` `LeafBlock`s. -/
def lbsSide (a : BalanceArgs) (s b : Nat) : List LeafBlock := (List.range b).map (lbOf a s)

/-- **The `LeafBlock`s of the sides before `s` and of side `s`'s first `b` blocks.** -/
def lbsUp (a : BalanceArgs) (s b : Nat) : List LeafBlock :=
  (List.range s).flatMap (fun t => lbsSide a t (sideBs a t).length) ++ lbsSide a s b

theorem lbsUp_zero (a : BalanceArgs) : lbsUp a 0 0 = [] := rfl

/-- One more block of the side. -/
theorem lbsUp_succ (a : BalanceArgs) (s b : Nat) : lbsUp a s (b + 1) = lbsUp a s b ++ [lbOf a s b] := by
  simp only [lbsUp, lbsSide, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

/-- The side done. -/
theorem lbsUp_side (a : BalanceArgs) (s : Nat) : lbsUp a (s + 1) 0 = lbsUp a s (sideBs a s).length := by
  simp only [lbsUp, lbsSide, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.range_zero, List.map_nil]

/-! ## The bounds -/

theorem size_swapRemove_le {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    (ProverAsm.Model.Bus.Leaves.swapRemove a i).size ≤ a.size := by
  unfold ProverAsm.Model.Bus.Leaves.swapRemove
  split <;> simp

/-- `add_term` adds at most one term. -/
theorem size_addTerm_le (ts : Array Term) (t : Term) : (addTerm ts t).size ≤ ts.size + 1 := by
  unfold addTerm
  split
  · dsimp only
    split
    · exact (size_swapRemove_le _ _).trans (by simp)
    · simp
  · simp

theorem size_pushPiece_le (w : LeanVM.Parameters.E) (st : Array Term × LeanVM.Parameters.E)
    (p : ProverAsm.Model.Bus.Leaves.Piece) : (pushPiece w st p).1.size ≤ st.1.size + 1 := by
  unfold pushPiece
  split
  · exact Nat.le_succ _
  · exact size_addTerm_le _ _
  · exact size_addTerm_le _ _

/-- **`push_terms` adds at most one term for each piece of its coordinate.** -/
theorem size_pushTerms_le (pub : Nat) (w : LeanVM.Parameters.E) (c : ProverAsm.Model.Bus.Leaves.Coord)
    (st : Array Term × LeanVM.Parameters.E) : (pushTerms pub w c st).1.size ≤ st.1.size + (c.pieces pub).length := by
  unfold pushTerms
  generalize c.pieces pub = ps
  induction ps generalizing st with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [List.foldl_cons, List.length_cons]
    have := ih (pushPiece w st p)
    have := size_pushPiece_le w st p
    omega

/-- The number of atoms of a coordinate: a `Sum`'s children, `1` for any other. -/
def atoms : Coord → Nat
  | .sum cs => cs.length
  | _ => 1

theorem pieces_atom (pub : Nat) : ∀ c : Coord, CAtom c → ((toLC c).pieces pub).length = 1
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .publicCol _, _ => by
    simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.pieces]

theorem piecesList_atoms (pub : Nat) : ∀ cs : List Coord, (∀ c ∈ cs, CAtom c) →
    (ProverAsm.Model.Bus.Leaves.Coord.piecesList pub (toLCs cs)).length = cs.length
  | [], _ => rfl
  | c :: cs, h => by
    rw [toLCs, ProverAsm.Model.Bus.Leaves.Coord.piecesList, List.length_append, pieces_atom pub c (h c
      List.mem_cons_self), piecesList_atoms pub cs fun c hc => h c (List.mem_cons_of_mem _ hc), List.length_cons,
      Nat.add_comm]

/-- **An atom or a `Sum` of atoms has one piece an atom.** -/
theorem pieces_le (pub : Nat) {c : Coord} (h : CAtom c ∨ ∃ cs, c = .sum cs ∧ ∀ c' ∈ cs, CAtom c') :
    ((toLC c).pieces pub).length = atoms c := by
  rcases h with h | ⟨cs, rfl, hcs⟩
  · rw [pieces_atom pub c h]
    cases c <;> first | rfl | exact h.elim
  · exact piecesList_atoms pub cs hcs

theorem atoms_offsetCoord (base : Nat) (c : Coord) : atoms (offsetCoord base c) = atoms c := by
  cases c <;> simp [offsetCoord, offsetAtom, atoms]

/-- A form's coordinate has at most one atom a term, and one for a single term. -/
theorem atoms_coordOfForm_le (f : Form) : atoms (coordOfForm f) ≤ f.terms.length + 1 := by
  unfold coordOfForm
  dsimp only
  split
  · rename_i t heq
    have ht : t ∈ _ := heq ▸ List.mem_singleton_self t
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    split <;> (try split) <;> simp [atoms]
  · simp only [atoms, List.length_map]
    exact (List.length_filter_le _ _).trans (Nat.le_succ _)

/-- A table's schema bounds each of its tuples' forms. -/
theorem form_terms_le {t : Table} (ht : t ∈ LeanVM.Protocol.Verifier.tables) :
    ∀ c ∈ t.flushes.push ++ t.flushes.pull, ∀ f ∈ c, f.terms.length ≤ 2 ^ 20 := by
  intro c hc f hf
  have h1 : f.terms.length ≤ formsTerms c := List.single_le_sum (by simp) _ (List.mem_map_of_mem hf)
  have h2 : formsTerms c ≤ schemaTerms t := by
    unfold schemaTerms
    have := List.single_le_sum (l := (t.flushes.push ++ t.flushes.pull).map formsTerms) (by simp) _
      (List.mem_map_of_mem hc)
    omega
  have h3 : schemaTerms t ≤ (LeanVM.Protocol.Verifier.tables.map schemaTerms).sum :=
    List.single_le_sum (by simp) _ (List.mem_map_of_mem ht)
  exact h1.trans (h2.trans (h3.trans schema_terms_le))

/-- **A bus block's forms have at most `2 ^ 20` terms each.** -/
theorem busBlocks_terms (heights rows : List Nat) :
    ∀ b ∈ (LeanVM.Protocol.Verifier.busBlocks heights rows).1 ++
      (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1 ++ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2,
      ∀ f ∈ b.coordinates, f.terms.length ≤ 2 ^ 20 := by
  intro b hb
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, _, rfl⟩
  · exact form_terms_le (List.of_mem_zip ht).1 c (List.mem_append_left _ hc)
  · exact form_terms_le (List.of_mem_zip ht).1 c (List.mem_append_right _ hc)
  · intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    exact Nat.one_le_two_pow

/-- What the bounds ask of a block: at most 16 coordinates, each an atom or a `Sum` of atoms, of at most `2 ^ 20 + 1`
atoms, its publics below 16. -/
def BlkOk (b : Block) : Prop :=
  b.coords.length ≤ 16 ∧ ∀ c ∈ b.coords, (CAtom c ∨ ∃ cs, c = .sum cs ∧ ∀ c' ∈ cs, CAtom c') ∧
    atoms c ≤ 2 ^ 20 + 1 ∧ ∀ s ∈ (toLC c).publics, s < 16

theorem publicsList_eq : ∀ cs : List ProverAsm.Model.Bus.Leaves.Coord,
    ProverAsm.Model.Bus.Leaves.Coord.publicsList cs = cs.flatMap fun c => c.publics
  | [] => rfl
  | c :: cs => by rw [ProverAsm.Model.Bus.Leaves.Coord.publicsList, publicsList_eq cs, List.flatMap_cons]

/-- A form's coordinate reads no public column. -/
theorem publics_coordOfForm (base : Nat) (f : Form) : (toLC (offsetCoord base (coordOfForm f))).publics = [] := by
  have hat : ∀ u : List Nat × LeanVM.Parameters.E, (toLC (offsetAtom base (match u.1 with
      | [] => Coord.const u.2.c0
      | [i] => if u.2.c0 == 1 then .col i else .scaled i u.2.c0
      | [i, j] => .prod i j u.2.c0
      | _ => .const 0))).publics = [] := fun u => by
    split <;> (try split) <;> simp [offsetAtom, toLC, ProverAsm.Model.Bus.Leaves.Coord.publics]
  unfold coordOfForm
  dsimp only
  split
  · rename_i t heq
    have ht : t ∈ _ := heq ▸ List.mem_singleton_self t
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    split <;> (try split) <;> simp [offsetCoord, offsetAtom, toLC, ProverAsm.Model.Bus.Leaves.Coord.publics]
  · simp only [offsetCoord, toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, publicsList_eq, toLCs_eq_map,
      List.map_map, List.flatMap_map, List.flatMap_eq_nil_iff]
    intro u _
    exact hat u

/-- A framework block of atoms is within the bounds. -/
theorem blkOk_atoms {b : Block} (h16 : b.coords.length ≤ 16)
    (h : ∀ c ∈ b.coords, CAtom c ∧ ∀ s ∈ (toLC c).publics, s < 16) : BlkOk b :=
  ⟨h16, fun c hc => ⟨.inl (h c hc).1, by
    have := (h c hc).1
    cases c <;> first | exact this.elim | exact Nat.le_add_left 1 _, (h c hc).2⟩⟩

theorem blkOk_bytecode (lb : Nat) (cnt : Coord) (h : CAtom cnt) (hp : (toLC cnt).publics = []) :
    BlkOk (bytecodeBlock lb cnt) := by
  refine blkOk_atoms (by simp [bytecodeBlock, Block.full, busBits]) fun c hc => ?_
  simp only [bytecodeBlock, Block.full, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · exact ⟨trivial, fun s hs => by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics] at hs⟩
  · exact ⟨trivial, fun s hs => by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics] at hs⟩
  · exact ⟨h, fun s hs => by rw [hp] at hs; exact absurd hs List.not_mem_nil⟩
  · refine ⟨trivial, fun s hs => ?_⟩
    simp only [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, List.mem_singleton] at hs
    subst hs
    rw [List.mem_range'_1] at hi
    have : 3 + (2 ^ busBits - 3) = 16 := by decide
    omega

/-- **Every block of a side is within the bounds**, on a layout the verifier builds. -/
theorem sides_ok {L : LeanVM.Protocol.Verifier.Layout} {n : Nat} (hb : LayoutBounded L) (hB : LayoutBuilt L n) :
    ∀ bs ∈ [(sidesOf L).1, (sidesOf L).2.1, (sidesOf L).2.2], ∀ b ∈ bs, BlkOk b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hc⟩ := hb
  obtain ⟨⟨heights, rows, hB⟩, -⟩ := hB
  have ht := busBlocks_terms heights rows
  rw [hB] at ht
  have htab : ∀ bb ∈ L.push ++ L.pull ++ L.count, BlkOk (tableBlock bb) := fun bb hbb => by
    refine ⟨by simp only [tableBlock, List.length_map]; exact hc bb hbb, fun c hcc => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hcc
    refine ⟨offsetCoord_shape _ (coordOfForm_shape _), ?_, fun s hs => by
      rw [publics_coordOfForm] at hs; exact absurd hs List.not_mem_nil⟩
    rw [atoms_offsetCoord]
    refine (atoms_coordOfForm_le _).trans (Nat.succ_le_succ ?_)
    rw [(ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).length_eq]
    exact ht bb hbb f hf
  have hsmall : ∀ (k : Nat) (cs : List Coord), cs.length ≤ 16 →
      (∀ c ∈ cs, CAtom c ∧ ∀ s ∈ (toLC c).publics, s < 16) → BlkOk (Block.full k cs) := fun _ _ h1 h2 =>
    blkOk_atoms h1 h2
  intro bs hbs b hbm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl | rfl <;> simp only [sidesOf, List.mem_append, List.mem_map] at hbm
  · rcases hbm with hbm | ⟨bb, hbb, rfl⟩
    · simp only [frameworkPush, List.mem_cons, List.not_mem_nil, or_false] at hbm
      rcases hbm with rfl | rfl | rfl
      · exact hsmall _ _ (by simp) (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, CAtom])
      · exact hsmall _ _ (by simp) (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, CAtom])
      · exact blkOk_bytecode _ _ trivial (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics])
    · exact htab bb (by simp [hbb])
  · rcases hbm with hbm | ⟨bb, hbb, rfl⟩
    · simp only [frameworkPull, List.mem_cons, List.not_mem_nil, or_false] at hbm
      rcases hbm with rfl | rfl | rfl
      · exact hsmall _ _ (by simp) (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, CAtom])
      · exact hsmall _ _ (by simp) (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics, CAtom])
      · exact blkOk_bytecode _ _ trivial (by simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.publics])
    · exact htab bb (by simp [hbb])
  · obtain ⟨bb, hbb, rfl⟩ := hbm
    exact htab bb (by simp [hbb])

section
variable [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S : Nat} {σ0 : ProverAsm.Runtime.RtState}
  {a : BalanceArgs} {m0 : MachineData}

omit [Kraken.Labels] in
theorem sideBs_mem (a : BalanceArgs) (s : Nat) :
    sideBs a s ∈ [(sidesOf a.L).1, (sidesOf a.L).2.1, (sidesOf a.L).2.2] := by
  rcases s with _ | _ | s <;> simp [sideBs]

theorem side_ok (h : BalanceInputs rt S σ0 a m0) (s : Nat) : ∀ b ∈ sideBs a s, BlkOk b :=
  sides_ok h.bounded h.built _ (sideBs_mem a s)

/-- **A side's block has at most 16 coordinates.** -/
theorem coords_le16 (h : BalanceInputs rt S σ0 a m0) (s : Nat) : ∀ b ∈ sideBs a s, b.coords.length ≤ 16 :=
  fun b hb => (side_ok h s b hb).1

omit [Kraken.Labels] in
theorem blkOf_getElem {s b : Nat} (hb : b < (sideBs a s).length) : blkOf a s b = (sideBs a s)[b] := by
  unfold blkOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]

theorem blkOf_ok (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hb : b < (sideBs a s).length) :
    BlkOk (blkOf a s b) := by
  rw [blkOf_getElem hb]
  exact side_ok h s _ (List.getElem_mem hb)

/-- **The terms after `i` coordinates**: at most `2 ^ 20 + 1` a coordinate. -/
theorem termsAt_size (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hb : b < (sideBs a s).length) :
    ∀ i ≤ (blkOf a s b).coords.length, (termsAt a s b i).1.size ≤ i * (2 ^ 20 + 1)
  | 0, _ => by rw [termsAt_zero]; exact Nat.zero_le _
  | i + 1, hi => by
    have hc := (blkOf_ok h hb).2 _ (List.getElem_mem (show i < (blkOf a s b).coords.length from hi))
    have h1 := size_pushTerms_le a.cols.length (wtOf a s i) (toLC (blkOf a s b).coords[i]) (termsAt a s b i)
    have h2 := termsAt_size h hb i (by omega)
    rw [termsAt_succ a s b hi]
    rw [pieces_le _ hc.1] at h1
    have := hc.2.1
    omega

/-- A side has at most `67` blocks. -/
theorem side_le67 (h : BalanceInputs rt S σ0 a m0) (s : Nat) : (sideBs a s).length ≤ 67 := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := h.bounded
  unfold sideBs maxSideBlocks at *
  rcases s with _ | _ | s <;>
    simp [sidesOf, frameworkPush, frameworkPull] <;> omega

omit [Kraken.Labels] in
theorem lbsUp_mem {s b : Nat} (hb : b ≤ (sideBs a s).length) {x : LeafBlock} (hx : x ∈ lbsUp a s b) :
    ∃ t c, t ≤ s ∧ c < (sideBs a t).length ∧ x = lbOf a t c := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨t, c, (List.mem_range.mp ht).le, List.mem_range.mp hc, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨s, c, le_refl _, Nat.lt_of_lt_of_le (List.mem_range.mp hc) hb, rfl⟩

/-- **The number of `LeafBlock`s** of three sides: at most `201`. -/
theorem lbsUp_length_le (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hs : s < 3) (hb : b ≤ (sideBs a s).length) :
    (lbsUp a s b).length ≤ 201 := by
  have h0 := side_le67 h 0
  have h1 := side_le67 h 1
  have h2 := side_le67 h 2
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
    simp [lbsUp, lbsSide, List.range_succ] <;> omega

/-- **The bounds on the `LeafBlock`s**: `kappa` below 64, at most `2 ^ 40` terms. -/
theorem lbsUp_ok (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hb : b ≤ (sideBs a s).length) :
    ∀ x ∈ lbsUp a s b, x.kappa < 64 ∧ x.terms.size ≤ 2 ^ 40 := by
  intro x hx
  obtain ⟨t, c, -, hc, rfl⟩ := lbsUp_mem hb hx
  refine ⟨(kappas_bounded h.bounded _ (sideBs_mem a t)).1 _ (by rw [blkOf_getElem hc]; exact List.getElem_mem hc), ?_⟩
  refine (termsAt_size h hc _ le_rfl).trans ((Nat.mul_le_mul_right _ (blkOf_ok h hc).1).trans (by decide))

/-- **The publics' columns fit a `usize`**: numbered from the columns' count. -/
theorem publics_lt (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hb : b < (sideBs a s).length)
    {c : Coord} (hc : c ∈ (blkOf a s b).coords) : ∀ p ∈ (toLC c).publics, a.cols.length + p < 2 ^ 64 := fun p hp => by
  have := ((blkOf_ok h hb).2 c hc).2.2 p hp
  have hnw := h.inputsAt.2.2.2.2.2.2.1.1
  unfold NoWrap at hnw
  omega

end

end

end ProverAsm.Bus.X64.Balance.Steps
