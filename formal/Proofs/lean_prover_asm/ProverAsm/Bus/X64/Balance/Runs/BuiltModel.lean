module

public import ProverAsm.Bus.X64.Balance.CutState
public import ProverAsm.Bus.X64.Balance.Build.CoordL
import ProverAsm.Bus.X64.Balance.Bounded
import ProverAsm.Model.Bus.Leaves.Stack
import ProverAsm.Heavy

/-!
# The sides' `LeafBlock`s, one after the other

`build_leaves` makes them in the order of `lbsOf`: side by side, block by block, coordinate by coordinate.

- `termsOf`: the terms and the constant of a block after its first `i` coordinates. `lbAt`: the `LeafBlock` of a block. `front a s l b`: those of the sides before `l` and of the first `b` blocks of side `l`; `front_all`: of all.
- `sumK`: the leaves of a side's first blocks. `lenOf_eq`, `offs_le`: the side's number of leaves, and that each block ends within it.
- `terms_size`, `coords_le`, `coords_fine`: what `push_terms` asks of a coordinate.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Balance.Decompose (push pull count sideBlks sideLay sideBeta)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term pushTerms addTerm pushPiece Coord.pieces)
open ProverAsm.Model.Bus.Balance (Block Coord)
open LeanVM.Parameters (E)

public section

/-! ## The coordinates of the two models -/

mutual
theorem toLC_eq : ∀ c : Coord, toLC c = ProverAsm.Model.Bus.Leaves.ofBalance c
  | .const _ | .col _ | .scaled _ _ | .prod _ _ _ | .index | .publicCol _ => rfl
  | .sum cs => by rw [toLC, ProverAsm.Model.Bus.Leaves.ofBalance, toLCs_eq cs]

theorem toLCs_eq : ∀ cs : List Coord, toLCs cs = ProverAsm.Model.Bus.Leaves.ofBalanceList cs
  | [] => rfl
  | c :: cs => by rw [toLCs, ProverAsm.Model.Bus.Leaves.ofBalanceList, toLC_eq c, toLCs_eq cs]
end

/-! ## The blocks -/

/-- Block `b` of side `l`. -/
@[expose] def blkAt (a : BalanceArgs) (l b : Nat) : Block := (sideBlks a l).getD b default

/-- **The terms and the constant** of block `b` of side `l` after its first `i` coordinates. -/
@[expose] def termsOf (a : BalanceArgs) (s : BusState) (l b i : Nat) : Array Term × E :=
  ((blkAt a l b).coords.zipIdx.take i).foldl (fun st ci ↦ pushTerms a.cols.length ((Decompose.sideW s.w l).getD ci.2 0) (toLC ci.1) st) (#[], sideBeta s.beta l)

/-- The `LeafBlock` of block `b` of side `l`. -/
@[expose] def lbAt (a : BalanceArgs) (s : BusState) (l b : Nat) : LeafBlock :=
  ⟨l, (sideLay a l).offsets.getD b 0, (blkAt a l b).kappa, (blkAt a l b).rows, (termsOf a s l b (blkAt a l b).coords.length).2, (termsOf a s l b (blkAt a l b).coords.length).1, false⟩

/-- **The `LeafBlock`s of the sides before `l` and of the first `b` blocks of side `l`.** -/
@[expose] def front (a : BalanceArgs) (s : BusState) (l b : Nat) : List LeafBlock :=
  ((List.range l).flatMap fun i ↦ (List.range (sideBlks a i).length).map (lbAt a s i)) ++ (List.range b).map (lbAt a s l)

theorem termsOf_zero (a : BalanceArgs) (s : BusState) (l b : Nat) : termsOf a s l b 0 = (#[], sideBeta s.beta l) := rfl

theorem termsOf_succ (a : BalanceArgs) (s : BusState) (l b : Nat) {i : Nat} (h : i < (blkAt a l b).coords.length) :
    termsOf a s l b (i + 1) = pushTerms a.cols.length ((Decompose.sideW s.w l).getD i 0) (toLC (blkAt a l b).coords[i]) (termsOf a s l b i) := by
  have h' : i < (blkAt a l b).coords.zipIdx.length := by rw [List.length_zipIdx]; exact h
  rw [termsOf, List.take_succ_eq_append_getElem h', List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_zipIdx, Nat.zero_add]
  rfl

theorem front_succ (a : BalanceArgs) (s : BusState) (l b : Nat) : front a s l (b + 1) = front a s l b ++ [lbAt a s l b] := by
  rw [front, List.range_succ, List.map_append, ← List.append_assoc]; rfl

theorem front_next (a : BalanceArgs) (s : BusState) (l : Nat) : front a s (l + 1) 0 = front a s l (sideBlks a l).length := by
  rw [front, List.range_succ, List.flatMap_append]
  simp [front]

theorem front_zero (a : BalanceArgs) (s : BusState) : front a s 0 0 = [] := rfl

theorem offs_eq (a : BalanceArgs) {l : Nat} (hl : l < 3) : (sideLay a l).offsets = (LeanVM.Protocol.Verifier.stackOffsets ((sideBlks a l).map (·.kappa))).1 := match l, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem side_eq (pub l : Nat) (bs : List Block) (offs : List Nat) (W : Array E) (w : List E) (hW : ∀ i, W.getD i 0 = w.getD i 0) (β : E) :
    ((bs.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock).zipIdx.map fun bb ↦ ProverAsm.Model.Bus.Leaves.leafBlock pub l (offs.getD bb.2 0) W β bb.1) =
      (List.range bs.length).map fun b ↦ let blk := bs.getD b default
        let T := (blk.coords.zipIdx.take blk.coords.length).foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) (toLC ci.1) st) (#[], β)
        (⟨l, offs.getD b 0, blk.kappa, blk.rows, T.2, T.1, false⟩ : LeafBlock) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < bs.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add, List.getD_eq_getElem _ _ hi, ProverAsm.Model.Bus.Leaves.leafBlock, ProverAsm.Model.Bus.Leaves.ofBalanceBlock]
  have e : ∀ cs : List Coord, (cs.map ProverAsm.Model.Bus.Leaves.ofBalance).zipIdx.foldl (fun st ci ↦ pushTerms pub (W.getD ci.2 0) ci.1 st) (#[], β) =
      (cs.zipIdx.take cs.length).foldl (fun st ci ↦ pushTerms pub (w.getD ci.2 0) (toLC ci.1) st) (#[], β) := fun cs ↦ by
    rw [List.take_of_length_le (by simp), List.zipIdx_map, List.foldl_map]
    congr 1
    funext st ci
    rw [hW, toLC_eq]
    rfl
  rw [e]

theorem count_weights_eq (i : Nat) : (ProverAsm.Model.Bus.Leaves.countWeights).getD i 0 = ProverAsm.Model.Bus.Balance.countWeights.getD i 0 := by
  by_cases h : i < 16
  · revert i; decide +kernel
  · rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_eq_none (by simp [ProverAsm.Model.Bus.Leaves.countWeights, LeanVM.Protocol.Verifier.busBits]; omega),
      List.getElem?_eq_none (by have : ProverAsm.Model.Bus.Balance.countWeights.length = 16 := by decide +kernel
                                omega)]

/-- **All of them.** -/
theorem front_all (a : BalanceArgs) (s : BusState) : front a s 3 0 = lbsOf a s := by
  have hw : ∀ i, (s.w.toArray).getD i 0 = s.w.getD i 0 := fun i ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [lbsOf, sidesM, ProverAsm.Model.Bus.Leaves.busSides, ProverAsm.Model.Bus.Leaves.leafBlocks]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add]
  rw [side_eq _ _ (push a) _ _ s.w hw, side_eq _ _ (pull a) _ _ s.w hw, side_eq _ _ (count a) _ _ _ count_weights_eq]
  simp only [front, List.range_zero, List.map_nil, List.append_nil, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  all_goals
    refine List.map_congr_left fun b _ ↦ ?_
    unfold lbAt
    rw [offs_eq _ (by decide)]
    simp only [ProverAsm.Model.Bus.Leaves.layout, List.map_map]
    rfl

/-! ## The leaves of a side -/

/-- The leaves of the first `i` blocks of side `l`. -/
@[expose] def sumK (a : BalanceArgs) (l : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sumK a l i + 2 ^ (blkAt a l i).kappa

theorem sumK_eq (a : BalanceArgs) (l : Nat) : ∀ i ≤ (sideBlks a l).length, sumK a l i = (((sideBlks a l).take i).map fun b ↦ 2 ^ b.kappa).sum
  | 0, _ => rfl
  | i + 1, h => by
    have hi : i < (sideBlks a l).length := h
    rw [sumK, sumK_eq a l i (by omega), List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, blkAt, List.getD_eq_getElem _ _ hi]
    simp

theorem sumK_all (a : BalanceArgs) (l : Nat) : sumK a l (sideBlks a l).length = ((sideBlks a l).map fun b ↦ 2 ^ b.kappa).sum := by rw [sumK_eq a l _ (Nat.le_refl _), List.take_length]

theorem lenOf_eq (a : BalanceArgs) (s : BusState) {l : Nat} (hl : l < 3) : lenOf a s l = if (sideBlks a l).length = 0 then 1 else sumK a l (sideBlks a l).length := by
  have key : ∀ bs : List Block, ∀ x, ProverAsm.Model.Bus.Leaves.sideLen (bs.map ProverAsm.Model.Bus.Leaves.ofBalanceBlock, x) = if bs.length = 0 then 1 else (bs.map fun b ↦ 2 ^ b.kappa).sum := fun bs x ↦ by
    unfold ProverAsm.Model.Bus.Leaves.sideLen
    cases bs with
    | nil => rfl
    | cons b bs => simp [ProverAsm.Model.Bus.Leaves.ofBalanceBlock, Function.comp_def]
  rw [sumK_all]
  match l, hl with
  | 0, _ => exact key (push a) _
  | 1, _ => exact key (pull a) _
  | 2, _ => exact key (count a) _

/-- **Each block ends within its side.** -/
theorem offs_le (a : BalanceArgs) {l b : Nat} (hl : l < 3) (hb : b < (sideBlks a l).length) : (sideLay a l).offsets.getD b 0 + 2 ^ (blkAt a l b).kappa ≤ sumK a l (sideBlks a l).length := by
  have h := ProverAsm.Model.Bus.Leaves.off_add_le_total ((sideBlks a l).map (·.kappa)) (b := b) (by rw [List.length_map]; exact hb)
  rw [sumK_all, offs_eq a hl]
  simpa [ProverAsm.Model.Bus.Leaves.off, ProverAsm.Model.Bus.Leaves.total, ProverAsm.Model.Bus.Leaves.kOf, blkAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Function.comp_def] using h

section
variable {a : BalanceArgs} {n : Nat}

theorem side_mem {l : Nat} (hl : l < 3) : sideBlks a l ∈ [(sidesOf a.L).1, (sidesOf a.L).2.1, (sidesOf a.L).2.2] := match l, hl with
  | 0, _ => List.mem_cons_self
  | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self
  | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem blkAt_mem {l b : Nat} (hb : b < (sideBlks a l).length) : blkAt a l b ∈ sideBlks a l := by
  rw [blkAt, List.getD_eq_getElem _ _ hb]; exact List.getElem_mem _

theorem blk_kappa_le (hB : LayoutBounded a.L) {l b : Nat} (hl : l < 3) (hb : b < (sideBlks a l).length) : (blkAt a l b).kappa ≤ 30 := (sides_small hB _ (side_mem hl)).1 _ (blkAt_mem hb)

theorem side_len (hB : LayoutBounded a.L) {l : Nat} (hl : l < 3) : (sideBlks a l).length ≤ 67 := (sides_small hB _ (side_mem hl)).2

theorem sumK_lt (hB : LayoutBounded a.L) {l : Nat} (hl : l < 3) : sumK a l (sideBlks a l).length < 2 ^ 40 := by
  have h := sum_pow_le (sideBlks a l) (sides_small hB _ (side_mem hl)).1
  rw [sumK_all]
  have := Nat.mul_le_mul_right (2 ^ 30) (side_len hB hl)
  omega

theorem front_length_le (hB : LayoutBounded a.L) (s : BusState) {l b : Nat} (hl : l < 3) (hb : b ≤ (sideBlks a l).length) : (front a s l b).length ≤ 201 := by
  have h0 := side_len hB (l := 0) (by decide)
  have h1 := side_len hB (l := 1) (by decide)
  have h2 := side_len hB (l := 2) (by decide)
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · simp [front]; omega
  · simp [front]; omega
  · simp [front, show List.range 2 = [0, 1] from rfl]; omega

/-! ## The coordinates -/

/-- What the coordinates of a side's blocks are: an atom or a `Sum` of few atoms. -/
@[expose] def FewAtoms (c : Coord) : Prop := CAtom c ∨ ∃ cs, c = .sum cs ∧ (∀ c' ∈ cs, CAtom c') ∧ cs.length ≤ 2 ^ 20

theorem atom_pieces (p : Nat) : ∀ c : Coord, CAtom c → (Coord.pieces p (toLC c)).length = 1
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .publicCol _, _ => rfl

theorem atoms_pieces (p : Nat) : ∀ cs : List Coord, (∀ c ∈ cs, CAtom c) → (ProverAsm.Model.Bus.Leaves.Coord.piecesList p (toLCs cs)).length = cs.length
  | [], _ => rfl
  | c :: cs, h => by
    rw [toLCs, ProverAsm.Model.Bus.Leaves.Coord.piecesList, List.length_append, atom_pieces p c (h c List.mem_cons_self), atoms_pieces p cs fun c hc ↦ h c (List.mem_cons_of_mem _ hc), List.length_cons]
    omega

theorem FewAtoms.pieces {c : Coord} (h : FewAtoms c) (p : Nat) : (Coord.pieces p (toLC c)).length ≤ 2 ^ 20 := by
  rcases h with h | ⟨cs, rfl, h1, h2⟩
  · rw [atom_pieces p c h]; decide
  · show (ProverAsm.Model.Bus.Leaves.Coord.piecesList p (toLCs cs)).length ≤ _
    rw [atoms_pieces p cs h1]; exact h2

/-- An atom that a table's coordinate has. -/
private def TAtom : Coord → Prop
  | .sum _ | .index | .publicCol _ => False
  | _ => True

private theorem TAtom.atom {c : Coord} (h : TAtom c) : CAtom c := by cases c <;> trivial

private theorem TAtom.publics {c : Coord} (h : TAtom c) : (toLC c).publics = [] := by cases c <;> first | rfl | exact h.elim

private theorem TAtom.offset (base : Nat) {c : Coord} (h : TAtom c) : TAtom (ProverAsm.Model.Bus.Balance.offsetAtom base c) := by cases c <;> trivial

private theorem publics_atoms : ∀ cs : List Coord, (∀ c ∈ cs, TAtom c) → ProverAsm.Model.Bus.Leaves.Coord.publicsList (toLCs cs) = []
  | [], _ => rfl
  | c :: cs, h => by rw [toLCs, ProverAsm.Model.Bus.Leaves.Coord.publicsList, (h c List.mem_cons_self).publics, publics_atoms cs fun c hc ↦ h c (List.mem_cons_of_mem _ hc), List.append_nil]

private theorem form_shape (f : LeanVM.Protocol.Verifier.Form) :
    TAtom (ProverAsm.Model.Bus.Balance.coordOfForm f) ∨ ∃ cs, ProverAsm.Model.Bus.Balance.coordOfForm f = .sum cs ∧ (∀ c ∈ cs, TAtom c) ∧ cs.length ≤ f.terms.length := by
  unfold ProverAsm.Model.Bus.Balance.coordOfForm
  dsimp only
  split
  · rename_i t heq
    have ht : t ∈ _ := heq ▸ List.mem_singleton_self t
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    refine .inl ?_
    split <;> (try split) <;> trivial
  · refine .inr ⟨_, rfl, fun c hc ↦ ?_, by rw [List.length_map]; exact List.length_filter_le _ _⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hc
    split <;> (try split) <;> trivial

private theorem form_few (base : Nat) {f : LeanVM.Protocol.Verifier.Form} (hf : f.terms.length ≤ 2 ^ 20) :
    FewAtoms (ProverAsm.Model.Bus.Balance.offsetCoord base (ProverAsm.Model.Bus.Balance.coordOfForm f)) ∧ (toLC (ProverAsm.Model.Bus.Balance.offsetCoord base (ProverAsm.Model.Bus.Balance.coordOfForm f))).publics = [] := by
  rcases form_shape f with h | ⟨cs, h, h1, h2⟩
  · have e : ProverAsm.Model.Bus.Balance.offsetCoord base (ProverAsm.Model.Bus.Balance.coordOfForm f) = ProverAsm.Model.Bus.Balance.offsetAtom base (ProverAsm.Model.Bus.Balance.coordOfForm f) := by
      revert h
      cases ProverAsm.Model.Bus.Balance.coordOfForm f <;> intro h <;> first | rfl | exact h.elim
    rw [e]
    exact ⟨.inl (h.offset base).atom, (h.offset base).publics⟩
  · rw [h]
    have h3 : ∀ c ∈ cs.map (ProverAsm.Model.Bus.Balance.offsetAtom base), TAtom c := fun c hc ↦ by
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact (h1 c0 hc0).offset base
    exact ⟨.inr ⟨_, rfl, fun c hc ↦ (h3 c hc).atom, by rw [List.length_map]; omega⟩, publics_atoms _ h3⟩

private theorem schema_few {heights rows : List Nat} {b : LeanVM.Protocol.Verifier.BusBlock}
    (hb : b ∈ (LeanVM.Protocol.Verifier.busBlocks heights rows).1 ++ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.1 ++ (LeanVM.Protocol.Verifier.busBlocks heights rows).2.2) :
    ∀ f ∈ b.coordinates, f.terms.length ≤ 2 ^ 20 := by
  have hT : ∀ t ∈ LeanVM.Protocol.Verifier.tables, ∀ c ∈ t.flushes.push ++ t.flushes.pull, ∀ f ∈ c, f.terms.length ≤ 2 ^ 20 := fun t ht c hc f hf ↦ by
    have h1 : f.terms.length ≤ formsTerms c := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hf)
    have h2 : formsTerms c ≤ ((t.flushes.push ++ t.flushes.pull).map formsTerms).sum := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hc)
    have h3 : schemaTerms t ≤ (LeanVM.Protocol.Verifier.tables.map schemaTerms).sum := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem ht)
    have h4 := schema_terms_le
    unfold schemaTerms at h3
    unfold schemaTerms at h4
    omega
  simp only [LeanVM.Protocol.Verifier.busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) | ⟨⟨t, h, n⟩, ht, l, _, rfl⟩
  · exact hT t (List.of_mem_zip ht).1 c (List.mem_append_left _ hc)
  · exact hT t (List.of_mem_zip ht).1 c (List.mem_append_right _ hc)
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact Nat.le_trans (Nat.le_of_eq (show _ = 1 from rfl)) (by decide)

/-- **Each coordinate of a side's block**: few atoms, and its columns of the bytecode are among sixteen. -/
theorem coords_fine (hb : LayoutBuilt a.L n) {l b : Nat} (hl : l < 3) (hbl : b < (sideBlks a l).length) : ∀ c ∈ (blkAt a l b).coords, FewAtoms c ∧ ∀ s ∈ (toLC c).publics, s < 16 := by
  obtain ⟨⟨hs, rs, hB⟩, -⟩ := hb
  have htab : ∀ bb ∈ a.L.push ++ a.L.pull ++ a.L.count, ∀ c ∈ (ProverAsm.Model.Bus.Balance.tableBlock bb).coords, FewAtoms c ∧ ∀ s ∈ (toLC c).publics, s < 16 := fun bb hbb c hc ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    have hlen := schema_few (heights := hs) (rows := rs) (b := bb) (by rw [hB]; exact hbb) f hf
    have h := form_few (LeanVM.Protocol.Verifier.globalColumnBases.getD bb.owner 0) (f := ⟨(ProverAsm.Model.Layout.Verifier.FormRs.ofForm f).terms⟩) (by
      rw [(ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).length_eq]; exact hlen)
    exact ⟨h.1, fun s hs ↦ absurd (h.2 ▸ hs) List.not_mem_nil⟩
  have atom : ∀ c : Coord, CAtom c → (∀ s, c = .publicCol s → s < 16) → FewAtoms c ∧ ∀ s ∈ (toLC c).publics, s < 16 := fun c hc hp ↦ ⟨.inl hc, fun s hs ↦ by
    cases c <;> first | exact absurd hs List.not_mem_nil | exact hc.elim | exact hp s (congrArg _ (List.mem_singleton.mp hs).symm)⟩
  have hbc : ∀ lb (cnt : Coord), CAtom cnt → (∀ s, cnt ≠ .publicCol s) → ∀ c ∈ (ProverAsm.Model.Bus.Balance.bytecodeBlock lb cnt).coords, FewAtoms c ∧ ∀ s ∈ (toLC c).publics, s < 16 := fun lb cnt h1 h2 c hc ↦ by
    simp only [ProverAsm.Model.Bus.Balance.bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | rfl | ⟨x, hx, rfl⟩
    · exact atom _ trivial fun _ h ↦ by cases h
    · exact atom _ trivial fun _ h ↦ by cases h
    · exact atom _ h1 fun s h ↦ absurd h (h2 s)
    · refine atom _ trivial fun s h ↦ ?_
      injection h with h
      have hx : x ∈ List.range' 3 13 := hx
      have := (List.mem_range'_1.mp hx).2
      omega
  have hm := blkAt_mem hbl
  have small : ∀ c : Coord, CAtom c → (∀ s, c ≠ .publicCol s) → FewAtoms c ∧ ∀ s ∈ (toLC c).publics, s < 16 := fun c h1 h2 ↦ atom c h1 fun s h ↦ absurd h (h2 s)
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · rcases List.mem_append.mp (show blkAt a 0 b ∈ _ ++ _ from hm) with hm | hm
    · simp only [ProverAsm.Model.Bus.Balance.frameworkPush, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm <;> rw [hm]
      · intro c hc
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact small _ trivial fun _ h ↦ by cases h
      · intro c hc
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact small _ trivial fun _ h ↦ by cases h
      · exact hbc _ _ trivial fun _ h ↦ by cases h
    · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp hm
      rw [← h2]
      exact htab bb (List.mem_append_left _ (List.mem_append_left _ h1))
  · rcases List.mem_append.mp (show blkAt a 1 b ∈ _ ++ _ from hm) with hm | hm
    · simp only [ProverAsm.Model.Bus.Balance.frameworkPull, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm <;> rw [hm]
      · intro c hc
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact small _ trivial fun _ h ↦ by cases h
      · intro c hc
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact small _ trivial fun _ h ↦ by cases h
      · exact hbc _ _ trivial fun _ h ↦ by cases h
    · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp hm
      rw [← h2]
      exact htab bb (List.mem_append_left _ (List.mem_append_right _ h1))
  · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp (show blkAt a 2 b ∈ _ from hm)
    rw [← h2]
    exact htab bb (List.mem_append_right _ h1)

/-- A block has at most sixteen coordinates. -/
theorem coords_le (hB : LayoutBounded a.L) {l b : Nat} (hl : l < 3) (hb : b < (sideBlks a l).length) : (blkAt a l b).coords.length ≤ 16 := by
  have hm := blkAt_mem hb
  have htab : ∀ bb ∈ a.L.push ++ a.L.pull ++ a.L.count, (ProverAsm.Model.Bus.Balance.tableBlock bb).coords.length ≤ 16 := fun bb hbb ↦ by
    have := hB.2.2.2.2.2.2.2.2.2 bb hbb
    rw [show (ProverAsm.Model.Bus.Balance.tableBlock bb).coords.length = bb.coordinates.length from List.length_map _]
    exact this
  have hbc : ∀ lb (cnt : Coord), (ProverAsm.Model.Bus.Balance.bytecodeBlock lb cnt).coords.length ≤ 16 := fun lb cnt ↦ by
    simp [ProverAsm.Model.Bus.Balance.bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full, LeanVM.Protocol.Verifier.busBits]
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · rcases List.mem_append.mp (show blkAt a 0 b ∈ _ ++ _ from hm) with hm | hm
    · simp only [ProverAsm.Model.Bus.Balance.frameworkPush, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm <;> rw [hm]
      · exact Nat.le_add_left 3 13
      · exact Nat.le_add_left 6 10
      · exact hbc _ _
    · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp hm
      rw [← h2]
      exact htab bb (List.mem_append_left _ (List.mem_append_left _ h1))
  · rcases List.mem_append.mp (show blkAt a 1 b ∈ _ ++ _ from hm) with hm | hm
    · simp only [ProverAsm.Model.Bus.Balance.frameworkPull, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm <;> rw [hm]
      · exact Nat.le_add_left 3 13
      · exact Nat.le_add_left 6 10
      · exact hbc _ _
    · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp hm
      rw [← h2]
      exact htab bb (List.mem_append_left _ (List.mem_append_right _ h1))
  · obtain ⟨bb, h1, h2⟩ := List.mem_map.mp (show blkAt a 2 b ∈ _ from hm)
    rw [← h2]
    exact htab bb (List.mem_append_right _ h1)

/-! ## The number of terms -/

private theorem addTerm_size (ts : Array Term) (t : Term) : (addTerm ts t).size ≤ ts.size + 1 := by
  unfold addTerm
  split
  · dsimp only
    split
    · unfold ProverAsm.Model.Bus.Leaves.swapRemove
      split <;> simp <;> omega
    · simp
  · simp

private theorem pieces_size (w : E) : ∀ (ps : List ProverAsm.Model.Bus.Leaves.Piece) (st : Array Term × E), (ps.foldl (pushPiece w) st).1.size ≤ st.1.size + ps.length
  | [], _ => Nat.le_refl _
  | p :: ps, st => by
    have h := pieces_size w ps (pushPiece w st p)
    have h1 : (pushPiece w st p).1.size ≤ st.1.size + 1 := by
      match p with
      | .const _ => exact Nat.le_succ _
      | .term _ none => exact addTerm_size _ _
      | .term _ (some _) => exact addTerm_size _ _
    rw [List.foldl_cons, List.length_cons]
    omega

/-- A block has few terms at each of its coordinates. -/
theorem terms_size (hb : LayoutBuilt a.L n) (s : BusState) {l b : Nat} (hl : l < 3) (hbl : b < (sideBlks a l).length) : ∀ i ≤ (blkAt a l b).coords.length, (termsOf a s l b i).1.size ≤ i * 2 ^ 20
  | 0, _ => Nat.le_refl _
  | i + 1, h => by
    have h1 := terms_size hb s hl hbl i (by omega)
    have h2 := (coords_fine hb hl hbl _ (List.getElem_mem (show i < (blkAt a l b).coords.length from h))).1.pieces a.cols.length
    rw [termsOf_succ a s l b h, pushTerms]
    have h3 := pieces_size ((Decompose.sideW s.w l).getD i 0) (Coord.pieces a.cols.length (toLC (blkAt a l b).coords[i])) (termsOf a s l b i)
    omega

end

end

end ProverAsm.Bus.X64.Balance.CutState
