import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesCutBytes
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverAsm.Heavy

/-!
# What the bytes of `TablesCutBytes.lean` say

- `inputs_in`: the six inputs of the table sumcheck, as the code's loop makes them;
- `claims_in`, `point_in`, `forms_in`: the bus's result, in the frame of `prove_execution`;
- `free_in`: what the drop of that result frees.
-/

namespace ProverAsm.Witness.TablesCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## What a memory with the bytes holds -/

section
variable {d : DataMem} {W : Witness} {a : BalanceArgs} {s : BusState} {xi : E} {own : List (BitVec 64 × Nat)}

theorem es_in {p : BitVec 64} {n : Nat} {xs : List E} (h : HoldsAt d p (pad n (es xs))) (hw : p.toNat + 24 * xs.length ≤ 2 ^ 64) : EsAt d p xs := ⟨noWrap_of hw, pad_at h⟩

theorem prods_in {p : BitVec 64} {n : Nat} {l : List (Nat × Nat × E)} (h : HoldsAt d p (pad n (prodB l))) (hw : p.toNat + 40 * l.length ≤ 2 ^ 64) (hl : ∀ x ∈ l, x.1 < 2 ^ 64 ∧ x.2.1 < 2 ^ 64) : ProdsAt d p l := by
  refine ⟨noWrap_of hw, fun i hi ↦ ?_⟩
  have g := chunks_at (s := 40) _ (fun _ _ ↦ by rw [List.length_append, List.length_append, length_w, length_w]; rfl) (pad_at h) i hi
  rw [List.getD_eq_getElem _ _ hi] at g
  obtain ⟨h1, h2⟩ := hl _ (List.getElem_mem hi)
  obtain ⟨g12, g3⟩ := holdsAt_append g
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [length_w] at g2
  rw [List.length_append, length_w, length_w] at g3
  have e : ∀ k, off p (40 * i + k) = off p (40 * i) + BitVec.ofNat 64 k := fun k ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e 8, e 16]
  exact ⟨⟨h1, g1⟩, ⟨h2, g2⟩, g3⟩

/-- The drop of a `Vec` frees its buffer. -/
theorem free_hdr [Kraken.Labels] {p ptr : BitVec 64} {cap n : Nat} (h : VecAt d p ptr n ∧ UsizeAt d p cap) (hc : 0 < cap) : vecFree d p = [ptr] ∧ ptrOf d p 1 = ptr ∧ fieldOf d p 2 = n := by
  obtain ⟨⟨-, -, h1, h2, -⟩, h0⟩ := h
  refine ⟨?_, ?_, fieldOf_of_usizeAt h2⟩
  · rw [vecFree_at (ProverAsm.Bus.X64.wordAt_of_usizeAt h0) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1), ite_eq_right (by omega)]
  · unfold ptrOf
    rw [fieldOf_of_usizeAt (d := d) (a := p) (k := 1) h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ### The inputs -/

/-- The loop's data of the stretch before, whose sums are the inputs. -/
abbrev loopP (a : BalanceArgs) (s : BusState) (xi : E) (b : LiveBlocks) : LoopIn := busLoop a s xi (fun _ ↦ 0) b 0

theorem widP (b : LiveBlocks) : inputBlocks (loopP a s xi b) gP 6 = inputsB := rfl

/-- A word of an array of elements of twelve words. -/
theorem word12 {p : BitVec 64} {f : Nat → List Nat} (h : HoldsAt d p (chunks 6 fun t ↦ (f t).flatMap w)) (hf : ∀ t, (f t).length = 12) {t i v : Nat} (ht : t < 6) (hi : i < 12) (hv : (f t).getD i 0 = v) (hlt : v < 2 ^ 64) : WordAt d (p + BitVec.ofNat 64 (96 * t + 8 * i)) 8 v := by
  have arr := chunks_at (s := 96) 6 (fun t _ ↦ by rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ 8) fun _ _ ↦ length_w _, List.map_const', List.sum_replicate, hf]; rfl) h t ht
  refine ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Witness.LayoutBuild.usz_ws arr i v (by rw [hf]; exact hi) ?_ (by rw [List.getD_eq_getElem _ _ (by rw [hf]; exact hi)] at hv; exact hv) hlt)
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem inputW_form (a : BalanceArgs) (s : BusState) (xi : E) (t : Nat) {i : Nat} (hi : i < 9) :
    (inputW a s xi t).getD i 0 = ((formWords (widthOf t) (cpP t) capN (ppP t) (inputForm a s xi t).prods.length (inputForm a s xi t).constant).getD i 0).toNat := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

theorem inputs_in (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) (H : ∀ e ∈ inputE a s xi, HoldsAt d e.1 e.2.2) {b : LiveBlocks} (hb : b.slices = aSlices) : Done (loopP a s xi b) aIn gP 6 d := by
  intro t ht
  have at' : ∀ {e : Ent}, e ∈ [(cpP t, 24 * widthOf t, es (inputForm a s xi t).coeffs.toList), (ppP t, 40 * capN, pad (40 * capN) (prodB (inputForm a s xi t).prods))] → HoldsAt d e.1 e.2.2 := fun he ↦
    H _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, he⟩))
  obtain ⟨⟨h1, h2⟩, h3⟩ := input_ok (xi := xi) h hL hs ht
  obtain ⟨⟨c1, c2, c3⟩, p1, p2, p3⟩ := buf_ok t ht
  have hw := (widths_ok t ht).2.2.2
  have hN : capN = 1600 := rfl
  have tau : a.L.tableLogHeights.getD t 0 < 2 ^ 64 := by
    rw [hL, h.heights]
    exact Nat.lt_of_le_of_lt (heights0 t ht).1 (by decide)
  have wd : ∀ {i v : Nat}, i < 12 → (inputW a s xi t).getD i 0 = v → v < 2 ^ 64 → WordAt d (aIn + BitVec.ofNat 64 (96 * t + 8 * i)) 8 v := fun hi hv hlt ↦ word12 (f := inputW a s xi) (H _ List.mem_cons_self) (fun _ ↦ rfl) ht hi hv hlt
  refine ⟨⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show (loopP a s xi b).sum t 2 = inputForm a s xi t from busLoop_sum ..]
    exact wd (by omega) (inputW_form a s xi t hi) (BitVec.isLt _)
  · refine wd (i := 9) (by decide) ?_ (BitVec.isLt _)
    show (off aSlices (16 * globalColumnBases.getD t 0)).toNat = _
    rw [← hb]
    rfl
  · refine wd (i := 10) (by decide) ?_ (BitVec.isLt _)
    show widthOf t = (BitVec.ofNat 64 (widthOf t)).toNat
    rw [BitVec.toNat_ofNat]
    omega
  · refine wd (i := 11) (by decide) ?_ (BitVec.isLt _)
    show a.L.tableLogHeights.getD t 0 = (BitVec.ofNat 64 (a.L.tableLogHeights.getD t 0)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tau]
  · rw [show (loopP a s xi b).sum t 2 = inputForm a s xi t from busLoop_sum ..]
    have hP : prodN = 250 := rfl
    have b1 : EsAt d (cpP t) (inputForm a s xi t).coeffs.toList := ⟨noWrap_of (by rw [Array.length_toList, h1]; omega), at' (e := (cpP t, 24 * widthOf t, es (inputForm a s xi t).coeffs.toList)) List.mem_cons_self⟩
    have b2 : ProdsAt d (ppP t) (inputForm a s xi t).prods :=
      prods_in (at' (e := (ppP t, 40 * capN, pad (40 * capN) (prodB (inputForm a s xi t).prods))) (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) fun x hx ↦ by have := h2 x hx; omega
    exact {
      coeffs := b1
      prods := b2
      fits := Nat.le_trans h3 (show 3 * 250 ≤ 1600 by decide)
      cap := by show 40 * 1600 < 2 ^ 63; decide
      cptr := ⟨fun h0 ↦ by rw [show cpP t = 0 from h0] at c2; exact absurd c2 (by decide), c1⟩
      pptr := ⟨fun h0 ↦ by rw [show ppP t = 0 from h0] at p2; exact absurd p2 (by decide), p1⟩ }

/-! ### The bus's result -/

theorem uP_held {i : Nat} (hi : i < 46) (ho : ∀ b ∈ busB, b ∈ own) {n : Nat} (hn : n ≤ uN) : Held own (uP i) n := .inr ⟨_, ho _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))), rfl, hn⟩

/-- A `Vec` of scalars with its buffer in a block. -/
theorem vecE_in {p : BitVec 64} {i : Nat} {xs : List E} (hi : i < 46) (h1 : HoldsAt d p (hdr 2730 (uP i) xs.length)) (h2 : HoldsAt d (uP i) (pad uN (es xs))) (hl : xs.length ≤ 2730) (ho : ∀ b ∈ busB, b ∈ own) :
    VecEAt d p (uP i) xs ∧ Held own (uP i) (24 * xs.length) ∧ UsizeAt d p 2730 := by
  have hN : uN = 65520 := rfl
  obtain ⟨k1, k2⟩ := uP_ok hi
  have := uP_at hi
  obtain ⟨g1, g2⟩ := vecAt_of h1 ⟨hl, by decide, k1, k2⟩
  exact ⟨⟨g1, es_in h2 (by omega)⟩, uP_held hi ho (by omega), g2⟩

section
variable (H : ∀ e ∈ busE a s, HoldsAt d e.1 e.2.2)
include H

theorem side_mem {l : Nat} (hl : l < 3) {e : Ent} (he : e ∈ (fA (528 + 24 * l), 24, hdr 910 (uP (7 + 13 * l)) 6) :: (uP (7 + 13 * l), uN, pad uN (chunks 6 fun t ↦ formB (uP (8 + 13 * l + 2 * t)) (uP (9 + 13 * l + 2 * t)) (sideForm a s l t))) ::
      (List.range 6).flatMap fun t ↦ [(uP (8 + 13 * l + 2 * t), uN, pad uN (es (sideForm a s l t).coeffs.toList)), (uP (9 + 13 * l + 2 * t), uN, pad uN (prodB (sideForm a s l t).prods))]) : HoldsAt d e.1 e.2.2 :=
  H _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, he⟩)))

theorem head_mem {e : Ent} (i : Nat) (he : [(fA 480, 24, hdr 1170 (uP 0) 5), (fA 504, 24, hdr 2730 (uP 6) busD), (uP 0, uN, pad uN (chunks 5 fun i ↦ claimB (uP (1 + i)) (claimP a s i))), (uP 6, uN, pad uN (es s.point))][i]? = some e) : HoldsAt d e.1 e.2.2 :=
  H _ (List.mem_append_left _ (List.mem_of_getElem? he))

theorem point_in (hs : s.point.length = busD) (ho : ∀ b ∈ busB, b ∈ own) : VecEAt d (fA 504) (uP 6) s.point ∧ Held own (uP 6) (24 * s.point.length) ∧ UsizeAt d (fA 504) 2730 :=
  vecE_in (by decide) (by rw [hs]; exact head_mem H (e := (fA 504, 24, hdr 2730 (uP 6) busD)) 1 rfl) (head_mem H (e := (uP 6, uN, pad uN (es s.point))) 3 rfl) (by rw [hs]; decide) ho

/-- The bus's claim `i`, its point's `Vec` and its block. -/
theorem claim_in (hs : s.point.length = busD) (ho : ∀ b ∈ busB, b ∈ own) {i : Nat} (hi : i < 5) : VecEAt d (off (uP 0) (56 * i)) (uP (1 + i)) (claimP a s i).point ∧ Held own (uP (1 + i)) (24 * (claimP a s i).point.length) ∧
    UsizeAt d (off (uP 0) (56 * i)) 2730 ∧ HoldsAt d (off (off (uP 0) (56 * i)) 24) (w (claimP a s i).column) ∧ HoldsAt d (off (off (uP 0) (56 * i)) 32) (claimP a s i).value.toBytes := by
  have hl := claims_len (a := a) i hs
  have hD : busD = 15 := rfl
  have g := chunks_at (s := 56) 5 (fun _ _ ↦ length_claimB _ _) (pad_at (head_mem H (e := (uP 0, uN, pad uN (chunks 5 fun i ↦ claimB (uP (1 + i)) (claimP a s i)))) 2 rfl)) i hi
  obtain ⟨g12, g3⟩ := holdsAt_append g
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [length_hdr] at g2
  rw [List.length_append, length_hdr, length_w] at g3
  obtain ⟨k1, k2, k3⟩ := vecE_in (own := own) (show 1 + i < 46 by omega) g1 (H _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))) (by omega) ho
  exact ⟨k1, k2, k3, g2, g3⟩

theorem claims_vec : VecAt d (fA 480) (uP 0) 5 ∧ UsizeAt d (fA 480) 1170 := vecAt_of (head_mem H (e := (fA 480, 24, hdr 1170 (uP 0) 5)) 0 rfl) ⟨by decide, by decide, (uP_ok (by decide)).1, (uP_ok (by decide)).2⟩

/-- **The claims' `Vec` holds its whole block.** -/
theorem claims_own : VecOwn busB d 56 (fA 480) := by
  obtain ⟨⟨-, -, h1, -⟩, h2⟩ := claims_vec H
  exact ⟨uP 0, 1170, h2, h1, .inr (by decide +kernel)⟩

/-- **The bus's claims.** -/
theorem claims_in (hs : s.point.length = busD) (ho : ∀ b ∈ busB, b ∈ own) : ClaimsHeld own d (fA 480) (busProofOf a s).claims := by
  refine ⟨uP 0, (claims_vec H).1, uP_held (by decide) ho (by show 56 * 5 ≤ _; decide), fun i hi ↦ ?_⟩
  have hi5 : i < 5 := hi
  obtain ⟨k1, k2, -, k3, k4⟩ := claim_in H hs ho hi5
  have e : claimP a s i = (busProofOf a s).claims[i] := List.getD_eq_getElem _ _ hi
  have hc : (claimP a s i).column < 2 ^ 64 := by
    have : ∀ c ∈ (busProofOf a s).claims, c.column < 2 ^ 64 := fun c hc ↦ by
      have hc : c ∈ [(⟨memory0, s.point.take a.L.logMemory, mleK (a.colsA.getD memory0 #[]) (s.point.take a.L.logMemory)⟩ : ColumnClaim), ⟨memory1, s.point.take a.L.logMemory, _⟩, ⟨memory2, s.point.take a.L.logMemory, _⟩,
        ⟨memoryFinalCounters, s.point.take a.L.logMemory, _⟩, ⟨bytecodeFinalCounters, s.point.take a.L.logBytecode, _⟩] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    rw [e]
    exact this _ (List.getElem_mem hi)
  have key : ColumnClaimAt d (off (uP 0) (56 * i)) (claimP a s i) ∧ VecHeld own d (off (uP 0) (56 * i)) (claimP a s i).point := ⟨⟨⟨_, k1⟩, ⟨hc, k3⟩, k4⟩, _, k1, k2⟩
  rw [e] at key
  exact key

/-- **Side `l`'s form of table `t`.** -/
theorem form_in (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) (ho : ∀ b ∈ busB, b ∈ own) {l t : Nat} (hl : l < 3) (ht : t < 6) :
    (VecEAt d (off (uP (7 + 13 * l)) (72 * t)) (uP (8 + 13 * l + 2 * t)) (sideForm a s l t).coeffs.toList ∧ Held own (uP (8 + 13 * l + 2 * t)) (24 * (sideForm a s l t).coeffs.toList.length) ∧ UsizeAt d (off (uP (7 + 13 * l)) (72 * t)) 2730) ∧
    (VecAt d (off (off (uP (7 + 13 * l)) (72 * t)) 24) (uP (9 + 13 * l + 2 * t)) (sideForm a s l t).prods.length ∧ UsizeAt d (off (off (uP (7 + 13 * l)) (72 * t)) 24) 1638 ∧ ProdsAt d (uP (9 + 13 * l + 2 * t)) (sideForm a s l t).prods ∧
      Held own (uP (9 + 13 * l + 2 * t)) (40 * (sideForm a s l t).prods.length)) ∧ HoldsAt d (off (off (uP (7 + 13 * l)) (72 * t)) 48) (sideForm a s l t).constant.toBytes := by
  have hN : uN = 65520 := rfl
  obtain ⟨-, ⟨f1, f2⟩, f3⟩ := form_ok (a := a) (s := s) h hL hs hl ht
  have hw := (widths_ok t ht).2.2.2
  have g := chunks_at (s := 72) 6 (fun _ _ ↦ length_formB _ _ _) (pad_at (side_mem H hl (List.mem_cons_of_mem _ List.mem_cons_self))) t ht
  obtain ⟨g12, g3⟩ := holdsAt_append g
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [length_hdr] at g2
  rw [List.length_append, length_hdr, length_hdr] at g3
  have blk : ∀ {e : Ent}, e ∈ [(uP (8 + 13 * l + 2 * t), uN, pad uN (es (sideForm a s l t).coeffs.toList)), (uP (9 + 13 * l + 2 * t), uN, pad uN (prodB (sideForm a s l t).prods))] → HoldsAt d e.1 e.2.2 := fun he ↦
    side_mem H hl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, he⟩)))
  have hP : prodN = 250 := rfl
  have i9 : 9 + 13 * l + 2 * t < 46 := by omega
  have a9 := uP_at i9
  obtain ⟨v1, v2⟩ := vecAt_of g2 ⟨by omega, by decide, (uP_ok i9).1, (uP_ok i9).2⟩
  refine ⟨vecE_in (by omega) (by rw [Array.length_toList]; exact g1) (blk List.mem_cons_self) (by rw [Array.length_toList, f1]; omega) ho, ⟨v1, v2, prods_in (blk (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) fun x hx ↦ by have := f2 x hx; omega,
    uP_held i9 ho (by omega)⟩, g3⟩

theorem forms_vec {l : Nat} (hl : l < 3) : VecAt d (fA (528 + 24 * l)) (uP (7 + 13 * l)) 6 ∧ UsizeAt d (fA (528 + 24 * l)) 910 :=
  vecAt_of (side_mem H hl List.mem_cons_self) ⟨by decide, by decide, (uP_ok (by omega)).1, (uP_ok (by omega)).2⟩

/-- **The three sides' forms.** -/
theorem forms_in (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) (ho : ∀ b ∈ busB, b ∈ own) {l : Nat} (hl : l < 3) : FormsHeld own d (fA (528 + 24 * l)) (sideForms a s l) := by
  have h6 := (form_ok (a := a) (s := s) (t := 0) h hL hs hl (by decide)).1
  refine ⟨uP (7 + 13 * l), by rw [h6]; exact (forms_vec H hl).1, by rw [h6]; exact uP_held (by omega) ho (by decide), fun t ht ↦ ?_⟩
  have ht6 : t < 6 := by omega
  have e : (sideForms a s l)[t] = sideForm a s l t := by unfold sideForm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  rw [e]
  obtain ⟨⟨k1, k2, -⟩, ⟨k3, -, k4, k5⟩, k6⟩ := form_in H h hL hs ho hl ht6
  refine ⟨⟨⟨_, k1⟩, ⟨_, k3, k4⟩, k6⟩, ⟨_, k1, k2⟩, uP (9 + 13 * l + 2 * t), ?_, k5⟩
  rwa [show off (uP (7 + 13 * l)) (72 * t + 24) = off (off (uP (7 + 13 * l)) (72 * t)) 24 by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]

/-- The blocks that the drop of the bus's result frees, in its order. -/
def freeP : List Nat := (List.range 5).map (1 + ·) ++ [0, 6] ++ (List.range 3).flatMap fun l ↦ ((List.range 6).flatMap fun t ↦ [8 + 13 * l + 2 * t, 9 + 13 * l + 2 * t]) ++ [7 + 13 * l]

/-- **The bus's result has its own blocks**, each freed once. -/
theorem free_in [Kraken.Labels] (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) : busFree d (fA 480) = freeP.map uP := by
  have z : ∀ p : BitVec 64, off p 0 = p := fun p ↦ BitVec.add_zero p
  have ho : ∀ b ∈ busB, b ∈ busB := fun _ h ↦ h
  obtain ⟨c1, c2, c3⟩ := free_hdr (claims_vec H) (by decide)
  obtain ⟨p1, -, p3⟩ := point_in H hs ho
  have claims : vecsFree 56 [0] d (fA 480) = (List.range 5).map (fun i ↦ uP (1 + i)) ++ [uP 0] := by
    unfold vecsFree arrayFree
    rw [c1, c2, c3]
    congr 1
    refine (List.flatMap_congr fun i hi ↦ ?_).trans List.map_eq_flatMap.symm
    obtain ⟨k1, -, k3, -⟩ := claim_in H hs ho (List.mem_range.1 hi)
    show List.flatMap (fun o ↦ vecFree d (off (off (uP 0) (56 * i)) o)) [0] = _
    rw [List.flatMap_singleton, z]
    exact (free_hdr ⟨k1.1, k3⟩ (by decide)).1
  have side : ∀ l < 3, vecsFree 72 [0, 24] d (off (fA 480) (48 + 24 * l)) = ((List.range 6).flatMap fun t ↦ [uP (8 + 13 * l + 2 * t), uP (9 + 13 * l + 2 * t)]) ++ [uP (7 + 13 * l)] := fun l hl ↦ by
    obtain ⟨f1, f2, f3⟩ := free_hdr (forms_vec H hl) (by decide)
    rw [fo, show 480 + (48 + 24 * l) = 528 + 24 * l by omega]
    unfold vecsFree arrayFree
    rw [f1, f2, f3]
    refine congrArg (· ++ [uP (7 + 13 * l)]) ?_
    refine List.flatMap_congr fun t ht ↦ ?_
    obtain ⟨⟨k1, -, k2⟩, ⟨k3, k4, -⟩, -⟩ := form_in H h hL hs ho hl (List.mem_range.1 ht)
    show List.flatMap (fun o ↦ vecFree d (off (off (uP (7 + 13 * l)) (72 * t)) o)) [0, 24] = _
    rw [List.flatMap_cons, List.flatMap_singleton, z]
    exact congrArg₂ (· ++ ·) (free_hdr ⟨k1.1, k2⟩ (by decide)).1 (free_hdr ⟨k3, k4⟩ (by decide)).1
  have point : vecFree d (off (fA 480) 24) = [uP 6] := by rw [fo]; exact (free_hdr ⟨p1.1, p3⟩ (by decide)).1
  unfold busFree
  rw [claims, point, List.flatMap_congr fun l hl ↦ side l (List.mem_range.1 hl)]
  rfl

end

theorem freeP_ok : ((aPf, 0x100000) :: freeP.map fun i ↦ (uP i, uN)).Nodup ∧ ∀ b ∈ (aPf, 0x100000) :: freeP.map (fun i ↦ (uP i, uN)), b ∈ busB := by decide +kernel

end

end ProverAsm.Witness.TablesCut
