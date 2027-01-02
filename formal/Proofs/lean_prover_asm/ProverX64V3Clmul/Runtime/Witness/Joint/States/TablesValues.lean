import ProverX64V3Clmul.Runtime.Witness.Joint.States.PlacedCols
import ProverX64V3Clmul.Shim.ProveJoin.Examples.Opening
import ProverAsm.Model.Bus.Length
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# What `prove_execution` has at its call of the table sumcheck, as values

For the small honest run of `BusHonest.lean`, without a memory, after the values of `CommitValues.lean`:

- `bus_run`: the specification's run over the bus and the draw of `ξ` exists from each sponge. It sends `busN` bytes, its point has 15 coordinates, and no grind's challenge waits after it.
- `form_ok`: a side's form of a table has a coefficient for each column and few products, and `input_ok` says the same of the sum of the three. So each `Vec` fits a block of fixed size, whatever the draws.
- `tabs_ok`, `tabs_bus`: the six tables `tablesOf` meet what the sumcheck asks of them, and are the specification's inputs.
-/

namespace ProverAsm.Witness.TablesCut

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Bus.Balance (BusForm blockProds blocksProds tableSpans)
open ProverAsm.Model.OrchA.BusFollows (widthOf Wd)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Examples

set_option maxRecDepth 100000

/-! ## The bus -/

variable {W : Witness} {a : BalanceArgs} {s : BusState} {xi : E}

/-- The depth of the trees. -/
abbrev busD : Nat := 15
/-- The bytes that the bus sends. -/
abbrev busN : Nat := 24 * (productsSends busD + 15)

theorem side_logs (L : Layout) : (sidesOf L).1.map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.push ∧ (sidesOf L).2.1.map (·.kappa) = sideLogs [0, L.logMemory, L.logBytecode] L.pull ∧
    (sidesOf L).2.2.map (·.kappa) = sideLogs [] L.count := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sidesOf, sideLogs, ProverAsm.Model.Bus.Balance.frameworkPush, ProverAsm.Model.Bus.Balance.frameworkPull, ProverAsm.Model.Bus.Balance.bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full, ProverAsm.Model.Bus.Balance.tableBlock, Function.comp_def]

theorem mu_eq (ks : List Nat) : (stackOffsets ks).2 = (ProverAsm.Witness.LayoutHeap.stackOffsetsK ks).2 := by
  rw [← ProverAsm.Witness.LayoutHeap.stackOffsetsK_eq, ProverAsm.Model.Layout.stackOffsetsRs_eq]

theorem mus : (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.1.map (·.kappa))).2 = busD ∧ (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.2.1.map (·.kappa))).2 ≤ busD ∧
    (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.2.2.map (·.kappa))).2 ≤ busD := by decide +kernel

theorem depth_eq (h : Honest W) : busDepth W.layout = busD := by
  show (stackOffsets (sideLogs [0, W.layout.logMemory, W.layout.logBytecode] W.layout.push)).2 = _
  rw [← (side_logs _).1, h.sides, mu_eq]
  exact mus.1

theorem leaves_size (h : Honest W) (w : List E) (beta : E) : ∀ i, (sideLeaves W.layout W.cols w beta i).size = 2 ^ busDepth W.layout := by
  refine size_sideLeaves _ _ _ _ ((total_le _).trans (Nat.pow_le_pow_right (by decide) ?_)) ((total_le _).trans (Nat.pow_le_pow_right (by decide) ?_))
  · rw [← (side_logs _).2.1, h.sides, depth_eq h, mu_eq]; exact mus.2.1
  · rw [← (side_logs _).2.2, h.sides, depth_eq h, mu_eq]; exact mus.2.2

/-- No challenge of a grind waits, and the rate has room for the scalars that wait. -/
def Good (sp : Sponge) : Prop := sp.ground = none ∧ sp.pending.length ≤ rateScalars

theorem good_observed {sp : Sponge} (h : Good sp) (x : E) : Good (ProverAsm.Statement.Transcript.observed sp x) := by
  refine ⟨(ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp x).trans h.1, ?_⟩
  rcases Nat.lt_or_eq_of_le h.2 with h4 | h4
  · rw [ProverAsm.Transcript.X64Tier.AddRoot.observed_length h4]
    exact h4
  · rw [← ProverAsm.Transcript.X64Tier.observed_duplexed h4, ProverAsm.Transcript.X64Tier.AddRoot.observed_length (by show 0 < 4; decide)]
    show 0 + 1 ≤ 4
    decide

theorem good_sampled {sp : Sponge} (h : Good sp) : Good (ProverAsm.Statement.Transcript.sampled sp).2 := by
  refine ⟨ProverAsm.Transcript.X64Tier.sampled_ground _, ?_⟩
  rw [ProverAsm.Transcript.X64Tier.sampled_none h.1]
  exact Nat.zero_le _

/-- **A run keeps the sponge good.** -/
theorem good_run {α : Type} (p : Script α) : ∀ {sp : Sponge} {r}, Good sp → transcriptRun p sp = some r → Good r.2.1 := by
  induction p with
  | ret a =>
    intro sp r h e
    obtain rfl := Option.some.inj e
    exact h
  | send x k ih =>
    intro sp r h e
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (show (transcriptRun k (ProverAsm.Statement.Transcript.observed sp x)).map _ = some r from e)
    exact ih (r := q) (good_observed h x) hq
  | sample k ih => exact fun h e ↦ ih _ (good_sampled h) e
  | grind k _ => exact fun _ e ↦ nomatch (show none = some _ from e)
  | commit w k _ => exact fun _ e ↦ nomatch (show none = some _ from e)
  | query k _ => exact fun _ e ↦ nomatch (show none = some _ from e)

/-- **The bus's run**, with the draw of `ξ`. -/
theorem bus_run (h : Honest W) {sp : Sponge} (hg : Good sp) : ∃ s xi sp' bytes, transcriptRun (tableStart W.layout W.cols) sp = some ((s, xi), sp', bytes) ∧ bytes.length = busN ∧ s.point.length = busD ∧ Good sp' := by
  obtain ⟨⟨s, sp1, b⟩, hr⟩ := runs_bus W.layout W.cols sp
  obtain ⟨h1, -, h2⟩ := sends_busAt (leaves_size h) 3 (Nat.le_refl 3) _ _ _ _ hr
  refine ⟨s, _, _, b, tableStart_run hr, ?_, (h2 (by decide)).trans (depth_eq h), good_run _ hg (tableStart_run hr)⟩
  rw [h1]
  unfold busSends
  rw [depth_eq h]
  rfl

/-! ## The forms -/

/-- At most this many products in a side's form. -/
abbrev prodN : Nat := 250

theorem side_prods : blocksProds sides0.1 ≤ prodN ∧ blocksProds sides0.2.1 ≤ prodN ∧ blocksProds sides0.2.2 ≤ prodN := by decide +kernel

theorem side_blks (h : Honest W) (hL : a.L = W.layout) {l : Nat} (hl : l < 3) : blocksProds (sideBlks a l) ≤ prodN := by
  have e : sidesOf a.L = sides0 := by rw [hL]; exact h.sides
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · show blocksProds (sidesOf a.L).1 ≤ _; rw [e]; exact side_prods.1
  · show blocksProds (sidesOf a.L).2.1 ≤ _; rw [e]; exact side_prods.2.1
  · show blocksProds (sidesOf a.L).2.2 ≤ _; rw [e]; exact side_prods.2.2

/-- The layout's blocks are the verifier's. -/
theorem blks_of (h : Honest W) (hL : a.L = W.layout) : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count) := ⟨_, _, by rw [hL]; exact h.blocks⟩

/-- **A side's form of table `t`**: a coefficient for each column, and few products, each on columns of the table. -/
theorem form_ok (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) {l t : Nat} (hl : l < 3) (ht : t < 6) :
    (sideForms a s l).size = 6 ∧ Wd (widthOf t) (sideForm a s l t) ∧ (sideForm a s l t).prods.length ≤ prodN := by
  have hlen : s.point.length = busDepth a.L := by rw [hL, depth_eq h, hs]
  obtain ⟨h6, hf⟩ := sideForms_ok (blks_of h hL) hlen hl
  have ht' : t < (sideForms a s l).size := by omega
  have e : sideForm a s l t = (sideForms a s l)[t] := by unfold sideForm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
  refine ⟨h6, by rw [e]; exact (hf t ht').1, ?_⟩
  have hp := ProverAsm.Model.Bus.Balance.foldl_decomposeStep_prods (lay := ProverAsm.Bus.X64.Balance.Decompose.sideLay a l) (zeta := s.point) (w := ProverAsm.Bus.X64.Balance.Decompose.sideW s.w l)
    (beta := ProverAsm.Bus.X64.Balance.Decompose.sideBeta s.beta l) (owners := ProverAsm.Bus.X64.Balance.Decompose.sideOwners a l) (claims := [])
    (sideBlks a l).zipIdx (ProverAsm.Bus.X64.Balance.Decompose.forms0, []) 0 (ProverAsm.Model.Bus.Balance.forms0_prods tableSpans)
  have e' : ((sideBlks a l).zipIdx.map fun bb ↦ blockProds bb.1) = (sideBlks a l).map blockProds := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 (sideBlks a l)]
    rw [List.map_map]
    rfl
  rw [e', Nat.zero_add] at hp
  rw [e]
  exact (hp t _ (Array.getElem?_eq_getElem ht')).trans (side_blks h hL hl)

/-- **The form of table `t`**, the sum of its three. -/
theorem input_ok (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) {t : Nat} (ht : t < 6) : Wd (widthOf t) (inputForm a s xi t) ∧ (inputForm a s xi t).prods.length ≤ 3 * prodN := by
  have hlen : s.point.length = busDepth a.L := by rw [hL, depth_eq h, hs]
  refine ⟨(sumUp_width xi (blks_of h hL) hlen ht 2 (Nat.le_refl 2)).1, ?_⟩
  have p : ∀ l < 3, ∀ w, (ProverAsm.Contract.Bus.TableInputs.scaledForm (sideForm a s l t) w).prods.length ≤ prodN := fun l hl w ↦ by
    have := (form_ok h hL hs hl ht).2.2
    simpa [ProverAsm.Contract.Bus.TableInputs.scaledForm] using this
  have p0 := p 0 (by decide) 1
  have p1 := p 1 (by decide) (xi ^ (0 + 1))
  have p2 := p 2 (by decide) (xi ^ (1 + 1))
  show (((ProverAsm.Contract.Bus.TableInputs.scaledForm (sideForm a s 0 t) 1).prods ++ (ProverAsm.Contract.Bus.TableInputs.scaledForm (sideForm a s 1 t) (xi ^ (0 + 1))).prods) ++
    (ProverAsm.Contract.Bus.TableInputs.scaledForm (sideForm a s 2 t) (xi ^ (1 + 1))).prods).length ≤ _
  rw [List.length_append, List.length_append]
  omega

/-! ## The six tables -/

theorem widths_ok : ∀ t < 6, 0 < widthOf t ∧ globalColumnBases.getD t 0 + widthOf t ≤ 210 ∧ 6 ≤ globalColumnBases.getD t 0 ∧ widthOf t ≤ 140 := by decide +kernel

/-- Table `t`. -/
def tabP (a : BalanceArgs) (s : BusState) (xi : E) (t : Nat) : TableInputData :=
  ⟨a.L.tableLogHeights.getD t 0, ((a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t)).map Array.toList, (inputForm a s xi t).coeffs.toList, (inputForm a s xi t).prods, (inputForm a s xi t).constant⟩

theorem tabs_eq : tablesOf a s xi = (List.range 6).map (tabP a s xi) := rfl

/-- Column `i` of table `t` is a column of the witness. -/
theorem tab_col (h : Honest W) (hc : a.colsA = W.cols) {t : Nat} (ht : t < 6) : (tabP a s xi t).cols.length = widthOf t ∧ ∀ i < widthOf t, (tabP a s xi t).cols.getD i [] = (W.cols.getD (globalColumnBases.getD t 0 + i) #[]).toList := by
  obtain ⟨-, h1, -⟩ := widths_ok t ht
  have hn := h.cols_size
  have hl : ((W.cols.toList.drop (globalColumnBases.getD t 0)).take (widthOf t)).length = widthOf t := by rw [List.length_take, List.length_drop, Array.length_toList, hn]; omega
  unfold tabP
  rw [hc]
  refine ⟨by rw [List.length_map, hl], fun i hi ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi, List.getElem?_drop, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases W.cols[globalColumnBases.getD t 0 + i]? <;> rfl

theorem heights0 : ∀ t < 6, [0, 0, 0, 0, 0, 9].getD t 0 ≤ 9 ∧ ∀ i < widthOf t, kaps.getD (globalColumnBases.getD t 0 + i) 0 = [0, 0, 0, 0, 0, 9].getD t 0 := by decide +kernel

/-- **What the sumcheck asks of the tables.** -/
theorem tabs_ok (h : Honest W) (hL : a.L = W.layout) (hc : a.colsA = W.cols) (hs : s.point.length = busD) : ∀ t < 6, (tabP a s xi t).tau ≤ 9 ∧ (tabP a s xi t).coeffs.length = (tabP a s xi t).cols.length ∧
    (∀ c ∈ (tabP a s xi t).cols, c.length = 2 ^ (tabP a s xi t).tau) ∧ ∀ p ∈ (tabP a s xi t).prods, p.1 < (tabP a s xi t).coeffs.length ∧ p.2.1 < (tabP a s xi t).coeffs.length := fun t ht ↦ by
  obtain ⟨c1, c2⟩ := tab_col (a := a) (s := s) (xi := xi) h hc ht
  have hT : (tabP a s xi t).tau = [0, 0, 0, 0, 0, 9].getD t 0 := by show a.L.tableLogHeights.getD t 0 = _; rw [hL, h.heights]
  obtain ⟨k1, k2⟩ := heights0 t ht
  have w := (input_ok (xi := xi) h hL hs ht).1
  have hw : (tabP a s xi t).coeffs.length = widthOf t := (Array.length_toList).trans w.1
  refine ⟨hT ▸ k1, hw.trans c1.symm, fun c hm ↦ ?_, fun p hp ↦ by rw [hw]; exact w.2 p hp⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi' : i < widthOf t := by omega
  have := c2 i hi'
  rw [List.getD_eq_getElem _ _ hi] at this
  rw [this, Array.length_toList, col_len h (by have := (widths_ok t ht).2.1; omega), k2 i hi', hT]

/-- **They are the specification's inputs.** -/
theorem tabs_bus (h : Honest W) (hL : a.L = W.layout) (hs : s.point.length = busD) : (tablesOf a s xi).map ProverAsm.Contract.Bus.toInput = busInputs a s xi := by
  rw [busInputs_eq xi (blks_of h hL) (by rw [hL, depth_eq h, hs]), tablesOf, List.map_map]
  refine List.map_congr_left fun n _ ↦ ?_
  simp [ProverAsm.Contract.Bus.toInput, ProverAsm.Contract.Bus.toForm, ProverAsm.Contract.Bus.TableInputs.tableForm, List.map_map, Function.comp_def]

#guard_axioms tabs_ok
#guard_axioms tabs_bus
#guard_axioms input_ok

end ProverAsm.Witness.TablesCut
