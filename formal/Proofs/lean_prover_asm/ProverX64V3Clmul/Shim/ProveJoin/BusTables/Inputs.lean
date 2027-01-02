import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Now
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Run
import ProverAsm.Heavy

/-!
# What the loop over the tables reads, from what the code holds

`busLoop`: the loop's data for the bus's state `s` and the challenge `ξ`; its sums are the specification's inputs (`busLoop_sum`). `BusNow.given`: the frame and the blocks have it. `busLoop_nums`: its numbers are in range.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.Bus.Balance (BusForm tableSpans)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

set_option maxRecDepth 2000

/-- The loop's data: the sides' arrays at `P`, the blocks `b`, the powers at `pow`. -/
def busLoop (a : BalanceArgs) (s : BusState) (xi : E) (P : Nat → BitVec 64) (b : LiveBlocks) (pow : BitVec 64) : LoopIn where
  spans := b.spans
  slices := b.slices
  pow := pow
  P := P
  sta t := globalColumnBases.getD t 0
  wid := widthOf
  tau t := a.L.tableLogHeights.getD t 0
  cols := a.cols.length
  form := sideForm a s
  w := fun | 0 => 1 | n + 1 => xi ^ (n + 1)

theorem busLoop_sum (a : BalanceArgs) (s : BusState) (xi : E) (P : Nat → BitVec 64) (b : LiveBlocks) (pow : BitVec 64) (t : Nat) : (busLoop a s xi P b pow).sum t 2 = inputForm a s xi t := by
  simp only [LoopIn.sum, inputForm, sumUp, busLoop]

theorem busLoop_powers (a : BalanceArgs) (s : BusState) (xi : E) (P : Nat → BitVec 64) (b : LiveBlocks) (pow : BitVec 64) : powers xi 3 = [(busLoop a s xi P b pow).w 0, (busLoop a s xi P b pow).w 1, (busLoop a s xi P b pow).w 2] := by
  simp only [busLoop]
  rw [Nat.zero_add, pow_one, show xi ^ (1 + 1) = xi * xi from pow_two xi]
  exact ProverAsm.Model.Table.powers_three xi

theorem xf_off (mx : MachineData) (o i : Nat) : off (xf mx o) i = xf mx (o + i) := (xf_add mx o i).symm

/-- The tables' spans. -/
theorem spans_eq : tableSpans.length = 6 ∧ ∀ t (h : t < tableSpans.length), tableSpans[t] = (globalColumnBases.getD t 0, widthOf t) := by decide +kernel

theorem widths : (∀ t < 6, 0 < widthOf t ∧ globalColumnBases.getD t 0 + widthOf t ≤ 210 ∧ 6 ≤ globalColumnBases.getD t 0) ∧ ∀ t < 6, ∀ t' < 6, t < t' → globalColumnBases.getD t 0 + widthOf t ≤ globalColumnBases.getD t' 0 := by decide +kernel

section
variable {W : Witness} {a : BalanceArgs} {s : BusState} {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog}

/-- The layout of a witness: six heights, the rows that made its blocks, and 210 columns. -/
theorem honest_layout (hW : witness? prog input e = some W) : W.layout.tableLogHeights.length = 6 ∧ W.rows.length = 6 ∧ busBlocks W.layout.tableLogHeights W.rows = (W.layout.push, W.layout.pull, W.layout.count) ∧ W.layout.placements.length = 210 := by
  have h := ProverAsm.Model.Orch.witness_buildLayout hW
  obtain ⟨-, -, h3, h4, h5, -⟩ := ProverAsm.Model.Witness.Columns.buildLayout_some h
  obtain ⟨-, -, -, h6, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  refine ⟨?_, h3, h6, ?_⟩
  · rw [h4, List.length_zipWith, h3]
    rfl
  · rw [h5, ProverAsm.Model.Witness.Columns.placementsOf_length, ProverAsm.Model.Witness.Columns.columnKappas_length]

/-- **The loop's numbers are in range.** -/
theorem busLoop_nums (hW : witness? prog input e = some W) (hL : a.L = W.layout) (hc : a.cols.length = W.layout.placements.length) (hlen : s.point.length = ProverAsm.Model.Bus.Stages.busDepth a.L) (hb : LayoutBounded a.L)
    (xi : E) (P : Nat → BitVec 64) (b : LiveBlocks) (pow : BitVec 64) : Nums (busLoop a s xi P b pow) := by
  obtain ⟨h1, h2, h3, h4⟩ := honest_layout hW
  have hB : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count) := ⟨_, _, by rw [hL]; exact h3⟩
  refine ⟨fun l hl t ht ↦ ?_, fun t ht ↦ (widths.1 t ht).1, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · obtain ⟨k1, k2⟩ := sideForms_ok hB hlen hl
    have ht' : t < (sideForms a s l).size := by omega
    have e : sideForm a s l t = (sideForms a s l)[t] := by unfold sideForm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
    show (sideForm a s l t).coeffs.size = widthOf t ∧ (sideForm a s l t).prods.length ≤ _
    rw [e]
    exact ⟨(k2 t ht').1.1, (k2 t ht').2⟩
  · show globalColumnBases.getD t 0 + widthOf t ≤ a.cols.length
    rw [hc, h4]
    exact (widths.1 t ht).2.1
  · show a.cols.length < _
    rw [hc, h4]
    decide
  · show a.L.tableLogHeights.getD t 0 < _
    have k1 := (heights_le (L := W.layout) h1 h2 h3 ht).1
    have k2 := depth_le hb
    rw [hL] at k2 ⊢
    omega

end

section
variable [Kraken.Labels] {own bus : List (BitVec 64 × Nat)} {heap : TranscriptTier.PsHeap} {b : LiveBlocks} {T : Nat} {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {mx m : MachineData} {a : BalanceArgs} {s : BusState}
  {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}

/-- **The frame and the blocks have what the stretch reads.** -/
theorem BusNow.given (N : BusNow own bus heap b T x W z mx a s q stack bufs zb m)
    (h6 : ∀ l < 3, (sideForms a s l).size = 6) (xi : E) (pow : BitVec 64) :
    ∃ P zp, Given (atEntry mx m) own (busLoop a s xi P b pow) zp s.point.length m.dmem ∧ EsAt m.dmem zp s.point ∧ Held own zp (24 * s.point.length) := by
  have frm : ∀ l, ∃ p, l < 3 → VecAt m.dmem (xf mx (528 + 24 * l)) p 6 ∧ Held own p (72 * 6) ∧ ∀ t (h : t < (sideForms a s l).size), BusFormAt m.dmem (off p (72 * t)) (sideForms a s l)[t] ∧ VecHeld own m.dmem (off p (72 * t)) (sideForms a s l)[t].coeffs.toList ∧
      ∃ q, VecAt m.dmem (off p (72 * t + 24)) q (sideForms a s l)[t].prods.length ∧ Held own q (40 * (sideForms a s l)[t].prods.length) := fun l ↦ by
    by_cases hl : l < 3
    · obtain ⟨p, h1, h2, h3⟩ := N.held.forms l hl
      rw [h6 l hl] at h1 h2
      refine ⟨p, fun _ ↦ ⟨h1, held_sub h2 fun c hc ↦ (N.sub c hc).1, fun t ht ↦ ?_⟩⟩
      obtain ⟨k1, ⟨c, k2, k3⟩, k, k4, k5⟩ := h3 t ht
      exact ⟨k1, ⟨c, k2, held_sub k3 fun c hc ↦ (N.sub c hc).1⟩, k, k4, held_sub k5 fun c hc ↦ (N.sub c hc).1⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  choose P hP using frm
  obtain ⟨zp, ⟨⟨_, -, z1, z2, -⟩, z3⟩, z4⟩ := N.after.point
  have U : ∀ {p : BitVec 64} {v : Nat}, UsizeAt m.dmem p v → WordAt m.dmem p 8 v := fun h ↦ ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  obtain ⟨s1, s2⟩ := N.live.spans
  obtain ⟨s3, s4, s5⟩ := N.live.slices
  have hown := N.live.held.1
  have hzl : s.point.length < 2 ^ 64 := z2.1
  refine ⟨P, zp, ?_, z3, z4⟩
  refine
    { sides := fun l hl ↦ ?_
      point := ⟨?_, ?_⟩
      cols := s4, spanp := s1, slices := s3
      taus := fun t ht ↦ ?_
      spans := ⟨hown _ List.mem_cons_self, fun t ht ↦ ?_⟩
      arrays := fun l hl ↦ ?_
      forms := fun l hl t ht ↦ ?_ }
  · obtain ⟨⟨_, -, k1, k2, -⟩, -⟩ := hP l hl
    refine ⟨?_, ?_⟩
    · have := U k1
      rwa [xf_off, show 528 + 24 * l + 8 = 536 + 24 * l by omega] at this
    · have := U k2
      rwa [xf_off, show 528 + 24 * l + 16 = 544 + 24 * l by omega] at this
  · have := U z1
    rwa [xf_off] at this
  · have := U z2
    rw [xf_off] at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzl]
    exact this
  · obtain ⟨h1, -, h2, -⟩ := N.live.layout
    have h3 := (h1 m.dmem fun _ _ ↦ rfl).1.2.2.2.2.2.2.1 t ht
    have e1 : off (off (xf mx 1896) 112) (8 * t) = xf mx (2008 + 8 * t) := by
      show xf mx 1896 + BitVec.ofNat 64 112 + BitVec.ofNat 64 (8 * t) = _
      rw [← xf_add, ← xf_add]
    have e2 : b.L.taus[t] = a.L.tableLogHeights.getD t 0 := by
      rw [N.after.data.1, ← h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht), Option.getD_some]
      simp
    rw [e1, e2] at h3
    exact U h3
  · obtain ⟨k1, k2⟩ := s2 t (by rw [spans_eq.1]; exact ht)
    rw [spans_eq.2] at k1 k2
    exact ⟨U k1, U k2⟩
  · obtain ⟨-, k, -⟩ := hP l hl
    obtain ⟨c, h1, h2, h3⟩ := k.resolve_left (by decide)
    exact ⟨c, h1, h2, h3⟩
  · obtain ⟨-, -, k⟩ := hP l hl
    have ht' : t < (sideForms a s l).size := by rw [h6 l hl]; exact ht
    have e : sideForm a s l t = (sideForms a s l)[t] := by unfold sideForm; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht', Option.getD_some]
    obtain ⟨⟨-, ⟨pq, k1, k2⟩, k3⟩, ⟨cp, k4, k5⟩, pp, k6, k7⟩ := k t ht'
    have eo : off (off (P l) (72 * t)) 24 = off (P l) (72 * t + 24) := off_add _ _ _
    obtain rfl : pq = pp := (ProverAsm.Contract.Layout.vec_unique (eo ▸ k1) k6).1
    show ∃ cp pp, ProverAsm.Contract.Bus.TableInputs.FormAt _ _ _ _ (sideForm a s l t) ∧ Held own cp (24 * (sideForm a s l t).coeffs.size) ∧ Held own pp (40 * (sideForm a s l t).prods.length)
    rw [e]
    exact ⟨cp, pq, ⟨k4, ⟨k1, k2⟩, k3⟩, k5, k7⟩

end

#guard_axioms BusNow.given
#guard_axioms busLoop_nums

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
