import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Commitment
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Facts
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Home
import ProverX64V3Clmul.Shim.StartK.Witness
import ProverAsm.Heavy

/-!
# What the code holds from the bus to the table sumcheck

`BusNow`: what `prove_execution` holds from the bus's return to its call of the table sumcheck, over the blocks `own`. `BusNow.keep`: a stretch that writes none of its words and no held block keeps it. `col_at`: where a column is.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Commit.X64.Keep (dataBlocks ksAt_same)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

/-- **What `prove_execution` holds from the bus's return to its call of the table sumcheck**: the commitment, the columns, the claims and the point (`AfterBus`); the words that live to the end, with the blocks that the
opening takes; and the bus's result, in the blocks `bus`, of which the opening takes only the proof's. -/
structure BusNow [Kraken.Labels] (own bus : List (BitVec 64 × Nat)) (heap : TranscriptTier.PsHeap) (b : LiveBlocks) (T : Nat) (x : ProverAsm.Statement.Input) (W : Witness) (z : List E × E) (mx : MachineData) (a : BalanceArgs)
    (s : BusState) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (m : MachineData) : Prop where
  after : AfterBus own T x W z mx a s q stack bufs zb m
  live : LiveWords own (takenLater own heap bufs q zb mx m) x W a mx b m
  held : BusHeld bus mx a s m
  sub : ∀ c ∈ bus, c ∈ own ∧ c ∉ b.all a.cols.length ∧ (c ∈ takenLater own heap bufs q zb mx m → c ∈ heap.proof.block 1)

/-- The words of the frame that `BusNow` speaks of. -/
def nowFrame : List (Nat × Nat) := [(96, 8), (120, 8), (128, 8), (144, 8), (480, 120), (904, 16), (1200, 24), (1264, 72), (1336, 8), (1816, 32), (1848, 48), (1896, 208), (2112, 24), (2192, 240)]

open ProverX64V3Clmul.DropGlue (vecFree arrayFree ptrOf) in
/-- What the drop of a `Vec` of `Vec`s frees, where its words and its elements are kept. -/
theorem vecsFree_keep {size n : Nat} {os : List Nat} {d d' : DataMem} {p ptr : BitVec 64} (hv : VecAt d p ptr n) (h1 : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (h2 : ∀ i < size * n, d'.get? (ptr + BitVec.ofNat 64 i) = d.get? (ptr + BitVec.ofNat 64 i)) (ho : ∀ o ∈ os, o + 24 ≤ size) : vecsFree size os d' p = vecsFree size os d p := by
  have a1 : ProverX64V3Clmul.Shim.StartK.AgreeAt d d' p 24 := h1
  have e1 : ProverAsm.Model.End.fieldOf d' p 1 = ProverAsm.Model.End.fieldOf d p 1 := a1.field (k := 1) (by omega)
  have e2 : ProverAsm.Model.End.fieldOf d' p 2 = ProverAsm.Model.End.fieldOf d p 2 := a1.field (k := 2) (by omega)
  obtain ⟨_, -, w1, w2, -⟩ := hv
  have n2 : ProverAsm.Model.End.fieldOf d p 2 = n := (ProverAsm.Bus.X64.wordAt_of_usizeAt w2).2
  have n1 : ptrOf d p 1 = ptr := by
    have h : ProverAsm.Model.End.fieldOf d p 1 = ptr.toNat := (ProverAsm.Bus.X64.wordAt_of_usizeAt w1).2
    unfold ptrOf
    rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold vecsFree
  rw [show ptrOf d' p 1 = ptrOf d p 1 by unfold ptrOf; rw [e1], e2, ProverX64V3Clmul.Shim.StartK.vecFree_congr (d := d) (d' := d') fun i hi ↦ h1 i (by omega), n1, n2]
  refine congrArg (· ++ _) ?_
  unfold arrayFree
  refine List.flatMap_congr fun j hj ↦ List.flatMap_congr fun o hoo ↦ ProverX64V3Clmul.Shim.StartK.vecFree_congr fun i hi ↦ ?_
  have hj := List.mem_range.mp hj
  have ho := ho o hoo
  have hm : size * j + size ≤ size * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  rw [off_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h2 _ (by omega)

/-- A column's length is its placement's. -/
theorem col_length {W : Witness} {a : BalanceArgs} (hc : a.colsA = W.cols) (i : Nat) : (a.cols.getD i []).length = (W.cols.getD i #[]).size := by
  rw [← hc]
  unfold BalanceArgs.colsA
  by_cases h : i < a.cols.length
  · simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, h]
  · simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, h]

set_option maxRecDepth 2000
set_option linter.unusedSectionVars false

section
variable [Kraken.Labels] {own bus : List (BitVec 64 × Nat)} {heap : TranscriptTier.PsHeap} {b : LiveBlocks} {T : Nat} {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {mx m m' : MachineData} {a : BalanceArgs} {s : BusState}
  {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}

/-- **Where a column is**: in the stack's block at its placement, or in a block of its own. -/
theorem col_at (hv : Views own W q a) (hd : a.colsA = W.cols) (hcm : CommitmentKept own T x W z mx q stack bufs zb m) {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} (hW : witness? prog input e = some W) {i : Nat} (hi : i < a.cols.length) :
    (∀ p, W.layout.placements.getD i none = some p → ∃ c ∈ own, c.1 = q ∧ a.colBufs.getD i 0 = c.1 + BitVec.ofNat 64 (8 * p.index) ∧ (a.cols.getD i []).length = 2 ^ p.variableCount ∧ 8 * p.index + 8 * 2 ^ p.variableCount ≤ c.2) ∧
      (W.layout.placements.getD i none = none → Held own (a.colBufs.getD i 0) (8 * (a.cols.getD i []).length)) := by
  obtain ⟨v1, v2, v3⟩ := hv
  have hv := v3 i (by omega)
  refine ⟨fun p hp ↦ ?_, fun hp ↦ by rw [hp] at hv; exact hv⟩
  rw [hp] at hv
  obtain ⟨h1, h2⟩ := honest_placed hW hp
  obtain ⟨-, -, hq, -, -, -, -, hl⟩ := hcm
  have h3 := Nat.two_pow_pos p.variableCount
  rcases hq with h0 | ⟨c, hc, rfl, hn⟩
  · omega
  · exact ⟨c, hc, rfl, hv, (col_length hd i).trans h1, by omega⟩

/-- A column's bytes are in a held block. -/
theorem _root_.ProverX64V3Clmul.Shim.ProveJoin.Rows.AfterBus.col_same (N : AfterBus own T x W z mx a s q stack bufs zb m) {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} (hW : witness? prog input e = some W) {d d' : DataMem} (hb : OwnSame own d d')
    {i : Nat} (hi : i < a.cols.length) : ∀ j < 8 * (a.cols.getD i []).length, d'.get? (a.colBufs.getD i 0 + BitVec.ofNat 64 j) = d.get? (a.colBufs.getD i 0 + BitVec.ofNat 64 j) := fun j hj ↦ by
  obtain ⟨h1, h2⟩ := col_at N.views N.data.2 N.commitment hW hi
  cases hp : W.layout.placements.getD i none with
  | none => exact held_same (h2 hp) hb j hj
  | some p =>
    obtain ⟨c, hc, -, e1, e2, e3⟩ := h1 p hp
    rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb c hc _ (inRange_lt' (by omega))

/-- **A stretch that writes none of its words and no held block keeps it.** -/
theorem BusNow.keep (N : BusNow own bus heap b T x W z mx a s q stack bufs zb m) {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} (hW : witness? prog input e = some W)
    (hf : ∀ r ∈ nowFrame, ∀ i < r.2, m'.dmem.get? (xf mx (r.1 + i)) = m.dmem.get? (xf mx (r.1 + i))) (hb : OwnSame own m.dmem m'.dmem) : BusNow own bus heap b T x W z mx a s q stack bufs zb m' := by
  have F : ∀ r ∈ nowFrame, ∀ o n, r.1 ≤ o → o + n ≤ r.1 + r.2 → ∀ i < n, m'.dmem.get? (xf mx o + BitVec.ofNat 64 i) = m.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun r hr o n h1 h2 i hi ↦ by
    have := hf r hr (o - r.1 + i) (by omega)
    rwa [show r.1 + (o - r.1 + i) = o + i by omega, xf_add] at this
  have hbus : OwnSame bus m.dmem m'.dmem := fun c hc ↦ hb c (N.sub c hc).1
  obtain ⟨A, hd⟩ := commitment_keep N.after.commitment (own' := own) (m' := m') (F (1816, 32) (by decide) 1824 24 (by decide) (by decide)) (F (2192, 240) (by decide) 2192 240 (by decide) (by decide)) fun c hc _ ↦ ⟨hc, hb c hc⟩
  have hcol : ∀ i < a.cols.length, KsAt m'.dmem (a.colBufs.getD i 0) (a.cols.getD i []) := fun i hi ↦ ksAt_same (N.after.columns i hi) (N.after.col_same hW hb hi)
  have all := N.live.held
  have ht : takenLater own heap bufs q zb mx m' = takenLater own heap bufs q zb mx m := by unfold takenLater; rw [hd]
  refine ⟨⟨N.after.data, N.after.views, hcol, A, claimsHeld_keep N.after.claims hb (fun _ h ↦ h) (F (480, 120) (by decide) 480 24 (by decide) (by decide)), vecHeld_keep N.after.point hb (fun _ h ↦ h) (F (480, 120) (by decide) 504 24 (by decide) (by decide))⟩, ?_,
    ⟨claimsHeld_keep N.held.claims hbus (fun _ h ↦ h) (F (480, 120) (by decide) 480 24 (by decide) (by decide)), vecHeld_keep N.held.point hbus (fun _ h ↦ h) (F (480, 120) (by decide) 504 24 (by decide) (by decide)),
      fun l hl ↦ formsHeld_keep (N.held.forms l hl) hbus (fun _ h ↦ h) (F (480, 120) (by decide) (528 + 24 * l) 24 (by simp only; omega) (by simp only; omega)), ?_, vecOwn_keep N.held.claimsBlock (F (480, 120) (by decide) 480 16 (by decide) (by decide))⟩, ht ▸ N.sub⟩
  · rw [ht]
    refine liveWords_keep N.live (fun r hr i hi ↦ ?_) (fun c hc ↦ hb c (all.1 c hc)) (fun i hi ↦ ?_) all.1 all.2.2.1 all.2.2.2
    · have hsub : ∀ r ∈ liveFrame, ∃ r' ∈ nowFrame, r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 := by decide
      obtain ⟨r', hr', h1, h2⟩ := hsub r hr
      have := hf r' hr' (r.1 - r'.1 + i) (by omega)
      rwa [show r'.1 + (r.1 - r'.1 + i) = r.1 + i by omega] at this
    · have := hcol i hi
      rwa [List.getD_eq_getElem?_getD (l := a.cols), List.getElem?_eq_getElem hi, Option.getD_some] at this
  · obtain ⟨_, c1, c2, -⟩ := N.held.claims
    have e1 := vecsFree_keep (os := [0]) c1 (F (480, 120) (by decide) 480 24 (by decide) (by decide)) (held_same c2 hbus) (by decide)
    have e2 : ∀ l < 3, vecsFree 72 [0, 24] m'.dmem (xf mx (528 + 24 * l)) = vecsFree 72 [0, 24] m.dmem (xf mx (528 + 24 * l)) := fun l hl ↦ by
      obtain ⟨_, c1, c2, -⟩ := N.held.forms l hl
      exact vecsFree_keep c1 (F (480, 120) (by decide) (528 + 24 * l) 24 (by simp only; omega) (by simp only; omega)) (held_same c2 hbus) (by decide)
    have e3 := ProverX64V3Clmul.Shim.StartK.vecFree_congr (d := m.dmem) (d' := m'.dmem) (a := xf mx 504) (F (480, 120) (by decide) 504 16 (by decide) (by decide))
    have e4 := ProverX64V3Clmul.Shim.StartK.vecFree_congr (d := m.dmem) (d' := m'.dmem) (a := xf mx 1200) (F (1200, 24) (by decide) 1200 16 (by decide) (by decide))
    have h := N.held.drops
    have g1 : ∀ d : DataMem, proofFree d (xf mx 960) = ProverX64V3Clmul.DropGlue.vecFree d (xf mx 1200) := fun d ↦ by
      unfold proofFree
      rw [show 1200 = 960 + TranscriptTier.proofOff from rfl, xf_add]
    have g2 : ∀ d : DataMem, busFree d (xf mx 480) = vecsFree 56 [0] d (xf mx 480) ++ ProverX64V3Clmul.DropGlue.vecFree d (xf mx 504) ++ (List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] d (xf mx (528 + 24 * l)) := fun d ↦ by
      have h0 : off (xf mx 480) 24 = xf mx 504 := (xf_add mx 480 24).symm
      unfold busFree
      rw [h0]
      refine congrArg _ (List.flatMap_congr fun l _ ↦ congrArg _ ?_)
      rw [show 528 + 24 * l = 480 + (48 + 24 * l) by omega, xf_add]
    rw [g1, g2, e1, e3, e4, List.flatMap_congr fun l hl ↦ e2 l (List.mem_range.mp hl), ← g1, ← g2]
    exact h

end

#guard_axioms BusNow.keep

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
