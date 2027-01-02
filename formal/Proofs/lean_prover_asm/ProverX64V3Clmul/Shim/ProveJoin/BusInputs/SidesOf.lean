import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.SidesModel
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# The sides of the bus in a `Layout` in memory

`sides_at`: a `Layout` in memory whose buffers do not wrap has the three sides of the bus as `prove_balance` reads them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Contract.Bus.Balance (sidesOf)
open ProverAsm.Statement.Commit ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop

section
variable {d : DataMem} {a p : BitVec 64}

/-- A `Vec`'s elements do not wrap, as its buffer does not. -/
theorem vec_wrap {size n : Nat} (hv : VecAt d a p n) (h : ∀ b ∈ vecBuf d size a, NoWrap b.1 b.2) : NoWrap p (size * n) := by
  have hp := bufOf_eq hv
  obtain ⟨cap, h0, -, -, hle, -⟩ := hv
  have hc : fieldOf d a 0 = cap := fieldOf_of_usizeAt (by rwa [show off a (8 * 0) = a from BitVec.add_zero _])
  unfold vecBuf at h
  rw [hc, hp] at h
  rcases Nat.eq_zero_or_pos cap with h0 | h0
  · obtain rfl : n = 0 := by omega
    have := p.isLt
    unfold NoWrap
    omega
  · rw [ite_eq_right (by omega)] at h
    have := h _ List.mem_cons_self
    have := Nat.mul_le_mul_left size hle
    unfold NoWrap at *
    dsimp only at *
    omega

mutual

theorem coord_conv : ∀ (c : ProverAsm.Model.Layout.Coord) (a : BitVec 64), LCoordAt d a c → (∀ b ∈ coordBlocks d a c, NoWrap b.1 b.2) → ProverAsm.Contract.Bus.Balance.CoordAt d a (ofLayout c)
  | .const _, _, h, _ | .col _, _, h, _ | .scaled _ _, _, h, _ | .prod _ _ _, _, h, _ | .index, _, h, _ | .pub _, _, h, _ => by
    simpa only [LCoordAt, ofLayout, ProverAsm.Contract.Bus.Balance.CoordAt] using h
  | .sum cs, a, h, hb => by
    simp only [LCoordAt] at h
    obtain ⟨h1, p, h2, h3⟩ := h
    simp only [coordBlocks, bufOf_eq h2] at hb
    simp only [ofLayout, ProverAsm.Contract.Bus.Balance.CoordAt]
    have hl : (ofLayoutList cs).length = cs.length := by rw [ofLayoutList_eq, List.length_map]
    rw [hl]
    exact ⟨h1, p, h2, vec_wrap h2 fun b h ↦ hb b (List.mem_append_right _ h), coords_conv cs p h3 fun b h ↦ hb b (List.mem_append_left _ h)⟩

theorem coords_conv : ∀ (cs : List ProverAsm.Model.Layout.Coord) (p : BitVec 64), LCoordsAt d p cs → (∀ b ∈ coordsBlocks d p cs, NoWrap b.1 b.2) →
    ProverAsm.Contract.Bus.Balance.CoordsAt d p (ofLayoutList cs)
  | [], _, _, _ => by simp only [ofLayoutList, ProverAsm.Contract.Bus.Balance.CoordsAt]
  | c :: cs, p, h, hb => by
    simp only [LCoordsAt] at h
    simp only [coordsBlocks] at hb
    simp only [ofLayoutList, ProverAsm.Contract.Bus.Balance.CoordsAt]
    exact ⟨coord_conv c p h.1 fun b h ↦ hb b (List.mem_append_left _ h), coords_conv cs _ h.2 fun b h ↦ hb b (List.mem_append_right _ h)⟩

end

theorem blocks_mem : ∀ (bs : List ProverAsm.Model.Layout.Block) (p : BitVec 64) (i : Nat) (h : i < bs.length), ∀ b ∈ coordsVecBlocks d (off p (40 * i)) bs[i].coords, b ∈ blocksBlocks d p bs
  | b0 :: bs, p, 0, _, b, hb => by
    rw [blocksBlocks]
    refine List.mem_append_left _ ?_
    rwa [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at hb
  | b0 :: bs, p, i + 1, h, b, hb => by
    rw [blocksBlocks]
    refine List.mem_append_right _ (blocks_mem bs (off p 40) i (Nat.lt_of_succ_lt_succ h) b ?_)
    rwa [show off (off p 40) (40 * i) = off p (40 * (i + 1)) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]

/-- A `Vec<Block>` as `prove_balance` reads it. -/
theorem blocks_conv {bs : List ProverAsm.Model.Layout.Block} (h : LBlocksVecAt d a bs) (hb : ∀ b ∈ blocksVecBlocks d a bs, NoWrap b.1 b.2) :
    ∃ p, VecAt d a p (bs.map ofLayoutBlock).length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (bs.map ofLayoutBlock) := by
  obtain ⟨p, hv, hi⟩ := h
  unfold blocksVecBlocks at hb
  rw [bufOf_eq hv] at hb
  refine ⟨p, by rwa [List.length_map], fun i h ↦ ?_⟩
  have h' : i < bs.length := by rwa [List.length_map] at h
  obtain ⟨⟨q, hq, hc⟩, h2, h3⟩ := hi i h'
  have hb' : ∀ b ∈ coordsVecBlocks d (off p (40 * i)) bs[i].coords, NoWrap b.1 b.2 := fun b hx ↦ hb b (List.mem_append_left _ (blocks_mem bs p i h' b hx))
  unfold coordsVecBlocks at hb'
  rw [bufOf_eq hq] at hb'
  rw [List.getElem_map]
  have hl : (ofLayoutBlock bs[i]).coords.length = bs[i].coords.length := List.length_map _
  have ho : ∀ k, off (off p (40 * i)) k = off p (40 * i + k) := fun k ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨q, by rw [hl]; exact hq, by rw [hl]; exact vec_wrap hq fun b hx ↦ hb' b (List.mem_append_right _ hx), ?_⟩, by rw [ho]; exact h2, by rw [ho]; exact h3⟩
  show ProverAsm.Contract.Bus.Balance.CoordsAt d q (bs[i].coords.map ofLayout)
  rw [← ofLayoutList_eq]
  exact coords_conv _ _ hc fun b hx ↦ hb' b (List.mem_append_left _ hx)

/-- **The three sides of the bus** in a `Layout` whose buffers do not wrap. -/
theorem sides_at {L : ProverAsm.Model.Layout.LayoutRs} {W : Layout} (hW : sidesOf W = (L.push.map ofLayoutBlock, L.pull.map ofLayoutBlock, L.count.map ofLayoutBlock)) (h : LayoutAt d a L) (hb : ∀ b ∈ layoutBlocks L d a, NoWrap b.1 b.2) :
    (∃ p, VecAt d a p (sidesOf W).1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W).1) ∧
    (∃ p, VecAt d (off a 24) p (sidesOf W).2.1.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W).2.1) ∧
    ∃ p, VecAt d (off a 48) p (sidesOf W).2.2.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p (sidesOf W).2.2 := by
  rw [hW]
  obtain ⟨h1, h2, h3, -⟩ := h
  unfold layoutBlocks at hb
  exact ⟨blocks_conv h1 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto), blocks_conv h2 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto),
    blocks_conv h3 fun b hx ↦ hb b (by simp only [List.mem_append]; tauto)⟩

end

#guard_axioms sides_at

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
