module

public import ProverX64V3Clmul.Shim.Start.Insert.Ctx

/-!
# The hint map's `insert`: the entry's facts

`Facts c`: what `Pre c` gives, named, with the table's block as one range (`blk_eq`: the table is
not the empty one, its growth at least one) and every pair of the entry's regions apart. `Facts.win`:
a range of the block is a window.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off)
open ProverAsm.Model.End (fieldOf)

public section

/-- The control bytes' offset in the block of a table of 32-byte buckets. -/
theorem ctrlOff32 (M : Nat) : ctrlOff 32 (M + 1) = 32 * (M + 1) := by
  unfold ctrlOff; omega

/-- `x` is `y` plus `x - y`, without wrapping. -/
theorem eq_add_sub {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    x = y + BitVec.ofNat 64 (x.toNat - y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := x.isLt; omega)]
  omega

variable [Kraken.Labels]

/-- **The entry's facts**, `Pre` by name. -/
structure Facts (c : Ctx) : Prop where
  df : CallRule c.m0
  stack : StackOk c.m0 c.S
  hS : frameSize ≤ c.S
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scr : ∀ p, scratchRet c.m0 c.S p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.S
  hdrM : Mapped c.m0.dmem c.hdr 48
  outM : Mapped c.m0.dmem c.out 24
  valM : Mapped c.m0.dmem c.val 24
  tab : RawTableAtBy 32 hintE c.m0.dmem c.hdr c.ctrl c.t
  rep : c.t.Rep (sipU32 c.k0 c.k1) c.mp
  k0w : fieldOf c.m0.dmem c.hdr 4 = c.k0.toNat
  k1w : fieldOf c.m0.dmem c.hdr 5 = c.k1.toNat
  absent : c.mp c.key = none
  grow : 1 ≤ c.t.growth
  live : BlocksLive c.σ c.m0.dmem (block 32 c.ctrl c.t.mask)
  pools : PoolsAt c.m0.dmem insertPools
  v0 : fieldOf c.m0.dmem c.val 0 = c.v.1
  v1 : fieldOf c.m0.dmem c.val 1 = c.v.2.1
  v2 : fieldOf c.m0.dmem c.val 2 = c.v.2.2
  disj : Disjoint ((c.hdr, 48) :: (c.out, 24) :: (c.val, 24) :: stackRegion c.m0 c.S ::
    regions 32 c.ctrl c.t.mask ++ poolRegions insertPools)
  own : NotOwned c.σ ((c.hdr, 48) :: (c.out, 24) :: (c.val, 24) :: poolRegions insertPools)
  hdrGot : GotApart c.hdr 48
  outGot : GotApart c.out 24

theorem Facts.of {c : Ctx} (h : Pre c) (hS : frameSize ≤ c.S) : Facts c := by
  obtain ⟨hdf, ⟨hs, hi, hl, hscr, hgot, hgo⟩, hm1, hm2, hm3, htab, hrep, hk0, hk1, habs, hg, hlive, hpool, hv0, hv1,
    hv2, hdisj, hown, hhg, hog⟩ := h
  exact ⟨hdf, hs, hS, hi, hl, hscr, hgot, hgo, hm1, hm2, hm3, htab, hrep, hk0, hk1, habs, hg, hlive, hpool, hv0, hv1,
    hv2, hdisj, hown, hhg, hog⟩

variable {c : Ctx}

/-- The table is not the empty one: it has room to grow into. -/
theorem Facts.mask_ne (he : Facts c) : c.M ≠ 0 := fun h0 ↦ by
  have := (he.rep.empty h0).2.1
  have := he.grow
  omega

/-- The table's block is one range. -/
theorem Facts.blk_eq (he : Facts c) : block 32 c.ctrl c.t.mask = [(c.blkB, c.blkN)] := by
  simp only [block, he.mask_ne, ↓reduceIte, ctrlOff32]

theorem Facts.regions_eq (he : Facts c) : regions 32 c.ctrl c.t.mask = [(c.blkB, c.blkN)] := by
  simp only [regions, he.mask_ne, ↓reduceIte]
  exact he.blk_eq

/-- The block is live, data memory and does not wrap. -/
theorem Facts.blk (he : Facts c) :
    (c.blkB, c.blkN) ∈ c.σ.live ∧ Mapped c.m0.dmem c.blkB c.blkN ∧ NoWrap c.blkB c.blkN := by
  have := he.live (c.blkB, c.blkN) (by rw [he.blk_eq]; exact List.mem_singleton_self _)
  exact this

/-- The pool's address and bytes. -/
theorem Facts.pool (he : Facts c) :
    BytesAt c.m0.dmem poolA (List.replicate 8 0 ++ List.replicate 8 0xFF) ∧ poolA.toNat % 16 = 0 :=
  he.pools _ (List.mem_singleton_self _)

/-- **The entry's regions, pairwise apart and not wrapping.** -/
theorem Facts.apart (he : Facts c) :
    NoWrap c.hdr 48 ∧ NoWrap c.out 24 ∧ NoWrap c.val 24 ∧
      NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧ NoWrap c.blkB c.blkN ∧
      NoWrap poolA 16 ∧
      Apart c.hdr 48 c.out 24 ∧ Apart c.hdr 48 c.val 24 ∧
      Apart c.hdr 48 (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧ Apart c.hdr 48 c.blkB c.blkN ∧
      Apart c.hdr 48 poolA 16 ∧ Apart c.out 24 c.val 24 ∧
      Apart c.out 24 (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧ Apart c.out 24 c.blkB c.blkN ∧
      Apart c.out 24 poolA 16 ∧ Apart c.val 24 (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
      Apart c.val 24 c.blkB c.blkN ∧ Apart c.val 24 poolA 16 ∧
      Apart (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) c.blkB c.blkN ∧
      Apart (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) poolA 16 ∧ Apart c.blkB c.blkN poolA 16 := by
  have h := he.disj
  rw [he.regions_eq] at h
  obtain ⟨hnw, hpw⟩ := h
  simp only [poolA, poolLabel]
  simp only [poolRegions, insertPools, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.length_append, List.length_replicate, Nat.reduceAdd, stackRegion,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true] at hnw
  simp only [poolRegions, insertPools, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.length_append, List.length_replicate, Nat.reduceAdd, stackRegion,
    List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const,
    and_true, List.Pairwise.nil] at hpw
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hnw
  obtain ⟨⟨a12, a13, a14, a15, a16⟩, ⟨a23, a24, a25, a26⟩, ⟨a34, a35, a36⟩, ⟨a45, a46⟩, a56⟩ := hpw
  exact ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩

/-- **The geometry of the block**: `ctrl` is `32 (M + 1)` past its start; the mask is small. -/
theorem Facts.geo (he : Facts c) :
    c.ctrl.toNat = c.blkB.toNat + 32 * (c.M + 1) ∧ c.blkB.toNat + c.blkN ≤ 2 ^ 64 ∧
      c.blkN < 2 ^ 63 := by
  obtain ⟨hl, -, hnw⟩ := he.blk
  have hlt := (he.liveApart.2.2 _ hl).2.2.2.1
  unfold NoWrap at hnw
  refine ⟨?_, hnw, Nat.lt_trans hlt (by decide)⟩
  have h32 : 32 * (c.M + 1) < 2 ^ 64 := by simp only [Ctx.blkN] at hlt; omega
  have hsub : c.blkB.toNat = (2 ^ 64 - 32 * (c.M + 1) + c.ctrl.toNat) % 2 ^ 64 := by
    simp only [Ctx.blkB]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  have := c.ctrl.isLt
  simp only [Ctx.blkN] at hnw
  rcases Nat.lt_or_ge c.ctrl.toNat (32 * (c.M + 1)) with hl | hl
  · rw [Nat.mod_eq_of_lt (by omega)] at hsub
    omega
  · rw [show 2 ^ 64 - 32 * (c.M + 1) + c.ctrl.toNat = (c.ctrl.toNat - 32 * (c.M + 1)) + 2 ^ 64 by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsub
    omega

/-- The stack: RSP's value and the frame. -/
theorem Facts.rsp (he : Facts c) :
    c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
      (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S ∧
      c.fr.toNat = (rspOf c.m0).toNat - frameSize := by
  obtain ⟨h1, h2, -⟩ := he.stack
  exact ⟨h1, h2, rsp_sub h1, rsp_sub (by have := he.hS; omega)⟩

/-- **A range of the block is a window.** -/
theorem Facts.win (he : Facts c) {d : DataMem} (hk : Kept c.m0.dmem d) {b : BitVec 64} {n : Nat}
    (hb : InBlk c b n) : Win c d b n := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  obtain ⟨-, hm, -⟩ := he.blk
  obtain ⟨hb1, hb2⟩ := hb
  have hS := he.hS
  have hF : frameSize = 88 := rfl
  unfold NoWrap at n5
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun q hq ↦ ?_, fun i hi hout ↦ ?_⟩
  · rw [eq_add_sub (y := c.blkB) (x := b) hb1, addr_add]
    exact hk _ (hm _ (by omega))
  · simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold Apart at *
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at * <;>
      (have hF' : frameSize = 88 := rfl; omega)
  · unfold Out at hout
    have hnwS : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S - frameSize) ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnwS, toNat_add_ofNat _ _ (by omega)] at hout
    unfold Apart at a45
    omega

end

end ProverX64V3Clmul.Shim.Start.Insert
