module

public import ProverX64V3Clmul.Hash.Win

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the entry's facts on memory

From `TablePre` (`Entry`): the stack's numbers (`Entry.rsp`), the base regions clean (the frame, the
header, the GOT slots, the pool: `Entry.base_clean`), the old block's numbers (`Entry.blkNum`: its
size does not wrap) and its bytes outer memory, mapped and apart from the
base regions (`Entry.blk_win`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Ranges -/

theorem apart_iff {a b : BitVec 64} {n m : Nat} :
    Apart a n b m ↔ a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := Iff.rfl

theorem Apart.symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

/-- A sub-range of a range apart from another is apart from it. -/
theorem Apart.sub {a b x : BitVec 64} {n m k : Nat} (h : Apart a n b m) (h1 : a.toNat ≤ x.toNat)
    (h2 : x.toNat + k ≤ a.toNat + n) : Apart x k b m := by
  unfold Apart at *; omega

/-- The byte at offset `i < n` of `n` bytes is one of them. -/
theorem inRange_add (b : BitVec 64) {i n : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  show (b + BitVec.ofNat 64 i - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A byte of a range, by its offset. -/
theorem inRange_off {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]; exact (BitVec.sub_add_cancel a b).symm⟩

/-- Two ranges apart share no byte. -/
theorem apart_not_mem {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) {i : Nat} (hi : i < n) : ¬InRange b m (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha hb
  rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at h
  omega

/-! ## The entry -/

variable [Kraken.Labels] {C : Copy} {c : Ctx C}

/-- **A table's block**: its buckets, then its control bytes. -/
@[expose] def blkOf (esz : Nat) (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (esz * (mask + 1)), esz * (mask + 1) + mask + 1 + 16)

/-- Buckets of a multiple of 16 bytes need no padding. -/
theorem ctrlOff16 {esz : Nat} (h : esz % 16 = 0) (n : Nat) : ctrlOff esz n = esz * n := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  unfold ctrlOff
  rw [Nat.mul_assoc]
  omega

theorem block_ne {esz : Nat} (h16 : esz % 16 = 0) {ctrl : BitVec 64} {mask : Nat} (h : mask ≠ 0) :
    block esz ctrl mask = [blkOf esz ctrl mask] := by
  simp [block, h, ctrlOff16 h16, blkOf]

theorem regions_ne {esz : Nat} {ctrl : BitVec 64} {mask : Nat} (h : mask ≠ 0) :
    regions esz ctrl mask = block esz ctrl mask := by
  simp [regions, h]

namespace Entry

variable (he : Entry c)
include he

/-- The stack's numbers. -/
theorem rsp : c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    c.low.toNat = (rspOf c.m0).toNat - c.n ∧ c.base.toNat = (rspOf c.m0).toNat - frameSize := by
  obtain ⟨h1, h2, -⟩ := he.stack
  have hn : frameSize ≤ c.n := Nat.le_add_left _ _
  have := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Ctx.low, Ctx.base, BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
    omega

/-- The stack region holds the frame. -/
theorem stack_region : stackRegion c.m0 c.n = (c.low, c.n + 8) := rfl

theorem hdr_apart {y : Region} (hy : y ∈ stackRegion c.m0 c.n :: regions C.esz c.ctrl c.t.mask ++
    poolRegions C.pools) : Apart c.hdr 32 y.1 y.2 :=
  (List.pairwise_cons.1 he.disj.2).1 y hy

theorem hdr_stack : Apart c.hdr 32 c.low (c.n + 8) := he.hdr_apart (y := (c.low, c.n + 8)) List.mem_cons_self

theorem stack_apart {y : Region} (hy : y ∈ regions C.esz c.ctrl c.t.mask ++ poolRegions C.pools) :
    Apart c.low (c.n + 8) y.1 y.2 :=
  (List.pairwise_cons.1 (List.pairwise_cons.1 he.disj.2).2).1 y hy

theorem rest_apart {x y : Region} (hx : x ∈ regions C.esz c.ctrl c.t.mask) (hy : y ∈ poolRegions C.pools) :
    Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.1 (List.pairwise_cons.1 (List.pairwise_cons.1 he.disj.2).2).2).2.2 x hx y hy

theorem disj_noWrap {x : Region} (hx : x ∈ (c.hdr, 32) :: stackRegion c.m0 c.n ::
      regions C.esz c.ctrl c.t.mask ++ poolRegions C.pools) : NoWrap x.1 x.2 :=
  he.disj.1 x hx

theorem pool_mem : (poolAddr C, 16) ∈ poolRegions C.pools := by
  simp [poolRegions, Copy.pools, poolAddr]

theorem blk_regions {x : Region} (hx : x ∈ c.blk) : x ∈ regions C.esz c.ctrl c.t.mask := by
  have h0 : c.t.mask ≠ 0 := by intro h; simp [Ctx.blk, block, h] at hx
  simp only [Ctx.blk] at hx
  rwa [regions_ne h0]

theorem stack_noWrap : c.low.toNat + (c.n + 8) ≤ 2 ^ 64 :=
  he.disj_noWrap (x := (c.low, c.n + 8)) (List.mem_cons_of_mem _ List.mem_cons_self)

theorem hdr_noWrap : c.hdr.toNat + 32 ≤ 2 ^ 64 := he.disj_noWrap (x := (c.hdr, 32)) List.mem_cons_self

theorem pool_noWrap : (poolAddr C).toNat + 16 ≤ 2 ^ 64 :=
  he.disj_noWrap (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ he.pool_mem)))

theorem blk_noWrap {x : Region} (hx : x ∈ c.blk) : x.1.toNat + x.2 ≤ 2 ^ 64 :=
  he.disj_noWrap (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (he.blk_regions hx))))

/-- A byte of the old block is outer memory. -/
theorem out_blk {x : Region} (hx : x ∈ c.blk) {i : Nat} (hi : i < x.2) :
    Out c (x.1 + BitVec.ofNat 64 i) := .inr (.inr ⟨x, hx, inRange_add _ hi⟩)

/-- No byte of the old block is in a range apart from it, given the range's facts. -/
theorem not_blk {x : BitVec 64} {k : Nat} (hnw : x.toNat + k ≤ 2 ^ 64)
    (hap : ∀ y ∈ c.blk, Apart x k y.1 y.2) {i : Nat} (hi : i < k) :
    ¬InRegions c.blk (x + BitVec.ofNat 64 i) := by
  rintro ⟨y, hy, hin⟩
  exact apart_not_mem (hap y hy) hnw (he.blk_noWrap hy) hi hin

/-- A sub-range of the stack region above the callees' stack is clean. -/
theorem clean_stack {x : BitVec 64} {k : Nat} (h1 : c.low.toNat + c.S ≤ x.toNat)
    (h2 : x.toNat + k ≤ c.low.toNat + (c.n + 8)) : Clean c x k := by
  have hlow := he.stack_noWrap
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  have hn : c.n = c.S + 112 := rfl
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi hO => ?_⟩
  · have := he.stack.2.2 (x.toNat - c.low.toNat + i) (by omega)
    rwa [hL, ← addr_add, show c.low + BitVec.ofNat 64 (x.toNat - c.low.toNat) = x by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have hx : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hO with h | h | h
    · refine he.scr _ ?_ h
      unfold scratchRet
      rw [hL, inRange_iff (by omega), hx]
      omega
    · rw [inRange_iff (by omega), hx] at h
      omega
    · refine he.not_blk (x := x) (k := k) (by omega) (fun y hy => ?_) hi h
      have hap := he.stack_apart (List.mem_append_left _ (he.blk_regions hy))
      have hnw := he.blk_noWrap hy
      unfold Apart at hap ⊢
      omega

/-- The frame is clean. -/
theorem frame_clean : Clean c c.base 120 := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  exact he.clean_stack (by omega) (by omega)

/-- The header is clean. -/
theorem hdr_clean : Clean c c.hdr 32 := by
  have hnw := he.hdr_noWrap
  refine ⟨hnw, fun i hi => ?_, fun i hi hO => ?_⟩
  · obtain ⟨h0, -⟩ := he.tab.ptr
    obtain ⟨h1, -⟩ := he.tab.mask
    obtain ⟨h2, -⟩ := he.tab.growth
    obtain ⟨h3, -⟩ := he.tab.items
    rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i by omega) with h | h | h | h
    · exact h0 i h
    · have := h1 (i - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (i - 8) = i by omega] at this
    · have := h2 (i - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, show 16 + (i - 16) = i by omega] at this
    · have := h3 (i - 24) (by omega)
      rwa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add, show 24 + (i - 24) = i by omega] at this
  · have hap := he.hdr_stack
    have hn : c.n = c.S + 112 := rfl
    have hx : (c.hdr + BitVec.ofNat 64 i).toNat = c.hdr.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hO with h | h | h
    · exact he.own _ ⟨(c.hdr, 32), List.mem_cons_self, inRange_add _ hi⟩ h
    · have hlow := he.stack_noWrap
      rw [inRange_iff (by omega), hx] at h
      unfold Apart at hap
      omega
    · exact he.not_blk hnw (fun y hy => he.hdr_apart (List.mem_cons_of_mem _
        (List.mem_append_left _ (he.blk_regions hy)))) hi h

/-- The pool is clean. -/
theorem pool_clean : Clean c (poolAddr C) 16 := by
  have hnw := he.pool_noWrap
  have hpb := (he.pools _ (List.mem_singleton_self _)).1
  refine ⟨hnw, fun i hi => ?_, fun i hi hO => ?_⟩
  · have := hpb i (by simpa using hi)
    simp only [poolAddr] at this ⊢
    rw [this]; rfl
  · have hn : c.n = c.S + 112 := rfl
    have hx : (poolAddr C + BitVec.ofNat 64 i).toNat = (poolAddr C).toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hO with h | h | h
    · exact he.own _ ⟨(poolAddr C, 16), List.mem_cons_of_mem _ he.pool_mem, inRange_add _ hi⟩ h
    · have hlow := he.stack_noWrap
      have hap := he.stack_apart (List.mem_append_right _ he.pool_mem)
      rw [inRange_iff (by omega), hx] at h
      unfold Apart at hap
      simp only at hap
      omega
    · exact he.not_blk hnw (fun y hy => (he.rest_apart (he.blk_regions hy) he.pool_mem).symm) hi h

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 := by
  obtain ⟨⟨hmap, -⟩, hnw, hno⟩ := he.got.1 l hl
  refine ⟨hnw, hmap, fun i hi hO => ?_⟩
  rcases hO with h | h | h
  · exact hno i hi h
  · refine he.gotOff l hl i hi ?_
    have hn : c.n = c.S + 112 := rfl
    have hlow := he.stack_noWrap
    unfold NoWrap at hnw
    have hx : (gotAddr l + BitVec.ofNat 64 i).toNat = (gotAddr l).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    unfold scratchRet
    have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
    rw [hL, inRange_iff (by omega)]
    rw [inRange_iff (by omega)] at h
    omega
  · obtain ⟨y, hy, hin⟩ := h
    exact he.got.2.1 y ((he.live y hy).1) l hl i hi hin

end Entry


end

end ProverX64V3Clmul.Hash
