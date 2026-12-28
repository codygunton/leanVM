module

public import ProverX64V3Clmul.Hash.Facts
public import ProverX64V3Clmul.BitFold.Inv

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the entry's cut

`entry_at`: the entry's cut holds at the entry, with the runtime as `TablePre` gives it (`Pe`). The
base regions are pairwise apart but for the read-only label regions (`Entry.base_apart`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The entry's ghosts. -/
abbrev gE {C : Copy} [Kraken.Labels] (c : Ctx C) : Nat → BitVec 64 := entryG c.m0 frameSize C.labs

end

public section

/-- `n2` bytes none of which is one of `n` bytes, both not wrapping, are apart from them. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n2, ¬InRange b n (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h j hj (by rw [← hj']; exact inRange_add _ hi)

theorem self_getD {x : Option UInt8} (h : x.isSome) : x = some (x.getD 0) := by
  cases x <;> simp_all

variable [Kraken.Labels] {C : Copy} {c : Ctx C}

theorem entry_regions (c : Ctx C) : C.entry.regions (gE c) = baseRegs c := rfl

theorem entry_reg {r : Nat} {b : BitVec 64} {n : Nat} (hr : (C.entry.regions (gE c))[r]? = some (b, n)) :
    (baseRegs c)[r]? = some (b, n) := by
  rw [← entry_regions]; exact hr

namespace Entry

variable (he : Entry c)
include he

/-- The frame is apart from a GOT slot. -/
theorem frame_got {l : Label} (hl : l ∈ runtimeSyms) : Apart c.base 120 (gotAddr l) 8 := by
  have hnw := he.frame_clean.1
  unfold NoWrap at hnw
  refine apart_of_bytes (by decide) (by decide) fun i hi h => he.gotOff l hl i hi ?_
  obtain ⟨j, hj, hj'⟩ := inRange_off h
  rw [hj']
  exact he.frame_scratch hj

/-- The header is apart from a GOT slot. -/
theorem hdr_got {l : Label} (hl : l ∈ runtimeSyms) : Apart c.hdr 32 (gotAddr l) 8 :=
  apart_of_bytes (by decide) (by decide) fun i hi h => he.hdrGot l hl i hi h

/-- The frame is apart from the header. -/
theorem frame_hdr : Apart c.base 120 c.hdr 32 := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have h := he.hdr_stack
  unfold Apart at h ⊢
  omega

/-- The frame is apart from the pool. -/
theorem frame_pool : Apart c.base 120 (poolAddr C) 16 := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have h := he.stack_apart (List.mem_append_right _ he.pool_mem)
  unfold Apart at h ⊢
  simp only at h
  omega

/-- The header is apart from the pool. -/
theorem hdr_pool : Apart c.hdr 32 (poolAddr C) 16 :=
  he.hdr_apart (List.mem_cons_of_mem _ (List.mem_append_right _ he.pool_mem))

/-- **The base regions are clean.** -/
theorem base_clean {r : Nat} {b : BitVec 64} {n : Nat} (hb : (baseRegs c)[r]? = some (b, n)) :
    Clean c b n := by
  match r, hb with
  | 0, hb => cases hb; exact he.frame_clean
  | 1, hb => cases hb; exact he.hdr_clean
  | 2, hb => cases hb; exact he.got_clean (by decide)
  | 3, hb => cases hb; exact he.got_clean (by decide)
  | 4, hb => cases hb; exact he.pool_clean

/-- **The base regions are pairwise apart** but for the label regions (2, 3, 4). -/
theorem base_apart {r r' : Nat} {b b' : BitVec 64} {n n' : Nat} (hr : r ∉ [2, 3, 4]) (hne : r ≠ r')
    (hb : (baseRegs c)[r]? = some (b, n)) (hb' : (baseRegs c)[r']? = some (b', n')) :
    Apart b n b' n' := by
  have fh := he.frame_hdr
  have fg1 := he.frame_got (l := "free") (by decide)
  have fg2 := he.frame_got (l := "memmove") (by decide)
  have fp := he.frame_pool
  have hg1 := he.hdr_got (l := "free") (by decide)
  have hg2 := he.hdr_got (l := "memmove") (by decide)
  have hp := he.hdr_pool
  match r, r', hb, hb' with
  | 0, 1, hb, hb' => cases hb; cases hb'; exact fh
  | 0, 2, hb, hb' => cases hb; cases hb'; exact fg1
  | 0, 3, hb, hb' => cases hb; cases hb'; exact fg2
  | 0, 4, hb, hb' => cases hb; cases hb'; exact fp
  | 1, 0, hb, hb' => cases hb; cases hb'; exact fh.symm
  | 1, 2, hb, hb' => cases hb; cases hb'; exact hg1
  | 1, 3, hb, hb' => cases hb; cases hb'; exact hg2
  | 1, 4, hb, hb' => cases hb; cases hb'; exact hp
  | 0, 0, _, _ => exact absurd rfl hne
  | 1, 1, _, _ => exact absurd rfl hne
  | 2, _, _, _ => exact absurd (by decide) hr
  | 3, _, _, _ => exact absurd (by decide) hr
  | 4, _, _, _ => exact absurd (by decide) hr

end Entry

theorem byteOf_poolWord {i : Nat} (hi : i < 8) : byteOf (BitVec.ofNat 64 poolWord) i = 0x80 := by
  exact (by decide : ∀ i < 8, byteOf (BitVec.ofNat 64 poolWord) i = 0x80) i hi

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 frameSize (Out c) (heap c 0) (node C 0) (factW c 0) (gE c) ⟨c.m0, Host.addrOf k⟩ c.rel := by
  suffices h : At2 k c.m0 frameSize (Out c) (heap c 0) (Cut2.entry frameSize [(Reg64.rdi.idx, 32)] C.labs
      (lw ++ hdrL) (C.ix 33) [2, 3, 4] [alignFact 4 16]) (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ from
    ⟨h.pc, h.fixed, h.wf, h.m, Kept.toRel h.kept, h.frame.mono fun a ha => ha.imp_left fun ⟨q, hq, _⟩ => (nomatch hq),
      h.outer, h.born, h.p, fun r b n h5 hr => by
        have hr' := entry_reg hr
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' h5
        simp [baseRegs] at hr'⟩
  refine At2.entry2b (k := k) (m0 := c.m0) (fsz := frameSize) (rest := [(Reg64.rdi.idx, 32)])
    (labs := C.labs) (lw := lw ++ hdrL) (ret := C.ix 33) (ro := [2, 3, 4]) (bd := [alignFact 4 16]) (H := heap c 0) (P := Pe c)
    ⟨fun r b n hr => (he.base_clean (entry_reg (by exact hr))).1,
      fun r b n hr => (he.base_clean (entry_reg (by exact hr))).2.1,
      fun r r' b b' n n' hro hne hr hr' => he.base_apart (r := r) (r' := r') hro hne
        (entry_reg (by exact hr)) (entry_reg (by exact hr'))⟩ (fun w hw i hi => ?_)
    (fun r b n hr i hi => (he.base_clean (entry_reg (by exact hr))).2.2 i hi)
    (fun q hq => ?_) rfl
  · have hlw : lw ++ hdrL = [⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memmove"⟩,
        ⟨4, 0, 8, .lit poolWord⟩, ⟨4, 8, 8, .lit poolWord⟩, ⟨1, 0, 8, .load 1 0 8⟩,
        ⟨1, 8, 8, .load 1 8 8⟩, ⟨1, 24, 8, .load 1 24 8⟩] := rfl
    have hpool : ∀ j < 16, c.m0.dmem.get? (poolAddr C + BitVec.ofNat 64 j) = some 0x80 := fun j hj => by
      have := (he.pools _ (List.mem_singleton_self _)).1 j (by simpa using hj)
      rw [this, List.getElem_replicate]
      rfl
    rw [hlw] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show c.m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! "free").toBitVec i)
      rw [Nat.zero_add]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt (he.got.1 "free" (by decide)).1 i hi
    · show c.m0.dmem.get? (gotAddr "memmove" + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! "memmove").toBitVec i)
      rw [Nat.zero_add]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt (he.got.1 "memmove" (by decide)).1 i hi
    · show c.m0.dmem.get? (poolAddr C + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (BitVec.ofNat 64 poolWord) i)
      rw [hpool _ (by simp at hi; omega), byteOf_poolWord (by simpa using hi)]
    · show c.m0.dmem.get? (poolAddr C + BitVec.ofNat 64 (8 + i)) =
        some (byteOf (BitVec.ofNat 64 poolWord) i)
      rw [hpool _ (by simp at hi; omega), byteOf_poolWord (by simpa using hi)]
    all_goals
      simp only at hi
      rw [Sym.eval, byteOf_load hi le_rfl]
      exact self_getD ((he.base_clean (r := 1) rfl).2.1 _ (by dsimp only; omega))
  · simp only [List.mem_singleton] at hq
    subst hq
    have hal := (he.pools _ (List.mem_singleton_self _)).2
    show (BinOp.apply .and .W64 (poolAddr C + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [poolAddr] at hal ⊢
    omega

end

end ProverX64V3Clmul.Hash
