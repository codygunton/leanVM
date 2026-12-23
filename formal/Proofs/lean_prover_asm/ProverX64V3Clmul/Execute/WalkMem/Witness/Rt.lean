module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostGot
public import ProverX64V3Clmul.Execute.WalkMem.Witness.Kit
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The witness's machine and runtime

`wm`: RSP at `0x80000008` (`8` modulo `16`, the stack below it), RDI the result, RSI the plan, RDX
the `Mem`, RCX the `Run`, R8 the `Vec<Lanes>`, R9 the stop; memory `wmem`.

`wσ`: the witness runtime's state (`LibcWitness.wrt`): it owns its reserved bytes (`Rsv`) and the
heap but the twelve live blocks `wBl`; the bump value is past them (`heapInv`). `rtPre`: the
runtime's precondition for any stack of at most `0x40000000 - 8` bytes.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier

/-- RSP. -/
abbrev rspA : Nat := 0x80000008

/-- **The witness's machine.** -/
def wm : MachineData where
  regs :=
    { rsp := 0x80000008
      rdi := 0x30000000
      rsi := 0x30000600
      rdx := 0x30000100
      rcx := 0x30000400
      r8 := 0x30000540
      r9 := 0x30000560 }
  dmem := wmem

theorem wm_rsp : rspOf wm = A rspA := rfl
theorem wm_rdi : reg wm .rdi = A resA := rfl
theorem wm_rsi : reg wm .rsi = A planA := rfl
theorem wm_rdx : reg wm .rdx = A memA := rfl
theorem wm_rcx : reg wm .rcx = A runA := rfl
theorem wm_r8 : reg wm .r8 = A lanesA := rfl
theorem wm_r9 : reg wm .r9 = A stopA := rfl
theorem wm_dmem : wm.dmem = wmem := rfl

/-! ## The runtime -/

/-- A byte of a live block. -/
def InBlk (p : BitVec 64) : Prop :=
  ∃ k < 12, blkAddr k ≤ p.toNat ∧ p.toNat < blkAddr k + blkSize k

/-- **The runtime's state**: its reserved bytes, the heap but the live blocks; the live blocks
`wBl`. -/
def wσ : RtState :=
  ⟨fun p ↦ Rsv p ∨ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 ∧ ¬ InBlk p), wBl⟩

/-- The runtime owns only its reserved bytes and the heap. -/
theorem own_toNat {p : BitVec 64} (h : wσ.own p) :
    p.toNat < 0x9298 ∨ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 ∧ ¬ InBlk p) := h

theorem inBlk_of_wBl {b : Region} (hb : b ∈ wBl) {i : Nat} (hi : i < b.2) :
    InBlk (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨k, hk, rfl⟩ := mem_wBl hb
  have := blkSize_le hk
  exact ⟨k, hk, by addr, by addr⟩

theorem not_inBlk {p : BitVec 64} (h : p.toNat < 0x10000020 ∨ heapTop ≤ p.toNat) : ¬ InBlk p := by
  rintro ⟨k, hk, h1, h2⟩
  have := blk_end hk
  simp only [blkAddr, heapTop] at *
  omega

/-- A byte below a block, its header, is no block's. -/
theorem not_inBlk_hdr {p : BitVec 64} {k : Nat} (hk : k < 12) (h1 : blkAddr k - 8 ≤ p.toNat)
    (h2 : p.toNat < blkAddr k) : ¬ InBlk p := by
  rintro ⟨k', hk', h3, h4⟩
  rcases Nat.lt_or_ge k' k with hlt | hge
  · have := blkSize_small (show k' < 11 by omega)
    simp only [blkAddr] at *
    have : 0x200 * k' + 0x200 ≤ 0x200 * k := by omega
    omega
  · simp only [blkAddr] at *
    rcases Nat.lt_or_ge k k' with hlt' | hge'
    · have : 0x200 * k + 0x200 ≤ 0x200 * k' := by omega
      omega
    · have : k = k' := by omega
      subst this
      omega

theorem toNat_rsvAdd {b : BitVec 64} {i : Nat} (hb : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ hb

/-- **The heap with the twelve blocks live.** -/
theorem heapInv : HeapInv wσ wmem heapTop := by
  refine ⟨heapWord (o := 0) (by decide) (by decide) (by decide) (by decide), by decide, by decide,
    by decide, fun i hi ↦ .inr ?_, fun p h1 h2 ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := by
      rw [toNat_rsvAdd (by simp [bumpW, bumpAddr]; omega)]; rfl
    exact ⟨by omega, by omega, not_inBlk (by rw [e]; omega)⟩
  · have h1' : heapTop ≤ p.toNat := h1
    have h2' : p.toNat < 0x20000000 := h2
    exact ⟨.inr ⟨by simp only [heapTop] at h1'; omega, h2', not_inBlk (.inr h1')⟩, by
      rw [wmem_get]; rfl⟩
  · obtain ⟨k, hk, rfl⟩ := mem_wBl hb
    have hs := blkSize_le hk
    have e : (A (blkAddr k) - 8#64).toNat = 0x10000000 + (0x18 + 0x200 * k) := by
      simp only [A, blkAddr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine ⟨by simp only [A, blkAddr, BitVec.toNat_ofNat, heapStart]; omega,
      by simp only [A, blkAddr, BitVec.toNat_ofNat, heapTop]; omega,
      heapWord e (by omega) (lt_of_le_of_lt hs.2 (by decide)) fun i hi ↦ ?_, fun i hi ↦ .inr ?_⟩
    · unfold heapByte
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega),
        show (0x18 + 0x200 * k + i - 0x18) / 0x200 = k by omega,
        show (0x18 + 0x200 * k + i - 0x18) % 0x200 = i by omega]
    · have e' : (A (blkAddr k) - 8#64 + BitVec.ofNat 64 i).toNat = blkAddr k - 8 + i := by
        rw [toNat_rsvAdd (by rw [e]; omega), e]; simp only [blkAddr]; omega
      refine ⟨by rw [e']; simp only [blkAddr]; omega, by rw [e']; simp only [blkAddr]; omega,
        not_inBlk_hdr hk (by rw [e']; omega) (by rw [e']; simp only [blkAddr]; omega)⟩
  · have rsv : ∀ a : BitVec 64, ∀ n i : Nat, a.toNat + n ≤ 0x9298 → i < n →
        wσ.own (a + BitVec.ofNat 64 i) ∧ (wmem.get? (a + BitVec.ofNat 64 i)).isSome :=
      fun a n i h hi ↦ ⟨.inl (by unfold Rsv; rw [toNat_rsvAdd (by omega)]; omega),
        by rw [wmem_get]; rfl⟩
    have ht : (topoW + 16#64).toNat = 0x8010 := by decide
    refine ⟨fun i hi ↦ rsv _ 24 i (by decide) hi,
      .inl ⟨1, wordAt_wmem (by rw [ht]; decide) (by decide) fun i hi ↦ ?_, by decide⟩,
      fun i hi ↦ rsv _ 16 i (by decide) hi, fun _ i hi ↦ rsv _ areaBytes i (by decide) hi⟩
    rw [ht, byteAt_rsv (by omega)]
    have : i < 4 := hi
    match i, this with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide

/-- The live blocks are apart from the runtime's memory and from each other, and mapped. -/
theorem liveApart : LiveApart wσ wmem := by
  refine ⟨fun b hb i hi ho ↦ ?_, by unfold LiveDisjoint wσ wBl Apart; decide, fun b hb ↦ ?_⟩
  · have hin := inBlk_of_wBl hb hi
    rcases ho with ho | ⟨-, -, hn⟩
    · obtain ⟨k, hk, h1, -⟩ := hin
      unfold Rsv at ho
      simp only [blkAddr] at h1
      omega
    · exact hn hin
  · obtain ⟨k, hk, rfl⟩ := mem_wBl hb
    have := blkSize_le hk
    have e : (A (blkAddr k)).toNat = blkAddr k := toNat_A (by simp only [blkAddr]; omega)
    exact ⟨wmem_mapped _ _, by unfold NoWrap; rw [e]; simp only [blkAddr]; omega, by
      intro h
      have h' := congrArg BitVec.toNat (show A (blkAddr k) = 0 from h)
      have h0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [e] at h'
      simp only [blkAddr] at h'
      omega, by omega⟩

/-- The GOT's slots, `runtimeSyms` in order. -/
theorem runtimeSyms_idx : ∀ l ∈ runtimeSyms,
    runtimeSyms.idxOf l < 12 ∧ runtimeSyms.getD (runtimeSyms.idxOf l) "" = l := by
  decide

theorem gotAddr_toNat {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 0xA000 + 8 * runtimeSyms.idxOf l + i := by
  have := (runtimeSyms_idx l hl).1
  rw [host_got l hl, toNat_rsvAdd (by simp; omega), toNat_rsvAdd (by simp; omega)]
  simp only [gotW, BitVec.toNat_ofNat]

/-- A stack of `n` bytes below RSP, of a machine whose RSP is `wm`'s: above `0x40000000`. -/
theorem scratchRet_toNat' {m : MachineData} (hm : rspOf m = A rspA) {n : Nat}
    (hn : n + 8 ≤ 0x40000000) {p : BitVec 64}
    (h : scratchRet m n p) : 0x40000000 ≤ p.toNat ∧ p.toNat < rspA + 8 := by
  unfold scratchRet at h
  rw [hm] at h
  have hb : (A rspA - BitVec.ofNat 64 n).toNat = rspA - n :=
    toNat_A_sub (by decide) (by simp only [rspA]; omega)
  have := toNat_of_inRange (by rw [hb]; simp only [rspA]; omega) h
  rw [hb] at this
  simp only [rspA] at *
  omega

theorem scratchRet_toNat {n : Nat} (hn : n + 8 ≤ 0x40000000) {p : BitVec 64}
    (h : scratchRet wm n p) : 0x40000000 ≤ p.toNat ∧ p.toNat < rspA + 8 :=
  scratchRet_toNat' wm_rsp hn h

/-- **The runtime's precondition**, for a stack of `n` bytes, on any machine with `wm`'s memory
and RSP (the other registers free). -/
theorem rtPre' {m : MachineData} (hd : m.dmem = wmem) (hm : rspOf m = A rspA) {n : Nat}
    (hn : n + 8 ≤ 0x40000000) : RtPre wrt n wσ m := by
  rw [show RtPre wrt n wσ m = (StackOk m n ∧ wrt.Inv wσ wmem ∧ LiveApart wσ wmem ∧
    (∀ p, scratchRet m n p → ¬ wσ.own p) ∧ GotSlots wσ wmem ∧ GotOffStack m n) by
      rw [← hd]; rfl]
  refine ⟨⟨by rw [hm]; simp only [A, rspA, BitVec.toNat_ofNat]; omega,
      by rw [hm]; decide, by rw [hd]; exact wmem_mapped _ _⟩, ⟨heapTop, heapInv⟩, liveApart,
    fun p hp ho ↦ ?_, ⟨fun l hl ↦ ⟨?_, ?_, fun i hi ho ↦ ?_⟩, fun b hb l hl i hi hin ↦ ?_, ?_⟩,
    fun l hl i hi hs ↦ ?_⟩
  · have := scratchRet_toNat' hm hn hp
    rcases own_toNat ho with h | h <;> omega
  · obtain ⟨hj, hl'⟩ := runtimeSyms_idx l hl
    refine wordAt_wmem (a := gotAddr l)
      (by have := gotAddr_toNat hl (i := 0) (by decide); simp at this; omega)
      (BitVec.isLt _) fun i hi ↦ ?_
    have e0 : (gotAddr l).toNat = 0xA000 + 8 * runtimeSyms.idxOf l := by
      simpa using gotAddr_toNat hl (i := 0) (by decide)
    have e := gotAddr_toNat hl hi
    rw [toNat_rsvAdd (by omega)] at e
    rw [e, Nat.add_assoc, byteAt_got (by omega), gotByte,
      show (8 * runtimeSyms.idxOf l + i) / 8 = runtimeSyms.idxOf l by omega,
      show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega, hl']
  · have := gotAddr_toNat hl (i := 0) (by decide)
    have := (runtimeSyms_idx l hl).1
    unfold NoWrap
    simp at *
    omega
  · have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    rcases own_toNat ho with h | ⟨h, -⟩ <;> omega
  · obtain ⟨k, hk, rfl⟩ := mem_wBl hb
    have := blkSize_le hk
    have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    have := toNat_of_inRange (by addr) hin
    simp only [A, blkAddr, BitVec.toNat_ofNat] at *
    omega
  · exact ProverAsm.Runtime.gotPairwise_of (base := 0xA000) fun l hl ↦ by
      simpa using gotAddr_toNat hl (i := 0) (by decide)
  · have := scratchRet_toNat' hm hn hs
    have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    omega

/-- **The runtime's precondition**, for a stack of `n` bytes. -/
theorem rtPre {n : Nat} (hn : n + 8 ≤ 0x40000000) : RtPre wrt n wσ wm := rtPre' rfl rfl hn

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
