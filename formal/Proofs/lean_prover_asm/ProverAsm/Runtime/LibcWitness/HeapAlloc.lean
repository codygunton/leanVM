module

public import ProverAsm.Runtime.LibcWitness.Core
import ProverAsm.Heavy

/-!
# An allocation as a change of memory

`HeapInv.alloc`: from the witness's heap at the bump value `h`, a memory with the two words that `malloc` writes, the
bump word and the block's header, is the heap with one more live block, `n` bytes at `h + 16`. No code runs here. It
gives a state with a live block to a witness that writes its memory down.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- **An allocation of `n` bytes at the bump value `h`**, from its two words. -/
theorem HeapInv.alloc [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {h n : Nat}
    (hi : HeapInv σ m.dmem h) (hla : LiveApart σ m.dmem) (hg : GotSlots σ m.dmem) (h0 : 0 < n)
    (hn : h + n ≤ 0x1fffffe0) (hw0 : WordAt d bumpW 8 (bumpNext h n)) (hwH : WordAt d (BitVec.ofNat 64 (h + 8)) 8 n)
    (hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) →
      ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → d.get? p = m.dmem.get? p) (hk : Kept m.dmem d) :
    AllocOk σ m d (BitVec.ofNat 64 (h + 16)) n ∧
      HeapInv (grant σ (BitVec.ofNat 64 (h + 16)) n) d (bumpNext h n) := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hal := hi.al
  have hbw : bumpW.toNat = 0x10000000 := rfl
  generalize hqe : BitVec.ofNat 64 (h + 16) = q
  have hq : q.toNat = h + 16 := by rw [← hqe, BitVec.toNat_ofNat]; omega
  have hqn : NoWrap q n := by unfold NoWrap; omega
  have hq8 : q - 8#64 = BitVec.ofNat 64 (h + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hnotq : ∀ p : BitVec 64, p.toNat < h + 16 ∨ h + 16 + n ≤ p.toNat → ¬ InRange q n p := fun p hp' => by
    rw [inRange_iff hqn, hq]
    omega
  have hhdr : ∀ x : BitVec 64, ∀ i < 8, 8 ≤ x.toNat → (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
    intro x i hi' hx
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  have hfree : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < 0x20000000 → σ.own p ∧ (m.dmem.get? p).isSome :=
    fun p h1 h2 => hi.free p h1 h2
  have hqi : ∀ i < max n 1, (q + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi' => by
    rw [BitVec.toNat_add, hq, BitVec.toNat_ofNat]
    omega
  have hne : q ≠ 0 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [hq] at this
    have e : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have hbump : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → p.toNat < 0x10000008 →
      ∃ i < 8, p = bumpW + BitVec.ofNat 64 i := fun p h1 h2 =>
    ⟨p.toNat - 0x10000000, by omega, BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hbw, BitVec.toNat_ofNat]
      omega)⟩
  have hsame : SameOutside m.dmem d σ.own := fun p hp' => by
    refine hout p (fun ⟨h1, h2⟩ => hp' ?_) fun ⟨h1, h2⟩ => hp' (hfree p (by omega) (by omega)).1
    obtain ⟨i, h3, rfl⟩ := hbump p h1 h2
    exact hi.ownBump i (by omega)
  have hmap : Mapped d q n := fun i hi' => by
    have := hqi i (by omega)
    exact hk _ (hfree _ (by omega) (by omega)).2
  have hown : ∀ i < max n 1, σ.own (q + BitVec.ofNat 64 i) := fun i hi' => by
    have := hqi i hi'
    exact (hfree _ (by omega) (by omega)).1
  have hunm : ∀ p, (m.dmem.get? p).isNone → d.get? p = m.dmem.get? p := fun p hu => by
    have hns : ¬ (m.dmem.get? p).isSome := fun hs => by
      rw [Option.isNone_iff_eq_none.mp hu] at hs
      cases hs
    refine hout p (fun ⟨h1, h2⟩ => hns ?_) fun ⟨h1, h2⟩ => hns (hfree p (by omega) (by omega)).2
    obtain ⟨i, h3, rfl⟩ := hbump p h1 h2
    exact hi.bump.1 _ h3
  obtain ⟨hs, xs, v, hwalk, hv, hthr, hownE⟩ := hi.owns
  have hhs := all_bounds hwalk hthr
  have hog : ∀ p, (grant σ q n).own p ↔ InRange bumpW 16 p ∨ (bumpNext h n ≤ p.toNat ∧ p.toNat < heapEnd) ∨
      InHdr (xs ++ hs ++ [h + 8]) p := by
    rw [← hqe]
    exact own_grant hi.lo hi.al (by unfold bumpNext; show _ ≤ 0x20000000; omega) hhs hownE
  have hhd : ∀ p : BitVec 64, p.toNat < h ∨ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) → ¬ InRange q n p ∧ ¬ Pad q n p :=
    fun p hp' => by
      refine ⟨hnotq p (.inl (by omega)), ?_⟩
      unfold Pad
      rw [hq]
      omega
  have hfr : ∀ p, InHdr (xs ++ hs) p → d.get? p = m.dmem.get? p := fun p hp' => by
    have := hp'.addr hhs (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    exact hout p (by omega) (by omega)
  have hv3 : WordAt d thrW 8 v := hv.of_agree fun i hi' => by
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact hout _ (by rw [e]; omega) (by rw [e]; omega)
  have hthr3 : Thr (grant σ q n) d (bumpNext h n) v (hs ++ [h + 8]) xs :=
    (hthr.frame (by omega) hfr).mono (by unfold bumpNext; omega) (by omega) rfl rfl rfl fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (Nat.le_of_eq hq.symm)
      · exact .inl hb
  have hI : HeapInv (grant σ q n) d (bumpNext h n) := by
    refine ⟨hw0, by unfold bumpNext; show 0x10000010 ≤ _; omega,
      by unfold bumpNext; show _ ≤ 0x20000000; omega, by unfold bumpNext; omega,
      fun i hi' => (hog _).2 (.inl (inRange_ofNat hi' (by decide))), fun p h1 h2 => ?_, fun b hb => ?_,
      ⟨hs ++ [h + 8], xs, v, hwalk.snoc (fun p hp' => hfr p (InHdr.append.2 (.inr hp'))) hwH, hv3, hthr3,
        fun p => by rw [← List.append_assoc]; exact hog p⟩⟩
    · have h2' : p.toNat < 0x20000000 := h2
      have hb' : h ≤ p.toNat := by unfold bumpNext at h1; omega
      exact ⟨(hog p).2 (.inr (.inl ⟨h1, h2⟩)), hk _ (hfree p hb' h2').2⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨by dsimp only; rw [hq]; show 0x10000010 + 16 ≤ _; omega, by dsimp only; rw [hq]; unfold bumpNext; omega,
          by dsimp only; rw [hq8]; exact hwH, fun i hi' => ?_⟩
        have e := hhdr q i hi' (by omega)
        rw [hq] at e
        exact ⟨(hfree _ (by rw [e]; omega) (by rw [e]; omega)).1, hhd _ (.inr (by rw [e]; omega))⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
        have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
        refine ⟨a1, by unfold bumpNext; omega, a3.of_agree fun i hi' => ?_, fun i hi' => ?_⟩
        · have e := hhdr b.1 i hi' (by omega)
          exact hout _ (by rw [e]; omega) (by rw [e]; omega)
        · have e := hhdr b.1 i hi' (by omega)
          exact ⟨a4 i hi', hhd _ (.inl (by rw [e]; omega))⟩
  refine ⟨⟨⟨_, hI⟩, ⟨fun b hb i hi' ⟨ho, hn', _⟩ => ?_, List.pairwise_cons.mpr ⟨fun b hb => .inr ?_, hla.2.1⟩,
    fun b hb => ?_⟩, hsame, hunm, hk, hmap, hqn, hown, by rw [hq]; omega, hne,
    ⟨fun l hl => ⟨(hg.1 l hl).1.of_agree fun i hi' => hsame _ ((hg.1 l hl).2.2 i hi'), (hg.1 l hl).2.1,
      fun i hi' h' => (hg.1 l hl).2.2 i hi' h'.1⟩, fun b hb => ?_, hg.2.2⟩⟩, hI⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hn' (inRange_ofNat hi' (by dsimp only at hi'; omega))
    · exact hla.1 b hb i hi' ho
  -- A live block ends below `h`: its byte at `h` would be the runtime's.
  · obtain ⟨-, a2, -, -⟩ := hi.live b hb
    dsimp only
    rw [hq]
    refine Classical.byContradiction fun hc => hla.1 b hb (h - b.1.toNat) (by omega) ?_
    have e : (b.1 + BitVec.ofNat 64 (h - b.1.toNat)).toNat = h := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact (hfree _ (by omega) (by omega)).1
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hmap, hqn, hne, by dsimp only; omega, h0, by dsimp only; omega⟩
    · exact ⟨fun i hi' => hk _ ((hla.2.2 b hb).1 i hi'), (hla.2.2 b hb).2⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact gotApart_of_own hg fun i hi' => hown i (by dsimp only at hi'; omega)
    · exact hg.2.1 b hb

end

#guard_axioms HeapInv.alloc

end ProverAsm.Runtime.LibcWitness
