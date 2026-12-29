module

public import ProverX64V3Clmul.Shim.Start.Insert.Post

/-!
# The hint map's `insert`: the table after the insert, and the postcondition

From what the exit leaves in memory (the bytes written, `Wn`, and memory as at the entry
elsewhere):

- `Facts.mirror`: the mirror's place the code computes, `((slot - 16) & mask) + 16`, is
  `mirrorPos` (`mirror_mod`), and it is the slot itself or past the buckets (`Shape.mirrorPos_eq`);
- `Facts.table`: the header and the block hold `setSlot slot key v (h2 hs)`;
- `Facts.post`: `StartK.InsertPost`, the runtime untouched (`σ' = σ`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

variable [Host] {c : Ctx}

/-- **The mirror's place**: `((i - 16) & mask) + 16`, on 64 bits, is `mirrorPos`. -/
theorem Facts.mirror (he : Facts c) {i : Nat} (hi : i ≤ c.M) :
    ((BitVec.ofNat 64 i + 18446744073709551600#64) &&& BitVec.ofNat 64 c.M).toNat + 16 =
      mirrorPos c.M i := by
  have hM58 := he.M_lt58
  obtain ⟨b, hb⟩ := he.rep.pow2
  have hb58 : b ≤ 64 := by
    by_contra hgt
    have h1 : 2 ^ 58 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ b < 2 ^ 58 := hb ▸ hM58
    omega
  have hW : c.M + 1 ∣ 2 ^ 64 := by
    rw [show c.M + 1 = 2 ^ b from hb]
    exact Nat.pow_dvd_pow 2 hb58
  have hW16 : 16 * (c.M + 1) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_of_lt hM58)) (by decide)
  have hi64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi (Nat.lt_trans (Nat.lt_succ_self _)
    (Nat.lt_trans hM58 (by decide)))
  rw [BitVec.toNat_and, he.toNat_M, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
    show (18446744073709551600#64).toNat = 2 ^ 64 - 16 from rfl, mirror_mod ⟨b, hb⟩ hW hW16]
  rfl

/-- The mirror is the slot itself or past the buckets. -/
theorem Facts.mirror_cases (he : Facts c) {i : Nat} (hi : i ≤ c.M) :
    mirrorPos c.M i = i ∨ c.M < mirrorPos c.M i := by
  show mirrorPos c.t.mask i = i ∨ c.t.mask < mirrorPos c.t.mask i
  have hi' : i ≤ c.t.mask := hi
  obtain ⟨h1, h2⟩ := he.rep.shape.mirrorPos_eq hi'
  by_cases h16 : 16 ≤ c.t.mask + 1
  · by_cases hi16 : 16 ≤ i
    · exact .inl ((h1 h16).1 hi16)
    · right; rw [(h1 h16).2 (by omega)]; omega
  · right; rw [h2 (by omega)]; omega

theorem mirrorPos_lt (M i : Nat) : mirrorPos M i < M + 17 := by
  have := Nat.mod_lt (i + 16 * M) (show 0 < M + 1 by omega)
  unfold mirrorPos
  omega

/-- **What the exit leaves**: memory as at the entry outside the bytes written; `out`'s word all
ones; the header's counts; the slot's byte and its mirror the key's `h2`; the slot's bucket the key
and the value. -/
structure Left (c : Ctx) (i : Nat) (d : DataMem) : Prop where
  same : ∀ a : BitVec 64, ¬ Wn c i (mirrorPos c.M i) a.toNat → d.get? a = c.m0.dmem.get? a
  out : WordAt d c.out 8 (2 ^ 64 - 1)
  growth : WordAt d (c.hdr + 16#64) 8 (c.t.setSlot i c.key c.v (h2 c.hs)).growth
  items : WordAt d (c.hdr + 24#64) 8 (c.t.items + 1)
  mir : d.get? (c.ctrl + BitVec.ofNat 64 (mirrorPos c.M i)) = some (h2 c.hs)
  slot : d.get? (c.ctrl + BitVec.ofNat 64 i) = some (h2 c.hs)
  bucket : hintE d (bucketAt c.ctrl 32 i) c.key c.v

/-- **The table after the insert.** -/
theorem Facts.table (he : Facts c) {i : Nat} (hi : i ≤ c.M) {d : DataMem} (hL : Left c i d) :
    RawTableAtBy 32 hintE d c.hdr c.ctrl (c.t.setSlot i c.key c.v (h2 c.hs)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := he.lay
  have hmpl := mirrorPos_lt c.M i
  have hmpM := he.mirror_cases hi
  have hM58 := he.M_lt58
  have hMM : c.M = c.t.mask := rfl
  have hmm : mirrorPos c.t.mask i = mirrorPos c.M i := rfl
  have hsm : (c.t.setSlot i c.key c.v (h2 c.hs)).mask = c.M := rfl
  have hcl : ctrlLen (c.t.setSlot i c.key c.v (h2 c.hs)).mask = c.M + 16 := rfl
  have hhdr : ∀ o < 16, d.get? (c.hdr + BitVec.ofNat 64 o) = c.m0.dmem.get? (c.hdr + BitVec.ofNat 64 o) :=
    fun o ho ↦ hL.same _ (by unfold Wn; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine ⟨he.tab.ptr.of_agree fun j hj ↦ hhdr _ (by omega),
    he.tab.mask.of_agree fun j hj ↦ by rw [addr_add]; exact hhdr _ (by omega), hL.growth, hL.items,
    he.tab.align, fun j hj ↦ ?_, fun i' hi' hf' ↦ ?_⟩
  · show _ = some (if j = i ∨ j = mirrorPos c.t.mask i then h2 c.hs else c.t.ctrl j)
    have hj' : j < c.M + 16 := hj
    split
    · rename_i hji
      rcases hji with rfl | rfl
      · exact hL.slot
      · exact hL.mir
    · rename_i hji
      rw [hL.same _ (by unfold Wn; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
      exact he.tab.ctrlBytes j hj
  · by_cases hii : i' = i
    · subst hii
      show hintE d _ (if i' = i' then c.key else c.t.key i') (if i' = i' then c.v else c.t.val i')
      simp only [↓reduceIte]
      exact hL.bucket
    · have hne : ¬ (i' = i ∨ i' = mirrorPos c.M i) := fun h ↦ h.elim hii fun h ↦ by
        rcases hmpM with h' | h' <;> omega
      have hfull : c.t.Full i' := by
        unfold Full at hf' ⊢
        have : (c.t.setSlot i c.key c.v (h2 c.hs)).ctrl i' = c.t.ctrl i' := by
          show (if i' = i ∨ i' = mirrorPos c.t.mask i then h2 c.hs else c.t.ctrl i') = _
          simp only [hne, ↓reduceIte]
        rwa [this] at hf'
      show hintE d _ (if i' = i then c.key else c.t.key i') (if i' = i then c.v else c.t.val i')
      simp only [hii, ↓reduceIte]
      have hi'' : i' ≤ c.M := hi'
      have hbt' := he.bucket_toNat hi''
      have hbt'' : (bucketAt c.ctrl 32 i').toNat + 32 * (i' + 1) = c.ctrl.toNat := by
        rw [hbt']; omega
      refine hintE_agree (he.tab.elems i' hi'' hfull) fun o ho ↦ hL.same _ ?_
      unfold Wn
      rw [toNat_add_ofNat _ _ (by omega)]
      omega

/-- **The runtime after the exit**: untouched, the bytes written none of its. -/
theorem Facts.rtpost (he : Facts c) {i : Nat} (hi : i ≤ c.M) {d : MachineData}
    (hsaved : Saved c.m0 d) (hL : Left c i d.dmem) :
    RtPost c.rt c.S c.σ c.σ (fun p ↦ InRange c.hdr 32 p ∨ InRange c.out 24 p ∨
      InRegions (block 32 c.ctrl c.t.mask) p) c.m0 d := by
  have hmpl := mirrorPos_lt c.M i
  refine ⟨rtPost_saved (R := c.σ.own) (Saved.toRel hsaved) fun _ h ↦ h, ?_, ?_, ?_, fun p h ↦ .inl h, ?_, rfl, rfl⟩
  · exact c.rt.inv_frame c.σ c.m0.dmem d.dmem he.inv fun p hp ↦
      hL.same p fun hW ↦ he.cover_own hi hmpl hW hp
  · exact ⟨he.liveApart.1, he.liveApart.2.1, fun b hb ↦
      ⟨fun j hj ↦ hsaved.2 _ ((he.liveApart.2.2 b hb).1 j hj), (he.liveApart.2.2 b hb).2⟩⟩
  · intro p hp
    refine hL.same p fun hW ↦ hp ?_
    rcases he.cover hi hmpl hW with h | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr (.inl h))))
    · exact .inr (.inr (.inl (.inr (.inr ⟨(c.blkB, c.blkN), by rw [he.blk_eq]; exact List.mem_singleton_self _, h⟩))))
  · exact ⟨fun l hl ↦ ⟨(he.got.1 l hl).1.of_agree fun j hj ↦ hL.same _ (he.cover_got hi hmpl hl hj),
      (he.got.1 l hl).2⟩, he.got.2⟩

/-- **`insert`'s postcondition**, from what the exit leaves. -/
theorem Facts.post (he : Facts c) {i : Nat} (hfis : c.t.findInsertSlot c.hs = some i)
    {d : MachineData} (hsaved : Saved c.m0 d) (hdf : d.df = false) (hL : Left c i d.dmem) :
    StartK.InsertPost sipU32 c.rt c.S c.σ c.k0 c.k1 c.ctrl c.t c.mp c.v c.m0 d := by
  obtain ⟨hle, -, -⟩ := he.rep.findInsertSlot_spec hfis
  have hmpl := mirrorPos_lt c.M i
  have hrep : (c.t.setSlot i c.key c.v (h2 c.hs)).Rep (sipU32 c.k0 c.k1)
      (fun k ↦ if k = c.key then some c.v else c.mp k) :=
    he.rep.insert he.absent (sipU32_lt _ _ _) hfis fun _ ↦ he.grow
  have hgr : (c.t.setSlot i c.key c.v (h2 c.hs)).growth + 1 ≥ c.t.growth := by
    show c.t.growth ≤ (if c.t.ctrl i = ctrlEmpty then c.t.growth - 1 else c.t.growth) + 1
    split <;> omega
  have hout : fieldOf d.dmem c.out 0 = 2 ^ 64 - 1 := by
    show wordOf d.dmem (c.out + BitVec.ofNat 64 (8 * 0)) 8 = _
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact hL.out.2
  have hhole : HoleKept c.m0 d := HoleKept.of_sameOutside (R := fun p ↦ Wn c i (mirrorPos c.M i) p.toNat)
    (fun p h ↦ hL.same p h) fun p h ↦ he.cover_mapped hle hmpl h
  exact ⟨hdf, c.σ, c.t.setSlot i c.key c.v (h2 c.hs), he.rtpost hle hsaved hL, fun p h ↦ .inl h, rfl,
    he.table hle hL, hrep, rfl, hgr, hout, hhole⟩

end

end ProverX64V3Clmul.Shim.Start.Insert
