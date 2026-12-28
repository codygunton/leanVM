module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.SlotStep
public import ProverAsm.Model.HashTable.Rehash

/-!
# `next` (x86-64): the store

- `setSlot_other`, `noDel_set`, `mirror_eval`, `mirror_le`: the table with a bucket set.
- `tbl_set`: the table in memory after the writes of an insert.
- `modify_last`: the new name's pop.
- `s_store` (`22`): the slot's control byte. `s_mirror` (`23`): its mirror, the bucket, the counts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy h2 ctrlEmpty ctrlDeleted bucketAt)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Pool.Fixups (and_mask_mod)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

/-! ## The table with a bucket set -/

section
variable {t : RawTable String Nat} {tm : String → Option Nat} {I : Nat} {s : String} {v : Nat} {b : UInt8}

theorem setSlot_other (hs : t.Shape) {j : Nat} (hi : I ≤ t.mask) (hj : j ≤ t.mask) (hne : j ≠ I) : (t.setSlot I s v b).ctrl j = t.ctrl j := by
  have hn : ¬ (j = I ∨ j = mirrorPos t.mask I) := by
    rintro (h | h)
    · exact hne h
    · exact (hs.mirrorPos_ne hi hj (Ne.symm hne)).1 h.symm
  simp only [RawTable.setSlot, hn, ↓reduceIte]

/-- A bucket of a table with no `DELETED` byte is full or `EMPTY`. -/
theorem noDel_empty (hs : t.Shape) (hd : NoDeleted t) (hi : I ≤ t.mask) (hf : ¬ t.Full I) : t.ctrl I = ctrlEmpty := by
  rcases hs.ctrlOk I hi with h | h | h
  · exact h
  · have hd : ((List.range (t.mask + 1)).filter fun i ↦ t.ctrl i == ctrlDeleted).length = 0 := hd
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hd
    exact absurd (by rw [h]; exact beq_self_eq_true _) (hd I (List.mem_range.mpr (by omega)))
  · exact absurd h hf

theorem noDel_set (hs : t.Shape) (hd : NoDeleted t) (hi : I ≤ t.mask) (hb : b.toNat < 0x80) : NoDeleted (t.setSlot I s v b) := by
  have hd : ((List.range (t.mask + 1)).filter fun i ↦ t.ctrl i == ctrlDeleted).length = 0 := hd
  show ((List.range (t.mask + 1)).filter fun i ↦ (t.setSlot I s v b).ctrl i == ctrlDeleted).length = 0
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hd ⊢
  intro j hj
  by_cases hne : j = I
  · subst hne
    rw [show (t.setSlot j s v b).ctrl j = b by simp only [RawTable.setSlot, true_or, ↓reduceIte], beq_iff_eq]
    rintro rfl
    exact absurd hb (by decide)
  · rw [setSlot_other hs hi (by have := List.mem_range.mp hj; omega) hne]
    exact hd j hj

/-- `set_ctrl`'s mirror: `((I - 16) & mask) + 16`. -/
theorem mirror_eval (hs : t.Shape) (hm : t.mask < 2 ^ 60) : ((BitVec.ofNat 64 I + BitVec.ofNat 64 18446744073709551600) &&&
    BitVec.ofNat 64 t.mask) = BitVec.ofNat 64 (mirrorPos t.mask I - 16) := by
  obtain ⟨b, hb⟩ := hs.pow2
  have hb64 : b ≤ 60 := Classical.byContradiction fun h ↦ by
    have : 2 ^ 61 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : t.mask + 1 ∣ 2 ^ 64 := by rw [hb]; exact Nat.pow_dvd_pow 2 (by omega)
  have e : (I + 18446744073709551600) % (t.mask + 1) = (I + 16 * t.mask) % (t.mask + 1) := by
    have h1 : (I + 18446744073709551600 + (t.mask + 1) * 16) % (t.mask + 1) = (I + 18446744073709551600) % (t.mask + 1) :=
      Nat.add_mul_mod_self_left _ _ _
    have h2 : (I + 16 * t.mask + (t.mask + 1) * q) % (t.mask + 1) = (I + 16 * t.mask) % (t.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, ← hq]
    congr 1
    omega
  rw [← BitVec.ofNat_add, and_mask_eq (Nat.lt_trans hm (by decide)), BitVec.toNat_ofNat, and_mask_mod (Nat.lt_trans hm (by decide)),
    hs.and_mask, e, mirrorPos, Nat.add_sub_cancel]

theorem mirror_le (t : RawTable String Nat) (I : Nat) : 16 ≤ mirrorPos t.mask I ∧ mirrorPos t.mask I ≤ t.mask + 16 := by
  have := Nat.mod_lt (I + 16 * t.mask) (show 0 < t.mask + 1 by omega)
  unfold mirrorPos
  omega

theorem h2_byte (x : Nat) (hx : x < 2 ^ 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 57))) 0 = h2 x := by
  have e : (BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 57)).toNat = x / 2 ^ 57 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount Width.W64 (BitVec.ofNat 64 57) = 57 from by decide]
    show ((BitVec.ofNat 64 x) >>> 57).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, e, h2]
  apply UInt8.toNat_inj.mp
  simp

/-- **The table in memory after an insert's writes**, `M` the mirror's position. -/
theorem tbl_set {N : BitVec 64 → Prop} {d d' : DataMem} {a ctrl : BitVec 64} (h : RawTableAtBy 24 (strEntryIn N) d a ctrl t) (hs : t.Shape)
    (hI : I ≤ t.mask) (hN : BlkN ctrl t.mask) (ho : ∀ q, InRange a 16 q ∨ InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q →
      ¬ InRange (bucketAt ctrl 24 I) 24 q → q ≠ ctrl + BitVec.ofNat 64 I → q ≠ ctrl + BitVec.ofNat 64 (mirrorPos t.mask I) →
      d'.get? q = d.get? q) (hoff : ∀ q, InRange a 16 q → ¬ InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q)
    (hn : ∀ q, N q → d'.get? q = d.get? q) (hi : d'.get? (ctrl + BitVec.ofNat 64 I) = some b)
    (hM : d'.get? (ctrl + BitVec.ofNat 64 (mirrorPos t.mask I)) = some b)
    (hg : WordAt d' (a + 16#64) 8 (t.setSlot I s v b).growth) (hit : WordAt d' (a + 24#64) 8 (t.items + 1))
    (he : strEntryIn N d' (bucketAt ctrl 24 I) s v) : RawTableAtBy 24 (strEntryIn N) d' a ctrl (t.setSlot I s v b) := by
  obtain ⟨hM1, hM2⟩ := mirror_le t I
  have hc : ∀ {j}, j < t.mask + 17 → InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 (ctrl + BitVec.ofNat 64 j) := fun {j} hj ↦ by
    have := (hN.ctrl_in (j := j) (n := 1) hj (by omega)).byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hbk : ∀ {i q}, i ≤ t.mask → InRange (bucketAt ctrl 24 i) 24 q → InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q :=
    fun {i q} hi hq ↦ range_of_within (hN.bk_in (k := 0) (n := 24) hi (by decide)) (by rwa [BitVec.add_zero])
  have hw : ∀ {o x : Nat}, o + 8 ≤ 16 → WordAt d (a + BitVec.ofNat 64 o) 8 x → WordAt d' (a + BitVec.ofNat 64 o) 8 x := fun ho' hw' ↦
    word_agree hw' fun q hq ↦ by
      have h16 := inRange_sub hq ho' (by decide)
      exact ho q (.inl h16) (fun h' ↦ hoff q h16 (hbk hI h')) (fun h' ↦ hoff q h16 (h' ▸ hc (by omega)))
        fun h' ↦ hoff q h16 (h' ▸ hc (by omega))
  refine ⟨?_, hw (o := 8) (by decide) h.mask, hg, hit, h.align, fun j hj ↦ ?_, fun j hj hf ↦ ?_⟩
  · have := hw (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h.ptr)
    rwa [BitVec.add_zero] at this
  · have hj' : j < t.mask + 17 := by
      have h : j < HashTable.ctrlLen t.mask := hj
      unfold HashTable.ctrlLen at h
      omega
    show _ = some (if j = I ∨ j = mirrorPos t.mask I then b else t.ctrl j)
    by_cases hx : j = I ∨ j = mirrorPos t.mask I
    · rw [ite_eq_left hx]
      rcases hx with rfl | hx
      · exact hi
      · rw [hx]; exact hM
    · rw [ite_eq_right hx, ← h.ctrlBytes j hj]
      rw [not_or] at hx
      exact ho _ (.inr (hc (by omega))) (hN.ctrl_bk hI (by omega)) (hN.ctrl_ne (by omega) (by omega) hx.1)
        (hN.ctrl_ne (by omega) (by omega) hx.2)
  · have hj' : j ≤ t.mask := hj
    show strEntryIn N d' _ (if j = I then s else t.key j) (if j = I then v else t.val j)
    by_cases hx : j = I
    · subst hx
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact he
    · rw [ite_eq_right hx, ite_eq_right hx]
      have hf' : t.Full j := by
        unfold RawTable.Full at hf ⊢
        rwa [setSlot_other hs hI hj' hx] at hf
      refine strEntryIn_agree (h.elems j hj' hf') (fun q hq ↦ ?_) hn
      obtain ⟨i, hi', rfl⟩ := at_off hq
      exact ho _ (.inr (hbk hj' hq)) (hN.bk_bk hj' hI hx hi') (hN.bk_ctrl hj' (by omega) hi') (hN.bk_ctrl hj' (by omega) hi')

/-- **The new name's first pop.** -/
theorem modify_last (l : List (String × Nat)) (s : String) :
    (l ++ [(s, 0)]).modify l.length (fun q ↦ (q.1, q.2 + 1)) = l ++ [(s, 1)] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, List.length_cons, List.modify_succ_cons, ih, List.cons_append]

end

section
variable [Kraken.Labels] {E : Env}

theorem r14_eval {n : Nat} (h : E.vars 49 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) : r14S.eval E = BitVec.ofNat 64 n := by
  simp only [r14S, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_sub, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The slot's control byte** (`22`). -/
theorem s_store (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 22) (fact c cur 22) g st) : Goal rt k c cur 22 g st := by
  replace hA : c.x.At k cur store (fact c cur 22) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, h49, hT, hin, h54⟩ := hA.at2.p
  have hst := hI.st
  have hlt := hst.maskLt
  have hsm := hst.small
  have hle := (hst.rep.findInsertSlot_spec hin).1
  have e53 : g 53 = BitVec.ofNat 64 (g 53).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hM1, hM2⟩ := mirror_le t (g 53).toNat
  have hr7 : (store.envAt k g st.data).regions[7]? = some (g 68, 1) := regions_tail (B := store) (more := [(68, 1)]) rfl g (Nat.le_refl 7)
  have h68 : g 68 = ctrl + g 53 := by
    have h1 := alias_of hA (x := .bin .add .W64 (.var 38) (.var 53)) (o := 0) (by decide)
    rw [Env.base_eq hr7] at h1
    have h2' : (Sym.bin .add .W64 (.var 38) (.var 53)).eval (store.envAt k g st.data) = ctrl + g 53 := by
      show BinOp.apply .add .W64 (g 38) (g 53) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.1]
    exact (h1.trans (BitVec.add_zero _)).symm.trans h2'
  refine hA.walk hp wStore ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.at2.wf
  have hheld := hst.held.kept hk
  have hσ : ∀ j < 60, gOf σMirror (store.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 60) (by decide) hj _
  have hms : mirrorS.eval (store.envAt k g st.data) = BitVec.ofNat 64 (mirrorPos t.mask (g 53).toNat - 16) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 53) (BitVec.ofNat 64 18446744073709551600)) (g 39) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hT.2, ← mirror_eval hst.rep.shape hsm, ← e53]
  have e69 : gOf σMirror (store.envAt k g st.data) 69 = ctrl + BitVec.ofNat 64 (mirrorPos t.mask (g 53).toNat) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 38) (mirrorS.eval (store.envAt k g st.data))) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hms, hT.1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel hM1]
  have hb0 := bucket_eval (E := store.envAt k g st.data) (i := .var 53) e53 hT.1
  have e61 : gOf σMirror (store.envAt k g st.data) 61 = bucketAt ctrl 24 (g 53).toNat := hb0.2
  obtain ⟨w1, w2, w3⟩ := ctrl_win hst hI.mask0 (j := mirrorPos t.mask (g 53).toNat) (n := 1) (by omega) (by decide) (B := mirror) (r := 7)
    (by decide)
  obtain ⟨hbm, hN, -⟩ := hst.blk hI.mask0
  have hw := hN.bk_in (k := 0) (n := 24) hle (by decide)
  rw [BitVec.add_zero] at hw
  have hap : Apart (ctrl + BitVec.ofNat 64 (mirrorPos t.mask (g 53).toNat)) 1 (bucketAt ctrl 24 (g 53).toNat) 24 := by
    have h1 := hN.ctrl_bk hle (j := mirrorPos t.mask (g 53).toNat) (by omega)
    rw [inRange_iff (hN.bk_noWrap hle)] at h1
    unfold Apart
    omega
  have hst0 : InsS c cur (gOf σMirror (store.envAt k g st.data)) { st'.data with dmem := st.data.dmem } s hn (c.names ++ [(s, 0)]) ctrl t := by
    obtain ⟨i, j, x, h3, h4⟩ := hI.hint
    exact ⟨⟨hm.df.trans hI.base.df, hI.base.bg.keep fun j hj ↦ hσ j (by omega)⟩,
      ⟨i, j, x, h3.keep fun j _ hj ↦ hσ j (by omega), h4.keep (hσ _ (by decide)) (hσ _ (by decide))⟩,
      (hσ _ (by decide)).trans hI.g36, hI.absent, hst, hI.room⟩
  have hpc : st'.pc = Host.addrOf (k + mirror.i) := hpc
  refine Goal.to (j' := 23) (stepN (B := mirror) (mB := [(69, 1), (61, 24)]) (ext := []) (al := [(.bin .add .W64 (.var 38) mirrorS, 7, -16),
      (bucketEnd2S, 8, 24)]) (P' := fact c cur 23) he rfl (by decide) rfl rfl hA hm hpc ok_store hst0.base.bg hheld.own (fun j gh n' h ↦ by
      match j, h with
      | 0, h => cases h; exact ⟨e69 ▸ w1, e69 ▸ Within.mapped (hN.ctrl_in (by omega) (by omega)) (hheld.own _ hbm).1, e69 ▸ w3, by decide⟩
      | 1, h =>
        cases h
        exact ⟨e61 ▸ win_blk hbm hw (by decide), e61 ▸ Within.mapped hw (hheld.own _ hbm).1, e61 ▸ Within.noWrap hw (hheld.own _ hbm).2.1,
          by decide⟩
      | _ + 2, h => simp at h) (fun j j2 hne gh n' gh2 n2 h h2 ↦ by
      match j, j2, h, h2 with
      | 0, 0, _, _ => exact absurd rfl hne
      | 1, 1, _, _ => exact absurd rfl hne
      | 0, 1, h, h2 => cases h; cases h2; rw [e69, e61]; exact hap
      | 1, 0, h, h2 => cases h; cases h2; rw [e69, e61]; exact hap.symm
      | _ + 2, _, h, _ => simp at h
      | _, _ + 2, _, h => simp at h) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    ⟨s, hn, ctrl, t, st.data.dmem, hst0, (hσ _ (by decide)).trans h49, ⟨⟨(hσ _ (by decide)).trans hT.1, (hσ _ (by decide)).trans hT.2⟩,
      by rw [hσ _ (by decide)]; exact hin, by rw [hσ _ (by decide), hσ _ (by decide)]; exact h54⟩, ?_, fun q _ hq h1 h2' _ ↦ ?_, hheld⟩)
    μ_fix.2.2.1
  · have hms' : mirrorS.eval (mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data) =
        BitVec.ofNat 64 (mirrorPos t.mask (g 53).toNat - 16) := hms
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data).base 7 = _ from
        Env.base_eq (regions_tail (B := mirror) (more := [(69, 1), (61, 24)]) rfl _ (Nat.le_refl 7)), e69]
      show BinOp.apply .add .W64 (g 38) (mirrorS.eval (mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hms', hT.1]
      obtain ⟨m, hm'⟩ : ∃ m, mirrorPos t.mask (g 53).toNat = m + 16 := ⟨_, (Nat.sub_add_cancel hM1).symm⟩
      rw [hm', Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
        show 16#64 + BitVec.ofInt 64 (-16) = 0#64 from by decide, BitVec.add_zero]
    · have hr8 : (mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data).regions[8]? =
          some (gOf σMirror (store.envAt k g st.data) 61, 24) :=
        regions_tail (B := mirror) (more := [(69, 1), (61, 24)]) rfl _ (by decide)
      rw [show (mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data).base 8 = _ from Env.base_eq hr8, e61]
      exact (bucket_eval (E := mirror.envAt k (gOf σMirror (store.envAt k g st.data)) st'.data) (i := .var 53) e53 hT.1).1
  · have := hm.bytesAt_write hr7 (o := 0) (n := 1) (by decide) (v := .un .trunc .W8 (.bin .shr .W64 (.var 36) (.lit 57)))
      (by rw [mem_store]; decide) 0 (by simp)
    rw [h68, BitVec.add_zero, BitVec.add_zero] at this
    rw [hσ _ (by decide), this]
    refine congrArg some ?_
    show Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (g 36) (BitVec.ofNat 64 57))) 0 = _
    rw [hI.g36, h2_byte _ (strFoldHash_lt s)]
  · refine leafX hA (mA := [(68, 1)]) rfl hI.base.bg hm (ex := [(7, 0, 1)]) (edgeOk2_within ok_store) h1 h2' fun h ↦ hq ?_
    obtain ⟨i, hi, rfl⟩ := at_off (inLim_one hr7 (by decide) h)
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hσ _ (by decide)]
    exact h68

/-- **The mirror, the bucket and the counts** (`23`): the new name is in the table. -/
theorem s_mirror (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 23) (fact c cur 23) g st) : Goal rt k c cur 23 g st := by
  replace hA : c.x.At k cur mirror (fact c cur 23) g st := hA
  obtain ⟨s, hn, ctrl, t, d0, hI, h49, ⟨hT, hin, h54⟩, hcb, hoth, hheld⟩ := hA.at2.p
  have hst := hI.st
  obtain ⟨i, j, x, hh, hnm⟩ := hI.hint
  have hlt := hst.maskLt
  have hsm := hst.small
  have hsh := hst.rep.shape
  obtain ⟨hle, hnf, -⟩ := hst.rep.findInsertSlot_spec hin
  have hem := noDel_empty hsh hst.noDel hle hnf
  have hlen : c.names.length < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) he.fits
  have e53 : g 53 = BitVec.ofNat 64 (g 53).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e53] at hcb hoth
  generalize (g 53).toNat = I at *
  obtain ⟨hM1, hM2⟩ := mirror_le t I
  obtain ⟨hbm, hN, hbe⟩ := hst.blk hI.mask0
  have hr7 : (mirror.envAt k g st.data).regions[7]? = some (g 69, 1) :=
    regions_tail (B := mirror) (more := [(69, 1), (61, 24)]) rfl g (Nat.le_refl 7)
  have hr8 : (mirror.envAt k g st.data).regions[8]? = some (g 61, 24) :=
    regions_tail (B := mirror) (more := [(69, 1), (61, 24)]) rfl g (by decide)
  have hr4 := base_at (B := mirror) (more := [(69, 1), (61, 24)]) rfl hI.base.bg k st.data (r := 4) (by decide) rfl
  have e61 : g 61 = bucketAt ctrl 24 I := by
    have h1 := hA.at2.m.aliases bucketEnd2S 8 24 (by decide)
    have h2' := (bucket_eval (E := mirror.envAt k g st.data) (i := .var 53) e53 hT.1).1
    rw [Env.base_eq hr8] at h1
    exact (BitVec.add_right_inj 24#64).mp (by rw [BitVec.add_comm, BitVec.add_comm _ (bucketAt ctrl 24 I)]; exact h1.symm.trans h2')
  have e69 : g 69 = ctrl + BitVec.ofNat 64 (mirrorPos t.mask I) := by
    have h1 := alias_of hA (x := .bin .add .W64 (.var 38) mirrorS) (o := -16) (by decide)
    have h2' : (Sym.bin .add .W64 (.var 38) mirrorS).eval (mirror.envAt k g st.data) = ctrl + BitVec.ofNat 64 (mirrorPos t.mask I - 16) := by
      show BinOp.apply .add .W64 (g 38) (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 53) (BitVec.ofNat 64 18446744073709551600)) (g 39)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.1, hT.2, e53, mirror_eval hsh hsm]
    rw [Env.base_eq hr7] at h1
    have h3 := h1.symm.trans h2'
    obtain ⟨m, hm'⟩ : ∃ m, mirrorPos t.mask I = m + 16 := ⟨_, (Nat.sub_add_cancel hM1).symm⟩
    rw [hm', Nat.add_sub_cancel] at h3
    rw [hm', BitVec.ofNat_add, ← BitVec.add_assoc, ← h3, BitVec.add_assoc, show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 from by decide,
      BitVec.add_zero]
  -- the bytes of the state
  have hd : ∀ q, Seen c cur q → q ≠ ctrl + BitVec.ofNat 64 I → st.data.dmem.get? q = d0.get? q := fun q hq hne ↦ by
    obtain ⟨h1, h2', h3, h4⟩ := hq.out he hst.held.own
    exact hoth q h1 hne h2' h3 h4
  have hblk : ∀ {q}, InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q → InWords cur q := fun hq ↦ ⟨_, hbm, hq⟩
  have hctl : ∀ {j}, j < t.mask + 17 → InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 (ctrl + BitVec.ofNat 64 j) := fun {j} hj ↦ by
    have := (hN.ctrl_in (j := j) (n := 1) hj (by omega)).byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hown : ∀ {q}, c.x.Own q → ¬ InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q := fun ho hq ↦ (hst.held.own _ hbm).2.2 _ hq ho
  have hmap : ∀ {q}, InRange c.a.map 32 q → Seen c cur q ∧ c.x.Own q := fun h ↦
    ⟨.inr (.inl ⟨(c.a.map, 32), by simp, h⟩), .inr (.inl (he.wr (c.a.map, 32) (by simp [nextObjs]) _ h))⟩
  have hne0 : ∀ {q}, c.x.Own q → q ≠ ctrl + BitVec.ofNat 64 I := fun ho h ↦ hown ho (h ▸ hctl (by omega))
  have lw : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d0 (c.a.map + BitVec.ofNat 64 o) 8 v →
      (mirror.envAt k g st.data).load 4 o 8 = BitVec.ofNat 64 v := fun ho hw ↦ load_word (by
    rw [Env.base_eq hr4]
    exact word_agree hw fun q hq ↦ by
      obtain ⟨h1, h2'⟩ := hmap (inRange_sub hq ho (by decide))
      exact hd q h1 (hne0 h2'))
  have lg := lw (o := 16) (by decide) hst.tbl.growth
  have li := lw (o := 24) (by decide) hst.tbl.items
  have b5 := Env.base_eq (base_at (B := mirror) (more := [(69, 1), (61, 24)]) rfl hI.base.bg k st.data (r := 5) (by decide) rfl)
  have hnm0 : ∀ {q}, InRange c.a.names 24 q → st.data.dmem.get? q = d0.get? q := fun {q} h24 ↦
    hd q (.inr (.inl ⟨(c.a.names, 24), by simp, h24⟩)) (hne0 (.inr (.inl (he.wr (c.a.names, 24) (by simp [nextObjs]) q h24))))
  have ll : (mirror.envAt k g st.data).load 5 16 8 = BitVec.ofNat 64 (c.names.length + 1) := load_word (by
    rw [b5]
    have := word_agree hst.vec.1.2.2.1 fun q hq ↦ hnm0 (inRange_sub hq (by decide) (by decide))
    rwa [List.length_append, List.length_singleton] at this)
  have e14 := r14_eval (E := mirror.envAt k g st.data) h49 hlen
  have hbc : ((SBool.cmp .ult .W64 (.load 5 16 8) r14S).not.and (SBool.cmp .eq .W64 (.load 5 16 8) r14S).not).eval
      (mirror.envAt k g st.data) = true := by
    have h1 : ((SBool.cmp .ult .W64 (.load 5 16 8) r14S).or (.cmp .eq .W64 (.load 5 16 8) r14S)).eval (mirror.envAt k g st.data) = false := by
      rw [le_eval, decide_eq_false_iff_not, e14]
      show ¬ ((mirror.envAt k g st.data).load 5 16 8).toNat ≤ _
      rw [ll, toNat_of_ofNat rfl (by omega), toNat_of_ofNat rfl (by omega)]
      omega
    have h2' : (!(SBool.cmp .ult .W64 (.load 5 16 8) r14S).eval (mirror.envAt k g st.data) &&
        !(SBool.cmp .eq .W64 (.load 5 16 8) r14S).eval (mirror.envAt k g st.data)) = true := by
      rw [← Bool.not_or]
      exact congrArg (!·) h1
    exact h2'
  refine hA.walk hp wMirror ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd (hbc.symm.trans hc.1) (by decide),
    trivial⟩
  have hk := hm.kept_ro hA.at2.wf
  have hheld' := hheld.kept hk
  -- the bytes that the leaf did not write
  have hd' : ∀ q, Seen c cur q → ¬ InRange (c.a.map + BitVec.ofNat 64 16) 16 q → ¬ InRange (bucketAt ctrl 24 I) 24 q →
      q ≠ ctrl + BitVec.ofNat 64 (mirrorPos t.mask I) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq h1 h2' h3 ↦ by
    obtain ⟨-, h4, h5, -⟩ := hq.out he hst.held.own
    refine leafX hA (mA := [(69, 1), (61, 24)]) rfl hI.base.bg hm (ex := [(4, 16, 32), (7, 0, 1), (8, 0, 20)])
      (by rw [writesWithin, mem_mirror]; decide) h4 h5 ?_
    rintro ⟨l, hl, b, sz, hb, h6, h7⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · cases hr4.symm.trans hb
      have hnw := (base_clean he 4 _ _ rfl).1.1
      unfold NoWrap at hnw
      have e : (c.a.map + BitVec.ofNat 64 16).toNat = c.a.map.toNat + 16 := toNat_add_ofNat _ _ (by omega)
      refine h1 ?_
      simp only at h6 h7
      unfold InRange
      rw [BitVec.toNat_sub, e]
      omega
    · cases hr7.symm.trans hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 69) (n := 1) h6 h7
      obtain rfl : i = 0 := by omega
      exact h3 (by rw [BitVec.add_zero, e69])
    · cases hr8.symm.trans hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 61) (n := 24) h6 (by simp only at h7 ⊢; omega)
      exact h2' (e61 ▸ inRange_base_add hi)
  have hbkc : ∀ {q}, InRange (bucketAt ctrl 24 I) 24 q → InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q := fun {q} hq ↦
    range_of_within (hN.bk_in (k := 0) (n := 24) hle (by decide)) (by rwa [BitVec.add_zero])
  have hmp : ∀ {q}, InRange (c.a.map + BitVec.ofNat 64 16) 16 q → InRange c.a.map 32 q := fun hq ↦ inRange_sub hq (by decide) (by decide)
  -- all but the table
  have hO : ∀ q, Seen c cur q → ¬ InRange (c.a.map + BitVec.ofNat 64 16) 16 q → ¬ InRange (tblBlk ctrl t.mask).1 (tblBlk ctrl t.mask).2 q →
      st'.data.dmem.get? q = d0.get? q := fun q hq h1 h2' ↦
    (hd' q hq h1 (fun h ↦ h2' (hbkc h)) fun h ↦ h2' (h ▸ hctl (by omega))).trans (hd q hq fun h ↦ h2' (h ▸ hctl (by omega)))
  have hmo : ∀ {q}, InRange (c.a.map + BitVec.ofNat 64 16) 16 q → c.x.Own q ∧ c.W q := fun hq ↦
    ⟨(hmap (hmp hq)).2, he.wr (c.a.map, 32) (by simp [nextObjs]) _ (hmp hq)⟩
  have hRd : ∀ q, c.R q ∨ HeapGot q → st'.data.dmem.get? q = d0.get? q := fun q hq ↦ by
    refine hO q (.inl hq) (fun h ↦ ?_) (hown (hq.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))))
    have hs := he.fn.sep q (hmo h).2
    rcases hq with hq | ⟨l, hl, -, hin'⟩
    · exact hs.1 hq
    · obtain ⟨i, hi, rfl⟩ := at_off hin'
      refine hs.2 l hl i hi ?_
      unfold InRange
      rw [BitVec.sub_self]
      decide
  have hNr : ∀ q, c.N q → st'.data.dmem.get? q = d0.get? q := fun q hq ↦ hRd q (.inl (he.names q hq))
  have hob : ∀ {j' b n}, (baseList c)[j']? = some (b, n) → 4 ≠ j' → j' ∉ baseRo → (b, n) ∈ [(c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)] →
      ∀ q, InRange b n q → st'.data.dmem.get? q = d0.get? q := fun hb hne hro hmem q hq ↦
    hO q (.inr (.inl ⟨_, hmem, hq⟩)) (fun h ↦ obj_off he hb (j := _) (j' := 4) rfl (Ne.symm hne) (.inl hro) hq (hmp h))
      (hown (.inr (.inl (he.wr _ (List.mem_cons_of_mem _ hmem) q hq))))
  have hvb : ∀ q, InWords (hn.block 24) q → st'.data.dmem.get? q = d0.get? q := fun q hq ↦
    hO q (.inr (.inr (by rw [hst.eq]; exact hq.left))) (fun h ↦ by
      obtain ⟨b, hb, hq⟩ := hq
      exact (hst.held.own b (by rw [hst.eq]; exact List.mem_append_left _ hb)).2.2 q hq (hmo h).1)
      fun h ↦ hst.vec_tbl hq (by rw [hbe]; exact inWords_one h)
  -- the leaf's words
  have hf : ∀ l < 8, findWrite 4 (24 + l) wMirror.S0.mem = some (.bin .sub .W64 (.load 4 24 8) (.lit 18446744073709551615), l) ∧
      findWrite 4 (16 + l) wMirror.S0.mem = some (.bin .sub .W64 (.load 4 16 8)
        (.un (.zext .W8) .W32 (.bin .merge .W8 (.var 54) (.bin .and .W8 (.var 54) (.lit 1)))), l) ∧
      findWrite 8 (8 + l) wMirror.S0.mem = some (.var 32, l) ∧ findWrite 8 (0 + l) wMirror.S0.mem = some (.var 31, l) := by
    rw [mem_mirror]; decide
  have hf4 : ∀ l < 4, findWrite 8 (16 + l) wMirror.S0.mem = some (r14S, l) := by rw [mem_mirror]; decide
  have hitl : t.items ≤ t.mask := by have := HashTable.RawTable.count_none_le hst.rep; have := HashTable.RawTable.capOf_lt t.mask; omega
  have hgl : t.growth < 2 ^ 64 := Nat.lt_of_lt_of_le (word_lt hst.tbl.growth) (by decide)
  have wi := word_write hm hr4 (o := 24) (n := 8) (by decide) (fun l hl ↦ (hf l hl).1) (x := t.items + 1) (by
    show (BinOp.apply .sub .W64 ((mirror.envAt k g st.data).load 4 24 8) (BitVec.ofNat 64 18446744073709551615)).toNat = _
    rw [li]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega) (by omega)
  have wg := word_write hm hr4 (o := 16) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.1) (x := t.growth - 1) (by
    have h1 : (Sym.un (.zext .W8) .W32 (.bin .merge .W8 (.var 54) (.bin .and .W8 (.var 54) (.lit 1)))).eval (mirror.envAt k g st.data) =
        1#64 := by
      have h2' : (mirror.envAt k g st.data).vars 54 = BitVec.ofNat 64 255 := h54.trans (by rw [hem]; rfl)
      simp only [Sym.eval, h2']
      decide
    show (BinOp.apply .sub .W64 ((mirror.envAt k g st.data).load 4 16 8) ((Sym.un (.zext .W8) .W32
      (.bin .merge .W8 (.var 54) (.bin .and .W8 (.var 54) (.lit 1)))).eval (mirror.envAt k g st.data))).toNat = _
    rw [lg, h1]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := hI.room
    omega) (by omega)
  have w8 := word_write hm hr8 (o := 8) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.2.1) (x := s.utf8ByteSize)
    (by show (g 32).toNat = _; exact toNat_of_ofNat hnm.g32 hnm.lt) hnm.lt
  have w0 := word_write hm hr8 (o := 0) (n := 8) (by decide) (fun l hl ↦ (hf l hl).2.2.2) (x := (g 31).toNat) rfl (g 31).isLt
  have w16 := word_write hm hr8 (o := 16) (n := 4) (by decide) hf4 (x := c.names.length) (toNat_of_ofNat e14 (by omega)) hlen
  rw [e61] at w8 w0 w16
  rw [BitVec.add_zero] at w0
  have hM : st'.data.dmem.get? (ctrl + BitVec.ofNat 64 (mirrorPos t.mask I)) = some (h2 (strFoldHash s)) := by
    have := hm.bytesAt_write hr7 (o := 0) (n := 1) (by decide) (v := .un .trunc .W8 (.bin .shr .W64 (.var 36) (.lit 57)))
      (by rw [mem_mirror]; decide) 0 (by simp)
    rw [e69, BitVec.add_zero, BitVec.add_zero] at this
    rw [this]
    refine congrArg some ?_
    show Sym.byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (g 36) (BitVec.ofNat 64 57))) 0 = _
    rw [hI.g36, h2_byte _ (strFoldHash_lt s)]
  have hCI : st'.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (h2 (strFoldHash s)) := by
    by_cases hIM : I = mirrorPos t.mask I
    · rw [hIM]; exact hM
    · rw [hd' _ (.inr (.inr (hblk (hctl (by omega))))) (fun h ↦ hown (hmo h).1 (hctl (by omega))) (hN.ctrl_bk hle (by omega))
        (hN.ctrl_ne (by omega) (by omega) hIM)]
      exact hcb
  have hent : strEntryIn c.N st'.data.dmem (bucketAt ctrl 24 I) s c.names.length := by
    refine ⟨⟨⟨g 31, w0, w8, fun l hl ↦ ?_, hnm.noWrap⟩, w16⟩, g 31, w0, hnm.inR⟩
    have hNl := hnm.inR l (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hl)
    rw [hNr _ hNl, hst.reads _ (.inl (he.names _ hNl))]
    exact hnm.bytes l hl
  have hrep := hst.rep.insert hI.absent (v := c.names.length) (strFoldHash_lt s) hin fun _ ↦ hI.room
  rw [← nameMap_push _ _ hI.absent] at hrep
  have htbl : RawTableAtBy 24 (strEntryIn c.N) st'.data.dmem c.a.map ctrl (t.setSlot I s c.names.length (h2 (strFoldHash s))) := by
    refine tbl_set hst.tbl hsh hle hN (fun q hq h1 h2' h3 ↦ ?_) (fun q hq h ↦ hown (hmap (Nat.lt_trans hq (by decide))).2 h) hNr hCI hM ?_ wi hent
    · have hs : Seen c cur q := hq.elim (fun h ↦ (hmap (Nat.lt_trans h (by decide))).1) fun h ↦ .inr (.inr (hblk h))
      refine (hd' q hs (fun h ↦ ?_) h1 h3).trans (hd q hs h2')
      rcases hq with hq | hq
      · have := off_meet (N := 32) (a := 0) (by rwa [BitVec.add_zero]) h (by decide) (by decide) (by decide)
        omega
      · exact hown (hmo h).1 hq
    · show WordAt _ _ 8 (if t.ctrl I = ctrlEmpty then t.growth - 1 else t.growth)
      rw [ite_eq_left hem]
      exact wg
  have hvec : VecP c st'.data.dmem hn (c.names ++ [(s, 0)]) := hst.vec.agree
    (fun b hb ↦ (hst.held.own b (by rw [hst.eq]; exact List.mem_append_left _ hb)).2.1)
    (hob (j' := 5) rfl (by decide) (by decide) (by simp)) hNr hvb
  have hst' : St c cur st'.data.dmem hn (c.names ++ [(s, 0)]) ctrl (t.setSlot I s c.names.length (h2 (strFoldHash s)))
      (nameMap (c.names ++ [(s, 0)])) :=
    ⟨hst.eq, hheld', fun q hq ↦ (hRd q hq).trans (hst.reads q hq), word_agree hst.flag (hob (j' := 6) rfl (by decide) (by decide) (by simp)),
      hvec, htbl, hrep, noDel_set hsh hst.noDel hle (h2_full s), fun h ↦ absurd h hI.mask0⟩
  -- the return's cut
  have hσ : ∀ j < 48, gOf σNewFound (mirror.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 48) (by decide) hj _
  have hbg : BaseG c (gOf σNewFound (mirror.envAt k g st.data)) := hI.base.bg.keep fun j hj ↦ hσ j (by omega)
  have e48 : gOf σNewFound (mirror.envAt k g st.data) 48 = BitVec.ofNat 64 c.names.length := e14
  have t48 := toNat_of_ofNat e48 (by omega)
  have lp : (mirror.envAt k g st.data).load 5 8 8 = hn.ptr := load_wordAt' (by
    rw [b5]
    exact word_agree hst.vec.1.2.1 fun q hq ↦ hnm0 (inRange_sub hq (by decide) (by decide)))
  have e62 : gOf σNewFound (mirror.envAt k g st.data) 62 = hn.ptr + BitVec.ofNat 64 (24 * c.names.length) :=
    name_eval (E := mirror.envAt k g st.data) (i := r14S) lp e14
  have hlc : (c.names ++ [(s, 0)]).length = c.names.length + 1 := by rw [List.length_append, List.length_singleton]
  obtain ⟨u1, u2, u3⟩ := vec_win hst' (i := c.names.length) (by have := hvec.1.2.2.2; omega) (B := found) (r := 7) (by decide)
  have hpc : st'.pc = Host.addrOf (k + found.i) := hpc
  refine Goal.to (j' := 12) (step1 (B := found) (P' := fact c cur 12) he rfl (by decide) rfl (al := [(nameAt (.var 48), 7, 0)]) rfl hA hm
    hpc ok_mirror hbg hheld'.own (by decide) (e62 ▸ u1) (e62 ▸ u2) (e62 ▸ u3) (fun q hq ↦ ?_)
    ⟨hn, _, ctrl, _, ⟨hm.df.trans hI.base.df, hbg⟩, ⟨i, j, x, hh.keep fun j _ hj ↦ hσ j (by omega), ?_⟩, by rw [t48]; omega,
      fun y hy ↦ ?_, hst'⟩) μ_fix.2.2.2
  · obtain rfl := List.mem_singleton.mp hq
    rw [base7 (B := found) (gh := 62) (n := 24) (tl := []) rfl, e62]
    have b5' := Env.base_eq (base_at (B := found) (more := [(62, 24)]) rfl hbg k st'.data (r := 5) (by decide) rfl)
    rw [name_eval (E := found.envAt k (gOf σNewFound (mirror.envAt k g st.data)) st'.data) (i := .var 48)
      (load_wordAt' (by rw [b5']; exact hvec.1.2.1)) e48]
    exact (BitVec.add_zero _).symm
  · rw [t48, modify_last]
    exact numberOne_new hnm.hs hI.absent
  · rcases List.mem_append.mp hy with hy | hy
    · have h1 := he.pops y hy
      have h2 : c.toNextArgs.rem.length ≠ 0 := by rw [show c.toNextArgs.rem = _ from hh.rem]; simp
      omega
    · obtain rfl := List.mem_singleton.mp hy
      show 0 + 1 < 2 ^ 64
      decide

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
