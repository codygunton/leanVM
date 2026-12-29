module

public import ProverX64V3Clmul.Execute.SegRun.Args.SlotStep

/-!
# `Prediction::args` (x86-64): the entry's bucket

`mirror_step`: the slot's mirror, the bucket's key and cell, `growth_left` and `items`; the table then holds one more
seed (`Rep.insert`, `TblAt.insert`), and the loop goes on to the next argument or to the result.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Fr (heapish_not_clean)
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty bucketAt)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos setSlot setSlot_mask)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash predArgs)

public section

variable {c : Call}

section
variable [Kraken.Labels] {E : Env}

/-- **A word a leaf wrote.** -/
theorem wordAt_write {S : SState} {m : MachineData} (hm : Match E S m) {r sz : Nat} {b : BitVec 64}
    (hb : E.regions[r]? = some (b, sz)) {o n : Nat} (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {x : Nat} (hx : x < 256 ^ n)
    (hv : ∀ i < n, Sym.byteOf (v.eval E) i = UInt8.ofNat (x / 256 ^ i)) : WordAt m.dmem (b + BitVec.ofNat 64 o) n x :=
  wordAt_of_digits hx fun i hi => by
    rw [addr_add, hm.mem r b sz hb _ (by omega), memByte, hw i hi]
    exact congrArg some (hv i hi)

omit [Kraken.Labels] in
theorem byteOf_nat {y : BitVec 64} {x : Nat} (h : y.toNat = x) (i : Nat) :
    Sym.byteOf y i = UInt8.ofNat (x / 256 ^ i) := by
  rw [Sym.byteOf, h, Nat.pow_mul]

theorem eval_low32 {j x : Nat} (h : E.vars j = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    ((Sym.un .trunc .W32 (.var j)).eval E).toNat = x := by
  simp only [Sym.eval, UnOp.apply, h, toNat_ext, toNat_low, BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_bytes4 {j x : Nat} (h : E.vars j = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    ((Sym.un (.bytes 0 4) .W64 (.var j)).eval E).toNat = x := by
  simp only [Sym.eval, UnOp.apply, h, Sym.bytesOf, BitVec.toNat_ofNat]
  omega

theorem eval_bytes1 {j x : Nat} (h : E.vars j = BitVec.ofNat 64 x) (hx : x < 256) :
    ((Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var j)))).eval E).toNat = x := by
  simp only [Sym.eval, UnOp.apply, h, Sym.bytesOf, toNat_ext, toNat_low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Width.bits]
  omega

end

theorem count_lt [Kraken.Labels] (he : Entry c) {i : Nat} (hi : i < c.nArgs) : (seed c i).2.count < 2 ^ 32 := by
  rw [congrArg Prod.snd (seed_eq hi)]
  show c.p.args[i].2.1.count < _
  rw [← (he.args.cell i hi).count.2]
  exact wordOf_lt_pow _ _ 4

variable [Host] {k : Nat}

/-- **The bucket written**: one more seed; the next argument, or the result. -/
theorem mirror_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 14) mirror (Pz c) g st) : Goal k c 14 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_mirror
  obtain ⟨w7, wk, w0, w1, w2, wn, ws⟩ := mirror_mem
  obtain ⟨i, t, σ', s, d0, hit, hK, hs, h57, h59, hrt, hnew, hold, hdf, hkd⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(66, 1), (67, 40)]) rfl rfl hA
  have hi := hit.lt
  obtain ⟨s1, s2, s3, s4⟩ := hit.tbl.small
  have hrep := hit.tbl.rep
  have hnw := hit.tbl.noWrap
  have hroom := hit.tbl.room
  obtain ⟨hle, hnf, -⟩ := hrep.findInsertSlot_spec hs
  obtain ⟨b, hb⟩ := hrep.pow2
  have hhlt := hash_lt he hi
  have hmor := mirror_or hrep hle
  have hmle := mirror_le t.mask s
  obtain ⟨hbW, hbN⟩ := blk_bucket hnw hle
  set E := mirror.envAt k g st.data with hE
  -- the two windows
  have hmir := eval_mirrorS (E := E) h57 hit.tbl.mask hb (by omega)
  have h7 : E.base 7 = g 34 + BitVec.ofNat 64 (mirrorPos t.mask s) := by
    have h1 := hA.m.aliases (.bin .add .W64 (.var 34) mirrorS) 7 (-16) rfl
    have h2 : (Sym.bin .add .W64 (.var 34) mirrorS).eval E = g 34 + mirrorS.eval E := by
      show BinOp.apply .add .W64 (g 34) (mirrorS.eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    rw [← hmir, ← BitVec.add_assoc, ← h2, h1, BitVec.add_assoc,
      show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero]
  have h8 : E.base 8 = bucketAt (g 34) 40 s := by
    have h1 := hA.m.aliases bucketEndS 8 40 rfl
    have h2 : bucketEndS.eval E = g 34 + (-BitVec.ofNat 64 s + -BitVec.ofNat 64 s * BitVec.ofNat 64 4) *
        BitVec.ofNat 64 8 := by
      show BinOp.apply .add .W64 (g 34) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (UnOp.apply .neg .W64 (g 57))
        (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (g 57)) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
      rw [h57]
      simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
    rw [← bucket_alg, ← h2, h1]
    exact (BitVec.add_sub_cancel _ _).symm
  have hr7 : E.regions[7]? = some (g 34 + BitVec.ofNat 64 (mirrorPos t.mask s), 1) := by
    have h1 : E.regions[7]? = some (g 66, 1) := by
      show (mirror.regions g)[7]? = _
      rw [regions_tail (more := [(66, 1), (67, 40)]) rfl hbg (le_refl _)]; rfl
    rw [h1, ← h7, Env.base_eq h1]
  have hr8 : E.regions[8]? = some (bucketAt (g 34) 40 s, 40) := by
    have h1 : E.regions[8]? = some (g 67, 40) := by
      show (mirror.regions g)[8]? = _
      rw [regions_tail (more := [(66, 1), (67, 40)]) rfl hbg (by decide)]; rfl
    rw [h1, ← h8, Env.base_eq h1]
  have hw7 := blk_ctrl hnw (j := mirrorPos t.mask s) (n := 1) (by omega) (by decide)
  have hlim : ∀ q ∈ limM, q = (0, 0, frameSize) ∨ ∀ b n, E.regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∃ p ∈ [cellTableBlock (g 34) t.mask], Within b n p := fun q hq => by
    simp only [limM, List.mem_cons, List.not_mem_nil, or_false] at hq
    refine hq.imp id fun h b n hb => ?_
    rcases h with rfl | rfl
    · rw [hr7] at hb; cases hb
      exact ⟨le_refl _, _, List.mem_singleton_self _, hw7⟩
    · rw [hr8] at hb; cases hb
      exact ⟨le_refl _, _, List.mem_singleton_self _, hbW⟩
  have hheap : ∀ q ∈ limM, q = (0, 0, frameSize) ∨ ∀ b n, E.regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) := fun q hq =>
    (hlim q hq).imp id fun h b n hb =>
      let ⟨h1, _, h2, h3⟩ := h b n hb
      ⟨h1, fun i hi => (hrt.within h2 h3 i hi).1⟩
  -- the new table
  have hl : i < (predArgs c.p c.kk).length := by rw [predArgs_length]; exact hi
  have hseed : seed c i = (predArgs c.p c.kk)[i] := by simp [seed, List.getElem?_eq_getElem hl]
  have hgr : t.ctrl s = ctrlEmpty → 0 < t.growth := fun _ => by omega
  have hrep' : (t.setSlot s (keyN c i) (seed c i).2 (HashTable.h2 (hashN c i))).Rep foldHash
      (seedsUpTo c.p c.kk (i + 1)) := by
    have h1 := seedsUpTo_key_none c.p c.kk he.nodup i hi
    rw [← hseed] at h1
    rw [seedsUpTo_succ c.p c.kk he.nodup i hi, ← hseed]
    exact hrep.insert h1 hhlt hs hgr
  have step : ∀ {st' : MachineState}, Match E wMirror.S0 st'.data →
      RtNow c σ' [cellTableBlock (g 34) t.mask] st'.data ∧
      TblAt st'.data.dmem (g 34) (t.setSlot s (keyN c i) (seed c i).2 (HashTable.h2 (hashN c i))) := fun {st'} hm => by
    refine ⟨RtNow.leaf7 he (more := [(66, 1), (67, 40)]) rfl hA hrt hm (edgeOk2_within hok1) hlim, ?_⟩
    have hcm : st'.data.dmem.get? (g 34 + BitVec.ofNat 64 (mirrorPos t.mask s)) = some (HashTable.h2 (hashN c i)) := by
      have h1 := hm.mem 7 _ 1 hr7 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, memByte, w7] at h1
      rw [h1]
      exact congrArg some (h2B_byte (E := E) hK.hash hhlt)
    -- a byte of the block that no window holds is kept
    have hout : ∀ a, InRange (cellTableBlock (g 34) t.mask).1 (cellTableBlock (g 34) t.mask).2 a →
        a ≠ g 34 + BitVec.ofNat 64 (mirrorPos t.mask s) → ¬ InRange (bucketAt (g 34) 40 s) 40 a →
        st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha h1 h2 =>
      hm.sameOutside_within hA.wf (edgeOk2_within hok1) a fun ⟨q, hq, b, sz, hb, h3, h4⟩ => by
        simp only [limM, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [region0 (more := [(66, 1), (67, 40)]) rfl hA] at hb
          cases hb
          have hcl := he.frame_clean
          have hnw' := hcl.1
          unfold NoWrap at hnw'
          obtain ⟨j, hj, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := frameSize + 8) (by omega)
            (by simp only at h4; omega)
          exact heapish_not_clean (blk_heapish hrt ha) hcl hj rfl
        · rw [hr7] at hb
          cases hb
          exact h1 (BitVec.eq_of_toNat_eq (by simp only at h3 h4; omega))
        · rw [hr8] at hb
          cases hb
          refine h2 ((inRange_iff (by omega)).mpr ⟨by simpa using h3, by simpa using h4⟩)
    have hinS := within_inRange hnw (blk_ctrl hnw (j := s) (n := 1) (by omega) (by decide)) (i := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hinS
    refine hit.tbl.body.insert hnw hle hmor ?_ hcm ⟨?_, ?_⟩ fun a ha h1 h2 h3 => (hout a ha h2 h3).trans (hold a h1)
    · by_cases h1 : mirrorPos t.mask s = s
      · rw [h1] at hcm; exact hcm
      · refine (hout _ hinS (add_ofNat_ne (by omega) (by omega) (Ne.symm h1)) ?_).trans hnew
        rw [inRange_iff (by omega), hbN, toNat_add_ofNat _ _ (by omega)]
        omega
    · have h1 := wordAt_write hm hr8 (by decide) wk (key_lt he hi)
        fun i _ => byteOf_nat (eval_low32 (E := E) hK.key (key_lt he hi)) i
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    · have off : ∀ o, bucketAt (g 34) 40 s + 8#64 + BitVec.ofNat 64 o =
          bucketAt (g 34) 40 s + BitVec.ofNat 64 (8 + o) :=
        fun o => by rw [BitVec.add_assoc, BitVec.ofNat_add]
      refine ⟨wordAt_write hm hr8 (by decide) w0 (UInt64.toNat_lt _) fun i _ => byteOf_nat ?_ i,
        (off 8).symm ▸ wordAt_write hm hr8 (by decide) w1 (UInt64.toNat_lt _) fun i _ => byteOf_nat ?_ i,
        (off 16).symm ▸ wordAt_write hm hr8 (by decide) w2 (UInt64.toNat_lt _) fun i _ => byteOf_nat ?_ i,
        (off 24).symm ▸ wordAt_write hm hr8 (by decide) wn (count_lt he hi)
          fun i _ => byteOf_nat (eval_bytes4 (E := E) hK.count (count_lt he hi)) i,
        (off 28).symm ▸ wordAt_write hm hr8 (by decide) ws (stateCode_lt _)
          fun i _ => byteOf_nat (eval_bytes1 (E := E) hK.state (stateCode_lt _)) i⟩
      · exact congrArg BitVec.toNat (show (Sym.var 42).eval E = _ from hK.c0)
      · exact congrArg BitVec.toNat (show (Sym.var 43).eval E = _ from hK.c1)
      · exact congrArg BitVec.toNat (show (Sym.var 44).eval E = _ from hK.c2)
  have hgrow : growthT.eval E =
      BitVec.ofNat 64 (t.setSlot s (keyN c i) (seed c i).2 (HashTable.h2 (hashN c i))).growth := by
    show BinOp.apply .sub .W64 (g 36) (g 59) = BitVec.ofNat 64 (if t.ctrl s = ctrlEmpty then t.growth - 1 else t.growth)
    have h1 : g 36 = BitVec.ofNat 64 t.growth := hit.tbl.growth
    rw [h1, h59]
    simp only [BinOp.apply, low_W64, ext_W64]
    split
    · obtain ⟨n, hn⟩ : ∃ n, t.growth = n + 1 := ⟨t.growth - 1, by omega⟩
      rw [hn, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel]
    · exact BitVec.sub_zero _
  have hitems : itemsT.eval E = BitVec.ofNat 64 (t.items + 1) := by
    show BinOp.apply .sub .W64 (g 37) (BitVec.ofNat 64 18446744073709551615) = _
    have h1 : g 37 = BitVec.ofNat 64 t.items := hit.tbl.items
    rw [h1, BitVec.ofNat_add]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have hroom' : c.nArgs - (i + 1) ≤ (t.setSlot s (keyN c i) (seed c i).2 (HashTable.h2 (hashN c i))).growth := by
    show _ ≤ if t.ctrl s = ctrlEmpty then t.growth - 1 else t.growth
    split <;> omega
  have h48 : 48 * c.nArgs ≤ 2 ^ 64 := by
    have h1 := args_noWrap he
    have h2 : argBytes = 48 := rfl
    rw [h2] at h1
    omega
  have h25 : (Sym.bin .add .W64 (.var 25) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 1) = _
    have h1 : g 25 = BitVec.ofNat 64 i := hit.g25
    rw [h1]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hdone : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.var 23)).eval E =
      decide (i + 1 = c.nArgs) := by
    show CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.var 25) (.lit 1)).eval E) (g 23) = _
    have h1 : g 23 = BitVec.ofNat 64 c.nArgs := hit.base.g23
    rw [h25, h1]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega),
      ofNat_toNat_lt (by omega)]
  have hmaskT : g 35 = BitVec.ofNat 64 (t.setSlot s (keyN c i) (seed c i).2 (HashTable.h2 (hashN c i))).mask :=
    hit.tbl.mask
  have h66 : g 66 = g 34 + BitVec.ofNat 64 (mirrorPos t.mask s) := (win_base (mB := [(66, 1), (67, 40)]) (r := 0) rfl hbg rfl).symm.trans h7
  have h67 : g 67 = bucketAt (g 34) 40 s := (win_base (mB := [(66, 1), (67, 40)]) (r := 1) rfl hbg rfl).symm.trans h8
  refine At2.walkA hr hp hA (in_blk he hr (more := [(66, 1), (67, 40)]) rfl (by decide) rfl hA hbg hrt fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [h66]; exact hw7
    · rw [List.mem_singleton.mp hp, h67]; exact hbW) wMirror ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hm : Match E wMirror.S0 st'.data := hm
    obtain ⟨hrt', hT⟩ := step hm
  · -- the last argument
    have hpc : st'.pc = Host.addrOf (k + finish.i) := hpc
    have hlast : i + 1 = c.nArgs := of_decide_eq_true (hdone.symm.trans hc.1)
    have hkp := gOf_keeps (σ := σDone) (js := [22, 23, 24, 34, 35]) rfl E
    have h34 : gOf σDone E 34 = g 34 := hkp 34 (by decide)
    have hB := blkEdge (B := finish) (mB := []) (j' := 15) he (mA := [(66, 1), (67, 40)]) rfl rfl (fun _ _ => Iff.rfl)
      (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hok1 (by decide) hheap hrt'
      (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Pe c)
      ⟨hit.base.keep (fun j hj => hkp j (by simp at hj ⊢; omega)) (hm.df.trans hdf), _, σ',
        (hkp 35 (by decide)).trans hmaskT, hgrow, hitems, by rw [h34]; exact hT, by rw [← hlast]; exact hrep',
        .inr ⟨hit.tbl.mask3, by rw [h34]; exact hrt'⟩⟩
    refine .done _ (.inr ⟨15, _, hB, ?_⟩)
    exact Nat.succ_pos _
  · -- the next argument
    have hpc : st'.pc = Host.addrOf (k + head.i) := hpc
    have hlt : i + 1 < c.nArgs := by
      have := of_decide_eq_false (hdone.symm.trans hc.1)
      omega
    have hkp := gOf_keeps (σ := σNext) (js := [22, 23, 24, 34, 35]) rfl E
    have h34 : gOf σNext E 34 = g 34 := hkp 34 (by decide)
    have h26 : gOf σNext E 26 = argAddr c (i + 1) :=
      eval_argS (E := { E with vars := fun j =>
        if j = 25 then (Sym.bin .add .W64 (.var 25) (.lit 1)).eval E else E.vars j })
        (c := c) (i := i + 1) hit.base.g22 h25 (by omega)
    have hB := argEdgeL (B := head) (j' := 2) he (mA := [(66, 1), (67, 40)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm
      hpc hok2 (by decide) hheap hlt ((hkp 22 (by decide)).trans hit.base.g22) h25 h26 (P' := Ph c)
      ⟨i + 1, _, σ', ⟨hit.base.keep (fun j hj => hkp j (by simp at hj ⊢; omega)) (hm.df.trans hdf), h25, hlt,
        ⟨(hkp 35 (by decide)).trans hmaskT, hgrow, hitems, by rw [h34]; exact hT, hrep', Nat.le_of_lt hlt, hroom',
          hit.tbl.mask3, by rw [h34]; exact hrt'⟩⟩, h26⟩
    refine .done _ (.inr ⟨2, _, hB, ?_⟩)
    show (c.nArgs - (gOf σNext E 25).toNat) * itW + 6 * phW < (c.nArgs - (g 25).toNat) * itW + 1
    have h1 : g 25 = BitVec.ofNat 64 i := hit.g25
    rw [show gOf σNext E 25 = _ from h25, h1, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
    exact mu_iter (Nat.lt_succ_self _) (Nat.le_of_lt hlt) (by have := phW_big; omega)

end

end ProverX64V3Clmul.Execute.SegRun.Args
