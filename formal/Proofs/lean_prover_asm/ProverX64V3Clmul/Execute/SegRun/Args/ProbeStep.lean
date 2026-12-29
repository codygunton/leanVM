module

public import ProverX64V3Clmul.Execute.SegRun.Args.CellStep
public import ProverX64V3Clmul.Execute.SegRun.Args.Group
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# `Prediction::args` (x86-64): the probe up to a group's matches

- `scaled_step`: the scaled cell's lanes, the key's hash and its `h2`, on to the probe's first group;
- `group_step`: the group's 16 bytes; `loaded_step`: its matches of `h2`;
- `hits_step`: a match's bucket holds another key, the table not holding this one, so the next match, or the group's
  matches done.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverX64V3Clmul.Pool.Fixups (ctz_spec movmsk_cmpeq_lt eval_clrLowOf eval_zBOf clrLowOf zBOf)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty bucketAt)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

public section

variable {c : Call}

theorem key_lt [Kraken.Labels] (he : Entry c) {i : Nat} (hi : i < c.nArgs) : keyN c i < 2 ^ 32 := by
  rw [show keyN c i = _ from congrArg Prod.fst (seed_eq hi)]
  exact he.fits _ (List.getElem_mem _)

theorem hash_lt [Kraken.Labels] (he : Entry c) {i : Nat} (hi : i < c.nArgs) : hashN c i < 2 ^ 64 :=
  foldHash_lt _ (key_lt he hi)

theorem lane_scale (a : LeanVM.Parameters.K) {p : BitVec 64} {r : LeanVM.Parameters.K} (h : kOf p = r) :
    (a * r).lane.toBitVec = ProverAsm.Field.reduce (BitVec.clmul a.lane.toBitVec p) := by
  have h1 := kOf_reduce_clmul a.lane.toBitVec p
  rw [kOf_lane, h] at h1
  exact (congrArg (fun x : LeanVM.Parameters.K => x.lane.toBitVec) h1).symm

/-- **`h2` in each byte.** -/
theorem eval_bcast [Kraken.Labels] {E : Env} {s : Sym} {h : Nat} (hs : s.eval E = BitVec.ofNat 64 h)
    (hlt : h < 2 ^ 64) :
    (bcastT (.bin .shr .W64 s (.lit 57))).eval E = rep8bv (BitVec.ofNat 8 (HashTable.h2 h).toNat) := by
  show (rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 s (.lit 57))))).eval E = _
  rw [eval_rep8]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low]
  simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hs, toNat_ext, toNat_low, HashTable.h2,
    BitVec.toNat_ofNat, UInt8.toNat_ofNat', Width.bits]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, ProverX64V3Clmul.Pool.Fixups.toNat_ushiftRight',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  omega

variable [Host] {k : Nat}

omit [Host] in
theorem probe_lt {a b p : Nat} (h : b ≤ 2 ^ 64 * 2 ^ 20) (hp : 2 ^ 64 * 2 ^ 20 + (2 ^ 19 + 2) < p) :
    a + 2 * p + b + 2 ^ 19 + 2 < a + 3 * p := by omega

/-- **The scaled cell and the hash**, on to the probe's first group. -/
theorem scaled_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 6) scaled (Ps c) g st) : Goal k c 6 g st := by
  obtain ⟨hok, -⟩ := ok_scaled
  obtain ⟨i, t, σ', hit, hG⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  have hi := hit.lt
  refine At2.walkA hr hp hA (in_base he hr rfl rfl hbg) wScaled ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := scaled.envAt k g st.data with hE
  have hm : Match E wScaled.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + group.i) := hpc
  have hkp := gOf_keeps (σ := σProbe) (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 45, 46]) rfl E
  have hit' := Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok) hit
    (g' := gOf σProbe E) fun j hj => hkp j (by simp at hj ⊢; omega)
  obtain ⟨s1, s2, -, -⟩ := hit'.tbl.small
  have hm64 : t.mask < 2 ^ 64 := by omega
  have hhash : hashT.eval E = BitVec.ofNat 64 (hashN c i) := eval_hashT E (key_lt he hi) hG.h74 hG.h75
  have hhlt := hash_lt he hi
  have hw : (seed c i).2.word = LeanVM.Parameters.E.ofLimbs ((argCell c i).word.c0 * ratio c i ^ (c.kk - 2))
      ((argCell c i).word.c1 * ratio c i ^ (c.kk - 2)) ((argCell c i).word.c2 * ratio c i ^ (c.kk - 2)) := by
    rw [congrArg Prod.snd (seed_eq hi), argCell_eq hi, ratio_eq hi]
    exact scale_limbs _ _
  have hK : KeyG c (gOf σProbe E) i := by
    refine ⟨(hkp 40 (by decide)).trans hG.key, hhash, ?_, ?_, ?_, ?_, ?_, eval_bcast hhash hhlt⟩
    · rw [hw]
      refine (eval_laneT E (by decide : 0 < 2)).trans ?_
      rw [show E.vars (70 + 0) = _ from hG.l0]
      exact (lane_scale _ hG.pow).symm
    · rw [hw]
      refine (eval_laneT E (by decide : 1 < 2)).trans ?_
      rw [show E.vars (70 + 1) = _ from hG.l1]
      exact (lane_scale _ hG.pow).symm
    · rw [hw]
      refine (eval_thirdT E).trans ?_
      rw [show E.vars 72 = _ from hG.p2lo, show E.vars 73 = _ from hG.p2hi]
      exact (lane_scale _ hG.pow).symm
    · rw [hkp 45 (by decide), show (seed c i).2.count = (argCell c i).count by
        rw [congrArg Prod.snd (seed_eq hi), argCell_eq hi]]
      exact hG.count
    · rw [hkp 46 (by decide), show (seed c i).2.state = (argCell c i).state by
        rw [congrArg Prod.snd (seed_eq hi), argCell_eq hi]]
      exact hG.state
  have h47 : (hashT.eval E).toNat &&& t.mask = t.probeAt (hashN c i) 0 := by
    rw [hhash, ofNat_toNat_lt hhlt]; rfl
  have hP : ProbeG c (gOf σProbe E) i t 0 := ⟨h47, rfl, Nat.succ_pos _, fun _ h => absurd h (Nat.not_lt_zero _),
    .inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  have h60 : gOf σProbe E 60 = gOf σProbe E 34 + BitVec.ofNat 64 (t.probeAt (hashN c i) 0) :=
    (eval_groupAt hit.tbl.mask hm64 h47).trans (by rw [hkp 34 (by decide)])
  have hple := HashTable.RawTable.probeAt_le t (hashN c i) 0
  have hB := blkEdge (B := group) (mB := [(60, 16)]) (j' := 7) he (mA := []) rfl rfl (by decide)
    (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide) (by decide) rfl hA hbg hm hpc hok
    (by decide) lim0_ok
    hit'.tbl.rt (fun p hp => by
      rw [List.mem_singleton.mp hp]
      refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
      show Within (gOf σProbe E 60) 16 _
      rw [h60]
      exact blk_ctrl hit'.tbl.noWrap (by omega) (by decide))
    (.inr (.inl (Nat.le_refl _))) (fun q hq => by
      rw [List.mem_singleton.mp hq]
      show _ = (group.envAt k (gOf σProbe E) st'.data).base (7 + 0) + BitVec.ofInt 64 0
      rw [win_base (mB := [(60, 16)]) rfl (hbg.gOf (by decide) rfl) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      rfl) (fun _ h => .inl h) (P' := Pg c) ⟨i, t, σ', 0, hit', hK, hP⟩
  refine .done _ (.inr ⟨7, _, hB, ?_⟩)
  show (c.nArgs - (gOf σProbe E 25).toNat) * itW + 2 * phW + grpW (gOf σProbe E) + 2 ^ 19 + 2 <
    (c.nArgs - (E.vars 25).toNat) * itW + 3 * phW
  rw [hkp 25 (by decide)]
  have h1 : grpW (gOf σProbe E) ≤ 2 ^ 64 * 2 ^ 20 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : 2 ^ 64 * 2 ^ 20 + (2 ^ 19 + 2) < phW := by decide
  exact probe_lt h1 h2

/-- The ghosts a step of the probe keeps. -/
abbrev probeJs : List Nat := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 62]

/-- **The group's bytes.** -/
theorem group_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 7) group (Pg c) g st) : Goal k c 7 g st := by
  obtain ⟨hok, -⟩ := ok_group
  obtain ⟨i, t, σ', n, hit, hK, hP⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(60, 16)]) rfl rfl hA
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hm64 : t.mask < 2 ^ 64 := by omega
  have hple := HashTable.RawTable.probeAt_le t (hashN c i) n
  have h7 : (group.envAt k g st.data).base 7 = g 34 + BitVec.ofNat 64 (t.probeAt (hashN c i) n) := by
    have h1 := hA.m.aliases groupS 7 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    exact h1.symm.trans (eval_groupAt (p := .var 47) hit.tbl.mask hm64 hP.pos)
  have h60 : g 60 = g 34 + BitVec.ofNat 64 (t.probeAt (hashN c i) n) := (win_base (mB := [(60, 16)]) (r := 0) rfl hbg rfl).symm.trans h7
  refine At2.walkA hr hp hA (in_blk he hr (more := [(60, 16)]) rfl (by decide) rfl hA hbg hit.tbl.rt fun p hp => by
    rw [List.mem_singleton.mp hp, h60]; exact blk_ctrl hit.tbl.noWrap (n := 16) (by omega) (by decide)) wGroup ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := group.envAt k g st.data with hE
  have hm : Match E wGroup.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + loaded.i) := hpc
  have hkp := gOf_keeps (σ := σLoad) (js := probeJs) rfl E
  have hit' := Iter.leaf he (more := [(60, 16)]) rfl hA hm (edgeOk2_within hok) hit
    (g' := gOf σLoad E) fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega)
  have hG : GroupG c (gOf σLoad E) i t n := by
    refine ⟨?_, fun q hq => ?_⟩
    · show BinOp.apply .and .W64 (g 47) (g 35) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact and_ofNat hit.tbl.mask hm64 hP.pos
    · have h1 : gOf σLoad E (52 + q / 8) = E.load 7 (8 * (q / 8)) 8 := by
        rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> rw [h] <;> rfl
      have h2 := congrArg UInt8.toNat (byteOf_load (env := E) (r := 7) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
        (Nat.mod_lt _ (by decide)) (by decide))
      rw [show 8 * (q / 8) + q % 8 = q by omega, h7, addr_add,
        show E.mem0.get? _ = _ from hit.tbl.body.ctrlBytes (t.probeAt (hashN c i) n + q)
          (by simp only [HashTable.ctrlLen]; omega), Option.getD_some, Sym.byteOf, UInt8.toNat_ofNat'] at h2
      rw [h1]
      exact h2
  have hB := blkEdge (B := loaded) (mB := []) (j' := 8) he (mA := [(60, 16)]) rfl rfl (fun _ _ => Iff.rfl)
    (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hok (by decide) lim0_ok hit'.tbl.rt
    (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Pl c)
    ⟨i, t, σ', n, hit', hK.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega),
      hP.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega), hG⟩
  refine .done _ (.inr ⟨8, _, hB, ?_⟩)
  show (c.nArgs - (gOf σLoad E 25).toNat) * itW + 2 * phW + (2 ^ 64 - (gOf σLoad E 48).toNat / 16) * 2 ^ 20 + 2 ^ 19 +
    1 < (c.nArgs - (E.vars 25).toNat) * itW + 2 * phW + (2 ^ 64 - (E.vars 48).toNat / 16) * 2 ^ 20 + 2 ^ 19 + 2
  rw [hkp 25 (by decide), hkp 48 (by decide)]
  exact Nat.lt_succ_self _

section
variable [Kraken.Labels]

omit [Host] [Kraken.Labels] in
/-- Bucket `I`'s key's 4 bytes in the block. -/
theorem key_win {ctrl : BitVec 64} {m I : Nat} (h : NoWrap (cellTableBlock ctrl m).1 (cellTableBlock ctrl m).2)
    (hI : I ≤ m) : Within (bucketAt ctrl 40 I) 4 (cellTableBlock ctrl m) := by
  have h1 := (blk_bucket h hI).1
  unfold Within at *
  omega

end

/-- **The group's matches of `h2`.** -/
theorem loaded_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 8) loaded (Pl c) g st) : Goal k c 8 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_loaded
  obtain ⟨i, t, σ', n, hit, hK, hP, hG⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hm64 : t.mask < 2 ^ 64 := by omega
  refine At2.walkA hr hp hA (in_base he hr rfl rfl hbg) c_loaded ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    set E := loaded.envAt k g st.data with hE
    have hbit := bit_eq (E := E) (hG.byte rfl rfl) (hK.byte rfl)
    have hlt : (hitT.eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
    have h54 : posS.eval E = BitVec.ofNat 64 (t.probeAt (hashN c i) n) := by
      show BinOp.apply .and .W64 (g 47) (g 35) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact and_ofNat hit.tbl.mask hm64 hP.pos
    have hm : Match E wLoaded.S0 st'.data := hm
  · have hpc : st'.pc = Host.addrOf (k + special.i) := hpc
    have hkp := gOf_keeps (σ := σNoHit) (js := probeJs ++ [52, 53]) rfl E
    have hit' := Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok1) hit
      (g' := gOf σNoHit E) fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega)
    have hB := blkEdge (B := special) (mB := []) (j' := 10) he (mA := []) rfl rfl (fun _ _ => Iff.rfl)
      (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hok1 (by decide) lim0_ok hit'.tbl.rt
      (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Pq c)
      ⟨i, t, σ', n, hit', hK.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega),
        hP.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega), h54, fun q hq => by
          rw [hkp (52 + q / 8) (by simp [probeJs]; omega)]; exact hG.bytes q hq⟩
    refine .done _ (.inr ⟨10, _, hB, ?_⟩)
    show (c.nArgs - (gOf σNoHit E 25).toNat) * itW + 2 * phW + (2 ^ 64 - (gOf σNoHit E 48).toNat / 16) * 2 ^ 20 + 1 <
      (c.nArgs - (E.vars 25).toNat) * itW + 2 * phW + (2 ^ 64 - (E.vars 48).toNat / 16) * 2 ^ 20 + 2 ^ 19 + 1
    rw [hkp 25 (by decide), hkp 48 (by decide)]
    omega
  · have hpc : st'.pc = Host.addrOf (k + hits.i) := hpc
    have hc1 : (z32 hitT).eval E = false := hc.1
    have h0 : (hitT.eval E).toNat ≠ 0 := by rw [eval_z32 hlt] at hc1; simpa using hc1
    have hkp := gOf_keeps (σ := σHits) (js := probeJs ++ [52, 53]) rfl E
    have hit' := Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok2) hit
      (g' := gOf σHits E) fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega)
    have h61 : gOf σHits E 61 = bucketAt (gOf σHits E 34) 40
        ((t.probeAt (hashN c i) n + cz (hitT.eval E).toNat) &&& t.mask) :=
      (eval_keyAt (eval_bucketT h54 hit.tbl.mask hm64)).trans (by rw [hkp 34 (by decide)])
    have hB := blkEdge (B := hits) (mB := [(61, 4)]) (j' := 9) he (mA := []) rfl rfl (by decide)
      (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide) (by decide) rfl hA hbg hm hpc hok2
      (by decide) lim0_ok
      hit'.tbl.rt (fun p hp => by
        rw [List.mem_singleton.mp hp]
        refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (gOf σHits E 61) 4 _
        rw [h61]
        exact key_win hit'.tbl.noWrap Nat.and_le_right)
      (.inr (.inl (Nat.le_refl _))) (fun q hq => by
        rw [List.mem_singleton.mp hq]
        show _ = (hits.envAt k (gOf σHits E) st'.data).base (7 + 0) + BitVec.ofInt 64 40
        rw [win_base (mB := [(61, 4)]) rfl (hbg.gOf (by decide) rfl) rfl]
        exact (key_alias (E := E) posS hitT).symm) (fun _ h => .inl h) (P' := Pm c)
      ⟨i, t, σ', n, hit', hK.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega),
        hP.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega), ⟨h54, fun q hq => by
          rw [hkp (52 + q / 8) (by simp [probeJs]; omega)]; exact hG.bytes q hq⟩, h0, hlt, fun b hb => by
          have h1 : (hitT.eval E).toNat.testBit b = true := hb
          rw [show (hitT.eval E).toNat.testBit b = _ from hbit b, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq] at h1
          exact h1⟩
    refine .done _ (.inr ⟨9, _, hB, ?_⟩)
    show (c.nArgs - (gOf σHits E 25).toNat) * itW + 2 * phW + (2 ^ 64 - (gOf σHits E 48).toNat / 16) * 2 ^ 20 + 2 +
      (hitT.eval E).toNat % 2 ^ 17 <
      (c.nArgs - (E.vars 25).toNat) * itW + 2 * phW + (2 ^ 64 - (E.vars 48).toNat / 16) * 2 ^ 20 + 2 ^ 19 + 1
    rw [hkp 25 (by decide), hkp 48 (by decide)]
    omega

section
variable [Kraken.Labels] {E : Env} {R : Nat}

omit [Host] in
/-- The mask with its lowest bit cleared (`blsr`'s idiom), and its test. -/
theorem eval_nextHit (h : E.vars 51 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    nextHitT.eval E = BitVec.ofNat 64 (R &&& (R - 1)) ∧
    (SBool.not (.cmp .eq .W16 (.bin .and .W16 (.un .trunc .W32 (.bin .add .W64 (.var 51) (.lit 18446744073709551615)))
      (.var 51)) (.lit 0))).eval E = !decide (R &&& (R - 1) = 0) :=
  let E' : Env := { E with regs := fun _ => E.vars 51 }
  ⟨eval_clrLowOf (env := E') (b := .rax) h h1 hR, eval_zBOf (env := E') (b := .rax) h h1 hR⟩

omit [Host] [Kraken.Labels] in
theorem and_pred_lt (h : 1 ≤ R) : R &&& (R - 1) < R := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

end

/-- **A match**: its bucket holds another key; the next match, or the group's done. -/
theorem hits_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 9) hits (Pm c) g st) : Goal k c 9 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_hits
  obtain ⟨i, t, σ', n, hit, hK, hP, hG, h0, hlt, hb⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(61, 4)]) rfl rfl hA
  have hi := hit.lt
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hm64 : t.mask < 2 ^ 64 := by omega
  have hrep := hit.tbl.rep
  have h51 : g 51 = BitVec.ofNat 64 (g 51).toNat := ofNat_toNat' _
  obtain ⟨b1, -, -⟩ := ctz_spec hlt h0
  obtain ⟨b2, b3⟩ := hb _ b1
  -- the match's bucket is full, of another key
  have hh2 : (HashTable.h2 (hashN c i)).toNat < 0x80 := HashTable.RawTable.h2_lt (hash_lt he hi)
  have hfull : t.Full ((t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask) := by
    unfold RawTable.Full
    rw [← hrep.shape.ctrl_full (HashTable.RawTable.probeAt_le t _ n) b2 (by rw [b3]; exact hh2), b3]
    exact hh2
  have hle : (t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask ≤ t.mask := Nat.and_le_right
  have hne : t.key ((t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask) ≠ keyN c i := fun h => by
    have h1 := hrep.full _ hle hfull
    have hl : i < (ProverAsm.Model.Segments.predArgs c.p c.kk).length := by rw [predArgs_length]; exact hi
    have h2 := seedsUpTo_key_none c.p c.kk he.nodup i hi
    have h3 : seed c i = (ProverAsm.Model.Segments.predArgs c.p c.kk)[i] := by simp [seed, List.getElem?_eq_getElem hl]
    rw [h, keyN, h3, h2] at h1
    cases h1
  have hbkt := eval_bucketT (E := hits.envAt k g st.data) (p := .var 54) (b := .var 51) hG.pos hit.tbl.mask hm64
  have h7 : (hits.envAt k g st.data).base 7 =
      bucketAt (g 34) 40 ((t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask) := by
    have h1 := hA.m.aliases (.bin .add .W64 (.var 34) (.bin .mul .W64 (.bin .add .W64
      (.un .neg .W64 (bucketT (.var 54) (.var 51))) (.bin .mul .W64 (.un .neg .W64 (bucketT (.var 54) (.var 51)))
      (.lit 4))) (.lit 8))) 7 40 rfl
    have h2 := (key_alias (E := hits.envAt k g st.data) (.var 54) (.var 51)).trans h1
    exact ((BitVec.add_right_inj _).mp (by rw [BitVec.add_comm _ ((hits.envAt k g st.data).base 7), ← h2,
      BitVec.add_comm])).trans (eval_keyAt hbkt)
  have hwd := (hit.tbl.body.elems _ hle hfull).1
  have hk32 : t.key ((t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask) < 2 ^ 32 := by
    rw [← hwd.2]; exact wordOf_lt_pow _ _ 4
  have hld : (hits.envAt k g st.data).load 7 0 4 =
      BitVec.ofNat 64 (t.key ((t.probeAt (hashN c i) n + cz (g 51).toNat) &&& t.mask)) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h7, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact congrArg _ hwd.2
  obtain ⟨e1, e2⟩ := eval_nextHit (E := hits.envAt k g st.data) h51 (Nat.pos_of_ne_zero h0) hlt
  have h61 := (win_base (mB := [(61, 4)]) (r := 0) (d := st.data) (k := k) rfl hbg rfl).symm.trans h7
  refine At2.walkA hr hp hA (in_blk he hr (more := [(61, 4)]) rfl (by decide) rfl hA hbg hit.tbl.rt fun p hp => by
    rw [List.mem_singleton.mp hp, h61]; exact key_win hit.tbl.noWrap hle) wHits ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine absurd ?_ hne
    have hc1 : (SBool.cmp .eq .W32 (.var 40) (.load 7 0 4)).eval (hits.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_iff_eq] at hc1
    rw [hld, show (hits.envAt k g st.data).vars 40 = _ from hK.key] at hc1
    have h1 := congrArg BitVec.toNat hc1
    rw [toNat_low, toNat_low] at h1
    have h2 := key_lt he hi
    simp only [BitVec.toNat_ofNat, Width.bits] at h1
    omega
  all_goals
    set E := hits.envAt k g st.data with hE
    have hm : Match E wHits.S1 st'.data := hm
    have hc1 := e2.symm.trans hc.1
  · -- the next match
    have hpc : st'.pc = Host.addrOf (k + hits.i) := hpc
    have h0' : (g 51).toNat &&& ((g 51).toNat - 1) ≠ 0 := by simpa using hc1
    have hlt' := and_pred_lt (Nat.pos_of_ne_zero h0)
    have hkp := gOf_keeps (σ := σNextHit) (js := probeJs ++ [52, 53, 54]) rfl E
    have hit' := Iter.leaf he (more := [(61, 4)]) rfl hA hm (edgeOk2_within hok1) hit
      (g' := gOf σNextHit E) fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega)
    have h51' : (gOf σNextHit E 51).toNat = (g 51).toNat &&& ((g 51).toNat - 1) :=
      (congrArg BitVec.toNat e1).trans (ofNat_toNat_lt (by omega))
    have h61 : gOf σNextHit E 61 = bucketAt (gOf σNextHit E 34) 40
        ((t.probeAt (hashN c i) n + cz (nextHitT.eval E).toNat) &&& t.mask) :=
      (eval_keyAt (eval_bucketT (E := E) (p := .var 54) hG.pos hit.tbl.mask hm64)).trans (by
        rw [hkp 34 (by decide)])
    have hB := blkEdge (B := hits) (mB := [(61, 4)]) (j' := 9) he (mA := [(61, 4)]) rfl rfl (by decide)
      (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide) (by decide) rfl hA hbg hm hpc hok1
      (by decide) lim0_ok
      hit'.tbl.rt (fun p hp => by
        rw [List.mem_singleton.mp hp]
        refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (gOf σNextHit E 61) 4 _
        rw [h61]
        exact key_win hit'.tbl.noWrap Nat.and_le_right)
      (.inr (.inl (Nat.le_refl _))) (fun q hq => by
        rw [List.mem_singleton.mp hq]
        show _ = (hits.envAt k (gOf σNextHit E) st'.data).base (7 + 0) + BitVec.ofInt 64 40
        rw [win_base (mB := [(61, 4)]) rfl (hbg.gOf (by decide) rfl) rfl]
        exact (key_alias (E := E) (.var 54) nextHitT).symm) (fun _ h => .inl h) (P' := Pm c)
      ⟨i, t, σ', n, hit', hK.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega),
        hP.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega),
        hG.keep fun j hj => hkp j (by simp [probeJs] at hj ⊢; omega), by rw [h51']; exact h0', by rw [h51']; omega,
        fun b hb' => hb b (by rw [h51', Nat.testBit_and, Bool.and_eq_true] at hb'; exact hb'.1)⟩
    refine .done _ (.inr ⟨9, _, hB, ?_⟩)
    show (c.nArgs - (gOf σNextHit E 25).toNat) * itW + 2 * phW + (2 ^ 64 - (gOf σNextHit E 48).toNat / 16) * 2 ^ 20 +
      2 + (gOf σNextHit E 51).toNat % 2 ^ 17 <
      (c.nArgs - (E.vars 25).toNat) * itW + 2 * phW + (2 ^ 64 - (E.vars 48).toNat / 16) * 2 ^ 20 + 2 +
        (g 51).toNat % 2 ^ 17
    rw [hkp 25 (by decide), hkp 48 (by decide), h51', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact Nat.add_lt_add_left hlt' _
  · -- no match left
    have hpc : st'.pc = Host.addrOf (k + special.i) := hpc
    have hit' := Iter.leaf he (more := [(61, 4)]) rfl hA hm (edgeOk2_within hok2) hit (g' := gOf [] E) fun j _ => rfl
    have hB := blkEdge (B := special) (mB := []) (j' := 10) he (mA := [(61, 4)]) rfl rfl (fun _ _ => Iff.rfl)
      (fun r h1 h2 => by simp at h2; omega) (by decide) rfl hA hbg hm hpc hok2 (by decide) lim0_ok hit'.tbl.rt
      (fun _ h => nomatch h) (.inr (.inl (Nat.zero_le _))) (fun _ h => nomatch h) (fun _ h => .inl h) (P' := Pq c)
      ⟨i, t, σ', n, hit', hK, hP, hG⟩
    refine .done _ (.inr ⟨10, _, hB, ?_⟩)
    show (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 1 <
      (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 2 + (g 51).toNat % 2 ^ 17
    omega

end

end ProverX64V3Clmul.Execute.SegRun.Args
