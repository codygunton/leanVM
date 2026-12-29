module

public import ProverX64V3Clmul.Execute.SegRun.Args.ProbeStep

/-!
# `Prediction::args` (x86-64): the group's special bytes

`special_step`: the group's matches done, its `EMPTY` or `DELETED` bytes give the insert slot if no group before did;
with an `EMPTY` byte the probe is over (`toSlot`), else the next group (`toGroup`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverX64V3Clmul.Pool.Fixups (ctz_spec movmsk_cmpeq_lt)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

public section

variable {c : Call} [Host] {k : Nat}

/-- **To the insert slot** `s`. -/
theorem toSlot (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtC k c (heap c 10) special (Pq c) g st) {S : SState} {σ : List (Nat × Sym)}
    (hm : Match (special.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + slot.i))
    (hok : edgeOk2 σ special slot 7 S lim0 = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1) {i s : Nat} {t : RawTable Nat Cell}
    {σ' : RtState} (hit : Iter c (gOf σ (special.envAt k g st.data)) st'.data i t σ')
    (hK : KeyG c (gOf σ (special.envAt k g st.data)) i)
    (hs : t.slotFrom (t.mask + 1) (hashN c i &&& t.mask) 0 = some s) (hle : s ≤ t.mask)
    (h25 : gOf σ (special.envAt k g st.data) 25 = g 25)
    (h55 : gOf σ (special.envAt k g st.data) 55 = BitVec.ofNat 64 s)
    (h63 : gOf σ (special.envAt k g st.data) 63 = BinOp.apply .add .W64 (gOf σ (special.envAt k g st.data) 34)
      (gOf σ (special.envAt k g st.data) 55)) : Goal k c 10 g st' := by
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  set g' := gOf σ (special.envAt k g st.data) with hg'
  have hbB : BaseG c g' := hbg.gOf hσ rfl
  have e63 : g' 63 = g' 34 + BitVec.ofNat 64 s := by rw [h63, h55]; simp only [BinOp.apply, low_W64, ext_W64]
  have hnw := hit.tbl.noWrap
  have b7 := win_base (B := slot) (mB := [(63, 1), (34, 16)]) (k := k) (d := st'.data) (r := 0) rfl hbB rfl
  have b8 := win_base (B := slot) (mB := [(63, 1), (34, 16)]) (k := k) (d := st'.data) (r := 1) rfl hbB rfl
  have hB := blkEdge (B := slot) (mB := [(63, 1), (34, 16)]) (j' := 11) he (mA := []) rfl rfl (by decide)
    (fun r h1 h2 => by
      simp only [List.length_cons, List.length_nil] at h2
      rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl <;> decide) (by decide) rfl hA hbg hm hpc hok hσ lim0_ok
    hit.tbl.rt (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (g' 63) 1 _
        rw [e63]
        exact blk_ctrl hnw (by omega) (by decide)
      · refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (g' 34) 16 _
        have h1 := blk_ctrl hnw (j := 0) (n := 16) (by omega) (by decide)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1)
    (.inl fun r h1 h2 => by
      simp only [List.length_cons, List.length_nil] at h2
      rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl <;> decide) (fun q hq => by
      simp only [slot, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g' 34) (g' 55) = (slot.envAt k g' st'.data).base (7 + 0) + BitVec.ofInt 64 0
        rw [b7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact h63.symm
      · show g' 34 = (slot.envAt k g' st'.data).base (7 + 1) + BitVec.ofInt 64 0
        rw [b8, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) (fun q hq => by
      simp only [slot, List.mem_append, List.mem_singleton] at hq
      refine hq.imp id fun h => ?_
      subst h
      have hal := hit.tbl.body.align
      simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (slot.envAt k g' st'.data).base 8 = g' 34 from b8, BitVec.ofInt_ofNat, BitVec.add_zero,
        show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega) (P' := Pt c)
    ⟨i, t, σ', s, hit, hK, hs, h55⟩
  refine .done _ (.inr ⟨11, _, hB, ?_⟩)
  show (c.nArgs - (g' 25).toNat) * itW + 4 < (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 1
  rw [h25]
  have := phW_big
  omega

/-- **To the next group.** -/
theorem toGroup (he : Entry c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtC k c (heap c 10) special (Pq c) g st) {S : SState} {σ : List (Nat × Sym)}
    (hm : Match (special.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + group.i))
    (hok : edgeOk2 σ special group 7 S lim0 = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1) {i n : Nat} {t : RawTable Nat Cell}
    {σ' : RtState} (hit : Iter c (gOf σ (special.envAt k g st.data)) st'.data i t σ')
    (hK : KeyG c (gOf σ (special.envAt k g st.data)) i) (hP : ProbeG c g i t n)
    (hP' : ProbeG c (gOf σ (special.envAt k g st.data)) i t (n + 1))
    (h25 : gOf σ (special.envAt k g st.data) 25 = g 25)
    (h60 : gOf σ (special.envAt k g st.data) 60 = BinOp.apply .add .W64 (gOf σ (special.envAt k g st.data) 34)
      (BinOp.apply .and .W64 (gOf σ (special.envAt k g st.data) 47) (gOf σ (special.envAt k g st.data) 35))) :
    Goal k c 10 g st' := by
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  set g' := gOf σ (special.envAt k g st.data) with hg'
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hple := HashTable.RawTable.probeAt_le t (hashN c i) (n + 1)
  have e60 : g' 60 = g' 34 + BitVec.ofNat 64 (t.probeAt (hashN c i) (n + 1)) := by
    rw [h60]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [and_ofNat hit.tbl.mask (by omega) hP'.pos]
  have hB := blkEdge (B := group) (mB := [(60, 16)]) (j' := 7) he (mA := []) rfl rfl (by decide)
    (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide) (by decide) rfl hA hbg hm hpc hok hσ lim0_ok
    hit.tbl.rt (fun p hp => by
      rw [List.mem_singleton.mp hp]
      refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
      show Within (g' 60) 16 _
      rw [e60]
      exact blk_ctrl hit.tbl.noWrap (by omega) (by decide))
    (.inr (.inl (Nat.le_refl _))) (fun q hq => by
      rw [List.mem_singleton.mp hq]
      show _ = (group.envAt k g' st'.data).base (7 + 0) + BitVec.ofInt 64 0
      rw [win_base (mB := [(60, 16)]) rfl (hbg.gOf hσ rfl) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact h60.symm) (fun _ h => .inl h) (P' := Pg c) ⟨i, t, σ', n + 1, hit, hK, hP'⟩
  refine .done _ (.inr ⟨7, _, hB, ?_⟩)
  have hnlt := hP'.nlt
  show (c.nArgs - (g' 25).toNat) * itW + 2 * phW + grpW g' + 2 ^ 19 + 2 <
    (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 1
  have h1 : grpW g' = (2 ^ 64 - (n + 1)) * 2 ^ 20 := by
    rw [grpW, hP'.stride, ofNat_toNat_lt (by omega), Nat.mul_div_cancel_left _ (by decide)]
  have h2 : grpW g = (2 ^ 64 - n) * 2 ^ 20 := by
    rw [grpW, hP.stride, ofNat_toNat_lt (by omega), Nat.mul_div_cancel_left _ (by decide)]
  rw [h25, h1, h2]
  omega

/-- **The group's special bytes**: the insert slot, or the next group. -/
theorem special_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 10) special (Pq c) g st) : Goal k c 10 g st := by
  obtain ⟨hok0, -, hok1, -, hok2, -, hok3, -, hok4, -⟩ := ok_special
  obtain ⟨i, t, σ', n, hit, hK, hP, hG⟩ := hA.p
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hm64 : t.mask < 2 ^ 64 := by omega
  set E := special.envAt k g st.data with hE
  have hbytes := hG.byte (E := E) rfl rfl
  have hbS := bit_top (E := E) hbytes
  have hltS : (specT.eval E).toNat < 2 ^ 16 := top_lt _
  have hbE := bit_eq (E := E) hbytes ones_byte
  have hltE : (emptyT.eval E).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
  obtain ⟨hn0, hs0⟩ := first_ctz hbS hltS
  -- the group has an `EMPTY` byte exactly when the mask is not `0`
  have hnoE : (emptyT.eval E).toNat = 0 → ∀ j < 16, t.ctrl (t.probeAt (hashN c i) n + j) ≠ ctrlEmpty :=
    fun h0 j hj hc => by
      have h1 : (emptyT.eval E).toNat.testBit j = _ := hbE j
      rw [h0, Nat.zero_testBit, hc] at h1
      simp [hj] at h1
  have hno : (specT.eval E).toNat = 0 → ∀ j < 16, t.ctrl (t.probeAt (hashN c i) n + j) ≠ ctrlEmpty :=
    fun h0 j hj hc => by
      have h1 := HashTable.RawTable.firstSpecial_none (hn0 h0) j hj
      rw [hc] at h1
      exact absurd h1 (by decide)
  have hz : (z32 emptyT).eval E = decide ((emptyT.eval E).toNat = 0) := eval_z32 hltE
  have hzS : (z32 specT).eval E = decide ((specT.eval E).toNat = 0) := eval_z32 hltS
  have hfnd : foundC.eval E = decide (g 49 = 1#64) := by
    simp only [foundC, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rfl
  have h47 : nextPosT.eval E = BitVec.ofNat 64 16 + (g 48 + BitVec.ofNat 64 (t.probeAt (hashN c i) n)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 48) (g 54)) = _
    rw [hG.pos]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h48 : nextStrideT.eval E = BitVec.ofNat 64 16 + g 48 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 48) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have hslot : slotT.eval E = BitVec.ofNat 64 ((t.probeAt (hashN c i) n + cz (specT.eval E).toNat) &&& t.mask) :=
    eval_bucketT (p := .var 54) hG.pos hit.tbl.mask hm64
  have hsf : ∀ {n1 j1}, n1 < t.mask + 1 → t.firstSpecial (t.probeAt (hashN c i) n1) = some j1 →
      (∀ n' < n1, t.firstSpecial (t.probeAt (hashN c i) n') = none) →
      t.slotFrom (t.mask + 1) (hashN c i &&& t.mask) 0 = some ((t.probeAt (hashN c i) n1 + j1) &&& t.mask) :=
    fun h1 h2 h3 => slotFrom_first t (hashN c i) (t.mask + 1) 0 _ _ (Nat.zero_le _) (by omega) h2 fun n' _ h => h3 n' h
  have notFound : foundC.eval E = false → ∀ n' < n, t.firstSpecial (t.probeAt (hashN c i) n') = none := fun h => by
    rw [hfnd, decide_eq_false_iff_not] at h
    exact hP.slot.elim (fun h1 => h1.2) fun h1 => absurd h1.1 h
  have noneUpTo : foundC.eval E = false → (specT.eval E).toNat = 0 →
      ∀ n' < n + 1, t.firstSpecial (t.probeAt (hashN c i) n') = none := fun h h0 n' hn' => by
    rcases Nat.lt_or_ge n' n with h1 | h1
    · exact notFound h n' h1
    · rw [show n' = n by omega]; exact hn0 h0
  refine At2.walkA hr hp hA (in_base he hr rfl rfl (BaseG.of (more := []) rfl rfl hA)) c_special ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a slot found before, the probe over
    have hkp := gOf_keeps (σ := σSlotFound)
      (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 62]) rfl E
    have hf : foundC.eval E = true := hc.2.1
    rw [hfnd, decide_eq_true_eq] at hf
    obtain ⟨-, n1, hn1, j1, hj1, h50, hb⟩ := hP.slot.resolve_left fun h => by
      rw [h.1] at hf; exact absurd hf (by decide)
    exact toSlot he hA hm hpc hok0 (by decide) (Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok0) hit
      fun j hj => hkp j (by simp at hj ⊢; omega)) (hK.keep fun j hj => hkp j (by simp at hj ⊢; omega))
      (hsf (Nat.lt_trans hn1 hP.nlt) hj1 hb) Nat.and_le_right (hkp 25 (by decide)) h50 rfl
  · -- a slot found before, the next group
    have hkp := gOf_keeps (σ := σNextFound)
      (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 50, 62]) rfl E
    have hf : foundC.eval E = true := hc.2.1
    rw [hfnd, decide_eq_true_eq] at hf
    obtain ⟨-, n1, hn1, j1, hj1, h50, hb⟩ := hP.slot.resolve_left fun h => by
      rw [h.1] at hf; exact absurd hf (by decide)
    have he0 : (SBool.not (z32 emptyT)).eval E = false := hc.1
    have he0 : (emptyT.eval E).toNat = 0 := by simpa [SBool.eval, hz] using he0
    exact toGroup he hA hm hpc hok1 (by decide) (Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok1) hit
      fun j hj => hkp j (by simp at hj ⊢; omega)) (hK.keep fun j hj => hkp j (by simp at hj ⊢; omega)) hP
      (hP.next hit.tbl.rep (by omega) (hnoE he0) h47 h48 (.inr ⟨rfl, n1, by omega, j1, hj1,
        (hkp 50 (by decide)).trans h50, hb⟩)) (hkp 25 (by decide)) rfl
  · -- no slot yet, none in this group
    have hkp := gOf_keeps (σ := σNextNone)
      (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 62]) rfl E
    have hS0 : (z32 specT).eval E = true := hc.1
    rw [hzS, decide_eq_true_eq] at hS0
    exact toGroup he hA hm hpc hok2 (by decide) (Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok2) hit
      fun j hj => hkp j (by simp at hj ⊢; omega)) (hK.keep fun j hj => hkp j (by simp at hj ⊢; omega)) hP
      (hP.next hit.tbl.rep (by omega) (hno hS0) h47 h48 (.inl ⟨rfl, noneUpTo hc.2.1 hS0⟩)) (hkp 25 (by decide)) rfl
  · -- the slot in this group, the probe over
    have hkp := gOf_keeps (σ := σSlotNew) (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 62]) rfl E
    have hS0 : (z32 specT).eval E = false := hc.2.1
    rw [hzS, decide_eq_false_iff_not] at hS0
    exact toSlot he hA hm hpc hok3 (by decide) (Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok3) hit
      fun j hj => hkp j (by simp at hj ⊢; omega)) (hK.keep fun j hj => hkp j (by simp at hj ⊢; omega))
      (hsf hP.nlt (hs0 hS0).1 (notFound hc.2.2.1)) Nat.and_le_right (hkp 25 (by decide)) hslot rfl
  · -- the slot in this group, the next one
    have hkp := gOf_keeps (σ := σNextNew) (js := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 62]) rfl E
    have hS0 : (z32 specT).eval E = false := hc.2.1
    rw [hzS, decide_eq_false_iff_not] at hS0
    have he0 : (SBool.not (z32 emptyT)).eval E = false := hc.1
    have he0 : (emptyT.eval E).toNat = 0 := by simpa [SBool.eval, hz] using he0
    exact toGroup he hA hm hpc hok4 (by decide) (Iter.leaf he (more := []) rfl hA hm (edgeOk2_within hok4) hit
      fun j hj => hkp j (by simp at hj ⊢; omega)) (hK.keep fun j hj => hkp j (by simp at hj ⊢; omega)) hP
      (hP.next hit.tbl.rep (by omega) (hnoE he0) h47 h48 (.inr ⟨rfl, n, Nat.lt_succ_self _, _, (hs0 hS0).1, hslot,
        notFound hc.2.2.1⟩)) (hkp 25 (by decide)) rfl

end

end ProverX64V3Clmul.Execute.SegRun.Args
