module

public import ProverX64V3Clmul.Execute.SegRun.Args.ProbeStep
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# `Prediction::args` (x86-64): the insert slot

- `slot_step`: the slot's control byte; if its bucket is full (a table of fewer than 16 buckets) the fix-up takes the
  first group's lowest special byte;
- `fixup_step`: that slot's control byte;
- `insert_step`: the key's `h2` stored there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverX64V3Clmul.Pool.Fixups (and_mask_mod)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty bucketAt)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)

public section

variable {c : Call}

/-- The ghosts the slot's steps keep. -/
abbrev slotJs : List Nat := [22, 23, 24, 25, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 62]

section
variable [Kraken.Labels] {E : Env}

/-- A control byte, read through a window at it. -/
theorem load_byte {r o : Nat} {a : BitVec 64} {b : UInt8} (h7 : E.base r + BitVec.ofNat 64 o = a)
    (hb : E.mem0.get? a = some b) : E.load r o 1 = BitVec.ofNat 64 b.toNat := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h7, wordOf, List.range_one, List.map_singleton, List.sum_singleton,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  simp

/-- `jns`: the control byte's top bit. -/
theorem eval_jns {b : UInt8} (h : byteT.eval E = BitVec.ofNat 64 b.toNat) :
    (SBool.not (.msb .W8 (.bin .and .W8 byteT byteT))).eval E = decide (b.toNat < 0x80) := by
  have hb := UInt8.toNat_lt b
  have h1 : low .W8 ((Sym.bin .and .W8 byteT byteT).eval E) = BitVec.ofNat 8 b.toNat := by
    show low .W8 (BinOp.apply .and .W8 (byteT.eval E) (byteT.eval E)) = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, BitVec.and_self, toNat_low, toNat_ext, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [SBool.eval, h1]
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, ← decide_not]
  apply decide_eq_decide.mpr
  show ¬ (2 ^ (8 - 1) ≤ b.toNat) ↔ _
  omega

/-- The old byte's low bit: `1` for `EMPTY`, `0` for `DELETED`. -/
theorem eval_lowBit {b : UInt8} (h : E.vars 58 = BitVec.ofNat 64 b.toNat)
    (hb : b = ctrlEmpty ∨ b = HashTable.ctrlDeleted) :
    lowBitT.eval E = BitVec.ofNat 64 (if b = ctrlEmpty then 1 else 0) := by
  simp only [lowBitT, Sym.eval, h]
  rcases hb with rfl | rfl <;> decide

/-- **The mirror's position.** -/
theorem eval_mirrorS {s mask b : Nat} (h57 : E.vars 57 = BitVec.ofNat 64 s) (h35 : E.vars 35 = BitVec.ofNat 64 mask)
    (hb : mask + 1 = 2 ^ b) (hlt : mask < 2 ^ 63) :
    mirrorS.eval E + BitVec.ofNat 64 16 = BitVec.ofNat 64 (mirrorPos mask s) := by
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 64 < 2 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : 2 ^ b ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hb64
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by rw [h] at hq; simp at hq
  have h1 : mirrorS.eval E = BitVec.ofNat 64 ((s + 16 * mask) % (mask + 1)) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (E.vars 57) (BitVec.ofNat 64 18446744073709551600))
      (E.vars 35) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    refine and_ofNat h35 (by omega) ?_
    rw [h57, ← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod (by omega),
      show mask = 2 ^ b - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ b - 1 + 1 = 2 ^ b by omega]
    have h2 : s + 18446744073709551600 + 2 ^ b * 16 = s + 16 * (2 ^ b - 1) + 2 ^ b * q := by
      rw [← hq]
      omega
    have h3 := congrArg (· % 2 ^ b) h2
    simp only [Nat.add_mul_mod_self_left] at h3
    exact h3
  rw [h1, ← BitVec.ofNat_add]
  rfl

end

variable [Host] {k : Nat}

/-- **To the insert**: the slot `s` and its control byte. -/
theorem toInsert (he : Entry c) {A : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = baseRs ++ mA)
    (hdA : A.dirty = [(0, 0, frameSize)]) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtC k c (heap c j) A P g st)
    (hbg : BaseG c g) {S : SState} {σ : List (Nat × Sym)}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + insert.i))
    (hok : edgeOk2 σ A insert 7 S lim0 = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1) {i s : Nat} {t : RawTable Nat Cell}
    {σ' : RtState} (hit : Iter c (gOf σ (A.envAt k g st.data)) st'.data i t σ')
    (hK : KeyG c (gOf σ (A.envAt k g st.data)) i) (hs : t.findInsertSlot (hashN c i) = some s)
    (h57 : gOf σ (A.envAt k g st.data) 57 = BitVec.ofNat 64 s)
    (h58 : gOf σ (A.envAt k g st.data) 58 = BitVec.ofNat 64 (t.ctrl s).toNat)
    (h65 : gOf σ (A.envAt k g st.data) 65 = BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 34)
      (gOf σ (A.envAt k g st.data) 57)) :
    AtC k c (heap c 13) insert (Pi c) (gOf σ (A.envAt k g st.data)) st' := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hle := (hit.tbl.rep.findInsertSlot_spec hs).1
  have e65 : g' 65 = g' 34 + BitVec.ofNat 64 s := by rw [h65, h57]; simp only [BinOp.apply, low_W64, ext_W64]
  exact blkEdge (B := insert) (mB := [(65, 1)]) (j' := 13) he hrsA rfl (by decide)
    (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide)
    (fun q hq => List.mem_singleton.mp (hdA ▸ hq)) rfl hA hbg hm hpc hok hσ lim0_ok
    hit.tbl.rt (fun p hp => by
      rw [List.mem_singleton.mp hp]
      refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
      show Within (g' 65) 1 _
      rw [e65]
      exact blk_ctrl hit.tbl.noWrap (by omega) (by decide))
    (.inr (.inl (Nat.le_refl _))) (fun q hq => by
      rw [List.mem_singleton.mp hq]
      show _ = (insert.envAt k g' st'.data).base (7 + 0) + BitVec.ofInt 64 0
      rw [win_base (mB := [(65, 1)]) rfl (hbg.gOf hσ rfl) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact h65.symm) (fun _ h => .inl h) ⟨i, t, σ', s, hit, hK, hs, h57, h58⟩

/-- **The insert slot's control byte.** -/
theorem slot_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 11) slot (Pt c) g st) : Goal k c 11 g st := by
  obtain ⟨hok0, -, hok1, -⟩ := ok_slot
  obtain ⟨i, t, σ', s, hit, hK, hs, h55⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(63, 1), (34, 16)]) rfl rfl hA
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hrep := hit.tbl.rep
  set E := slot.envAt k g st.data with hE
  have hfind : t.findInsertSlot (hashN c i) = some (t.fixup s) := by
    rw [RawTable.findInsertSlot, hs]; rfl
  obtain ⟨hfle, hfnf, -⟩ := hrep.findInsertSlot_spec hfind
  have hsle : s ≤ t.mask := by
    obtain ⟨n, -, -, j, -, rfl, -⟩ := HashTable.RawTable.slotFrom_spec t (hashN c i) _ 0 s hs
    exact Nat.and_le_right
  have h7 : E.base 7 = g 34 + BitVec.ofNat 64 s := by
    have h1 := hA.m.aliases (.bin .add .W64 (.var 34) (.var 55)) 7 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    rw [← h1]
    show BinOp.apply .add .W64 (g 34) (g 55) = _
    rw [h55]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h8 : E.base 8 = g 34 := win_base (mB := [(63, 1), (34, 16)]) (r := 1) rfl hbg rfl
  have hctl : ∀ j < t.mask + 16, st.data.dmem.get? (g 34 + BitVec.ofNat 64 j) = some (t.ctrl j) :=
    fun j hj => hit.tbl.body.ctrlBytes j hj
  have hbyte : byteT.eval E = BitVec.ofNat 64 (t.ctrl s).toNat :=
    ProverX64V3Clmul.Pool.Fixups.eval_zext8 (load_byte (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (by rw [h7]; exact hctl s (by omega))) (UInt8.toNat_lt _)
  have hjns := eval_jns hbyte
  have h63 : g 63 = g 34 + BitVec.ofNat 64 s := (win_base (mB := [(63, 1), (34, 16)]) (r := 0) rfl hbg rfl).symm.trans h7
  have hw0 := blk_ctrl hit.tbl.noWrap (j := 0) (n := 16) (by omega) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
  refine At2.walkA hr hp hA (in_blk he hr (more := [(63, 1), (34, 16)]) rfl (by decide) rfl hA hbg hit.tbl.rt fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [h63]; exact blk_ctrl hit.tbl.noWrap (n := 1) (by omega) (by decide)
    · rw [List.mem_singleton.mp hp]; exact hw0) wSlot ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a full bucket: the first group's lowest special byte
    have hm : Match E wSlot.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + fixup.i) := hpc
    have hfull : t.Full s := of_decide_eq_true (hjns.symm.trans hc.1)
    have hbytes : ∀ q < 16, ProverX64V3Clmul.Pool.Fixups.byteV E [.load 8 0 8, .load 8 8 8] q =
        (t.ctrl (0 + q)).toNat := fun q hq => by
      have h1 : (if q / 8 = 0 then Sym.load 8 0 8 else .load 8 8 8).eval E = E.load 8 (8 * (q / 8)) 8 := by
        rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> rw [h] <;> rfl
      have h2 := congrArg UInt8.toNat (byteOf_load (env := E) (r := 8) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
        (Nat.mod_lt _ (by decide)) (by decide))
      rw [show 8 * (q / 8) + q % 8 = q by omega, h8, show E.mem0.get? _ = _ from hctl q (by omega), Option.getD_some,
        Sym.byteOf, UInt8.toNat_ofNat'] at h2
      rw [lane2 _ _ hq, h1, Nat.zero_add]
      exact h2
    obtain ⟨f0, f1⟩ := first_ctz (bit_top hbytes) (top_lt _)
    have hR0 : ((movmskB 16 [.load 8 0 8, .load 8 8 8]).eval E).toNat ≠ 0 := fun h0 => by
      have h1 := f0 h0
      have h2 : t.fixup s = 0 := by simp [RawTable.fixup, hfull, h1]
      rw [h2] at hfnf
      have h3 := HashTable.RawTable.firstSpecial_none h1 0 (by decide)
      exact hfnf h3
    have hfix : fixT.eval E = BitVec.ofNat 64 (t.fixup s) := by
      have h1 : t.fixup s = cz ((movmskB 16 [.load 8 0 8, .load 8 8 8]).eval E).toNat := by
        simp only [RawTable.fixup, hfull, ↓reduceIte, (f1 hR0).1, Option.getD_some]
      rw [h1]
      exact eval_cz _
    have hkp := gOf_keeps (σ := σFix) (js := slotJs) rfl E
    have hit' := Iter.leaf he (more := [(63, 1), (34, 16)]) rfl hA hm (edgeOk2_within hok0) hit
      (g' := gOf σFix E) fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)
    have h64 : gOf σFix E 64 = gOf σFix E 34 + BitVec.ofNat 64 (t.fixup s) :=
      (eval_ctrlAt hfix).trans (by rw [hkp 34 (by decide)])
    have hB := blkEdge (B := fixup) (mB := [(64, 1)]) (j' := 12) he (mA := [(63, 1), (34, 16)]) rfl rfl (by decide)
      (fun r h1 h2 => by rw [show r = 7 by simp at h2; omega]; decide) (by decide) rfl hA hbg hm hpc hok0
      (by decide) lim0_ok
      hit'.tbl.rt (fun p hp => by
        rw [List.mem_singleton.mp hp]
        refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (gOf σFix E 64) 1 _
        rw [h64]
        exact blk_ctrl hit'.tbl.noWrap (by omega) (by decide))
      (.inr (.inl (Nat.le_refl _))) (fun q hq => by
        rw [List.mem_singleton.mp hq]
        show _ = (fixup.envAt k (gOf σFix E) st'.data).base (7 + 0) + BitVec.ofInt 64 0
        rw [win_base (mB := [(64, 1)]) rfl (hbg.gOf (by decide) rfl) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]
        rfl) (fun _ h => .inl h) (P' := Pf c)
      ⟨i, t, σ', _, hit', hK.keep fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega), hfind, hfix⟩
    refine .done _ (.inr ⟨12, _, hB, ?_⟩)
    show (c.nArgs - (gOf σFix E 25).toNat) * itW + 3 < (c.nArgs - (E.vars 25).toNat) * itW + 4
    rw [hkp 25 (by decide)]
    exact Nat.lt_succ_self _
  · -- the bucket is not full
    have hm : Match E wSlot.S1 st'.data := hm
    have hnf : ¬ t.Full s := of_decide_eq_false (hjns.symm.trans hc.1)
    rw [show t.fixup s = s by simp [RawTable.fixup, hnf]] at hfind
    have hkp := gOf_keeps (σ := σInsert) (js := slotJs) rfl E
    have hit' := Iter.leaf he (more := [(63, 1), (34, 16)]) rfl hA hm (edgeOk2_within hok1) hit
      (g' := gOf σInsert E) fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)
    have hB := toInsert he (mA := [(63, 1), (34, 16)]) rfl rfl hA hbg hm hpc hok1 (by decide) hit'
      (hK.keep fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)) hfind h55 hbyte rfl
    refine .done _ (.inr ⟨13, _, hB, ?_⟩)
    show (c.nArgs - (gOf σInsert E 25).toNat) * itW + 2 < (c.nArgs - (E.vars 25).toNat) * itW + 4
    rw [hkp 25 (by decide)]
    omega

/-- **The fix-up's slot's control byte.** -/
theorem fixup_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 12) fixup (Pf c) g st) : Goal k c 12 g st := by
  obtain ⟨hok, -⟩ := ok_fixup
  obtain ⟨i, t, σ', s, hit, hK, hs, h56⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(64, 1)]) rfl rfl hA
  have hle := (hit.tbl.rep.findInsertSlot_spec hs).1
  have h7 : (fixup.envAt k g st.data).base 7 = g 34 + BitVec.ofNat 64 s := by
    have h1 := hA.m.aliases (.bin .add .W64 (.var 34) (.var 56)) 7 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    rw [← h1]
    show BinOp.apply .add .W64 (g 34) (g 56) = _
    rw [h56]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h64 := (win_base (mB := [(64, 1)]) (r := 0) (d := st.data) (k := k) rfl hbg rfl).symm.trans h7
  refine At2.walkA hr hp hA (in_blk he hr (more := [(64, 1)]) rfl (by decide) rfl hA hbg hit.tbl.rt fun p hp => by
    rw [List.mem_singleton.mp hp, h64]; exact blk_ctrl hit.tbl.noWrap (n := 1) (by omega) (by decide)) wFixup ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := fixup.envAt k g st.data with hE
  have hm : Match E wFixup.S0 st'.data := hm
  have hbyte : byteT.eval E = BitVec.ofNat 64 (t.ctrl s).toNat :=
    ProverX64V3Clmul.Pool.Fixups.eval_zext8 (load_byte (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (by rw [h7]; exact hit.tbl.body.ctrlBytes s (by simp only [HashTable.ctrlLen]; omega))) (UInt8.toNat_lt _)
  have hkp := gOf_keeps (σ := σInsertFix) (js := slotJs) rfl E
  have hit' := Iter.leaf he (more := [(64, 1)]) rfl hA hm (edgeOk2_within hok) hit
    (g' := gOf σInsertFix E) fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)
  have hB := toInsert he (mA := [(64, 1)]) rfl rfl hA hbg hm hpc hok (by decide) hit'
    (hK.keep fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)) hs h56 hbyte rfl
  refine .done _ (.inr ⟨13, _, hB, ?_⟩)
  show (c.nArgs - (gOf σInsertFix E 25).toNat) * itW + 2 < (c.nArgs - (E.vars 25).toNat) * itW + 3
  rw [hkp 25 (by decide)]
  exact Nat.lt_succ_self _

omit [Host] in
/-- The key's `h2`, the byte an insert stores. -/
theorem h2B_byte [Kraken.Labels] {E : Env} {h : Nat} (h41 : E.vars 41 = BitVec.ofNat 64 h) (hlt : h < 2 ^ 64) :
    Sym.byteOf (h2B.eval E) 0 = HashTable.h2 h := by
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  simp only [h2B, h2S, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, h41, toNat_ext, toNat_low, HashTable.h2,
    UInt8.toNat_ofNat', Width.bits]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, ProverX64V3Clmul.Pool.Fixups.toNat_ushiftRight',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
  omega

omit [Host] in
/-- The mirror of a slot is itself or beyond the buckets. -/
theorem mirror_or {t : RawTable Nat Cell} {mp : Nat → Option Cell} (hr : t.Rep foldHash mp) {s : Nat}
    (hs : s ≤ t.mask) : mirrorPos t.mask s = s ∨ t.mask < mirrorPos t.mask s := by
  have hmp := hr.shape.mirrorPos_eq hs
  by_cases h16 : 16 ≤ t.mask + 1
  · by_cases hs16 : 16 ≤ s
    · exact .inl ((hmp.1 h16).1 hs16)
    · exact .inr (by rw [(hmp.1 h16).2 (by omega)]; omega)
  · exact .inr (by rw [hmp.2 (by omega)]; omega)

omit [Host] in
theorem mirror_le (m s : Nat) : mirrorPos m s ≤ m + 16 := by
  unfold mirrorPos
  have := Nat.mod_lt (s + 16 * m) (show 0 < m + 1 by omega)
  omega

/-- A heap window's writes. -/
theorem heap_lim {bl : List (BitVec 64 × Nat)} {σ' : RtState} {d : MachineData} (hrt : RtNow c σ' bl d) {b : BitVec 64}
    {n m : Nat} (hmn : m ≤ n) {q : BitVec 64 × Nat} (hq : q ∈ bl) (hw : Within b n q) :
    m ≤ n ∧ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  ⟨hmn, fun i hi => (hrt.within hq hw i hi).1⟩

/-- **The slot's control byte stored.** -/
theorem insert_step (he : Entry c) (hr : c.ρ.Acc) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c (heap c 13) insert (Pi c) g st) : Goal k c 13 g st := by
  obtain ⟨hok, -⟩ := ok_insert
  obtain ⟨hlim, hwr⟩ := insert_lim
  obtain ⟨i, t, σ', s, hit, hK, hs, h57, h58⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(65, 1)]) rfl rfl hA
  obtain ⟨s1, s2, -, -⟩ := hit.tbl.small
  have hrep := hit.tbl.rep
  obtain ⟨hle, hnf, -⟩ := hrep.findInsertSlot_spec hs
  obtain ⟨b, hb⟩ := hrep.pow2
  have h7 : (insert.envAt k g st.data).base 7 = g 34 + BitVec.ofNat 64 s := by
    have h1 := hA.m.aliases (.bin .add .W64 (.var 34) (.var 57)) 7 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    rw [← h1]
    show BinOp.apply .add .W64 (g 34) (g 57) = _
    rw [h57]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h65 := (win_base (mB := [(65, 1)]) (r := 0) (d := st.data) (k := k) rfl hbg rfl).symm.trans h7
  have hw7 := blk_ctrl hit.tbl.noWrap (j := s) (n := 1) (by omega) (by decide)
  refine At2.walkA hr hp hA (in_blk he hr (more := [(65, 1)]) rfl (by decide) rfl hA hbg hit.tbl.rt fun p hp => by
    rw [List.mem_singleton.mp hp, h65]; exact hw7) wInsert ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := insert.envAt k g st.data with hE
  have hm : Match E wInsert.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + mirror.i) := hpc
  have hr7 : E.regions[7]? = some (g 34 + BitVec.ofNat 64 s, 1) := by
    have h1 : E.regions[7]? = some (g 65, 1) := by
      show (insert.regions g)[7]? = _
      rw [regions_tail (more := [(65, 1)]) rfl hbg (le_refl _)]; rfl
    rw [h1, ← h7, Env.base_eq h1]
  have hkp := gOf_keeps (σ := σMirror) (js := slotJs ++ [57]) rfl E
  have hrt' : RtNow c σ' [cellTableBlock (g 34) t.mask] st'.data :=
    RtNow.leaf7 he (more := [(65, 1)]) rfl hA hit.tbl.rt hm (edgeOk2_within hok) fun q hq => by
      simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hq
      refine hq.imp id fun h b n hb => ?_
      subst h
      rw [hr7] at hb
      cases hb
      exact ⟨le_refl _, _, List.mem_singleton_self _, hw7⟩
  -- the memory: the one byte
  have hnew : st'.data.dmem.get? (g 34 + BitVec.ofNat 64 s) = some (HashTable.h2 (hashN c i)) := by
    have h1 := hm.mem 7 _ 1 hr7 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, memByte, hwr] at h1
    rw [h1]
    exact congrArg some (h2B_byte (E := E) hK.hash (hash_lt he hit.lt))
  have hold : ∀ a, a ≠ g 34 + BitVec.ofNat 64 s → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm.sameOutside_within hA.wf hlim a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha (by
      rw [List.mem_singleton.mp hq, hr7] at hb
      rw [List.mem_singleton.mp hq] at h1 h2
      cases hb
      exact BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega))
  have hg34 : gOf σMirror E 34 = g 34 := hkp 34 (by decide)
  have hit' : Iter c (gOf σMirror E) { st'.data with dmem := st.data.dmem } i t σ' :=
    hit.keep (fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega)) (hm.df.trans hit.base.df) (fun _ _ => rfl)
      ⟨⟨hit.tbl.rt.at', hit.tbl.rt.own, hit.tbl.rt.live, hit.tbl.rt.handed, hit.tbl.rt.hole, hit.tbl.rt.threads⟩,
        hit.tbl.rt.perm⟩
  have hmir := eval_mirrorS (E := E) h57 hit.tbl.mask hb (by omega)
  have h66 : gOf σMirror E 66 = g 34 + BitVec.ofNat 64 (mirrorPos t.mask s) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 34) (mirrorS.eval E)) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, hmir]
  have h67 : gOf σMirror E 67 = bucketAt (g 34) 40 s := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 34) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (UnOp.apply .neg .W64 (g 57)) (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (g 57)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) = _
    rw [h57]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
    exact bucket_alg _ _
  have hmle := mirror_le t.mask s
  obtain ⟨hbW, hbN⟩ := blk_bucket hit.tbl.noWrap hle
  have hbB := hbg.gOf (σ := σMirror) (env := E) (by decide) rfl
  have b7 := win_base (B := mirror) (mB := [(66, 1), (67, 40)]) (k := k) (d := st'.data) (r := 0) rfl hbB rfl
  have b8 := win_base (B := mirror) (mB := [(66, 1), (67, 40)]) (k := k) (d := st'.data) (r := 1) rfl hbB rfl
  have hB := blkEdge (B := mirror) (mB := [(66, 1), (67, 40)]) (j' := 14) he (mA := [(65, 1)]) rfl rfl (by decide)
    (fun r h1 h2 => by
      simp only [List.length_cons, List.length_nil] at h2
      rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl <;> decide) (by decide) rfl hA hbg hm hpc hok (by decide)
    (fun q hq => by
      simp only [limI, List.mem_cons, List.not_mem_nil, or_false] at hq
      refine hq.imp id fun h b n hb => ?_
      subst h
      rw [hr7] at hb
      cases hb
      exact heap_lim hit.tbl.rt (le_refl _) (List.mem_singleton_self _) hw7) hrt' (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (gOf σMirror E 66) 1 _
        rw [h66]
        exact blk_ctrl hit.tbl.noWrap (by omega) (by decide)
      · refine ⟨by decide, _, List.mem_singleton_self _, ?_⟩
        show Within (gOf σMirror E 67) 40 _
        rw [h67]
        exact hbW) (.inr (.inr ⟨_, _, rfl, by
      show Apart (gOf σMirror E 66) 1 (gOf σMirror E 67) 40
      rw [h66, h67]
      unfold Apart
      rw [hbN, toNat_add_ofNat _ _ (by omega)]
      omega⟩)) (fun q hq => by
      simp only [mirror, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g 34) (mirrorS.eval E) = (mirror.envAt k (gOf σMirror E) st'.data).base (7 + 0) +
          BitVec.ofInt 64 (-16)
        rw [b7]
        show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 34) (mirrorS.eval E)) (BitVec.ofNat 64 16) +
          BitVec.ofInt 64 (-16)
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
      · show bucketEndS.eval E = (mirror.envAt k (gOf σMirror E) st'.data).base (7 + 1) + BitVec.ofInt 64 40
        rw [b8]
        show _ = BinOp.apply .sub .W64 (bucketEndS.eval E) (BitVec.ofNat 64 40) + BitVec.ofNat 64 40
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.sub_add_cancel _ _).symm) (fun _ h => .inl h) (P' := Pz c)
    ⟨i, t, σ', s, st.data.dmem, hit', hK.keep fun j hj => hkp j (by simp [slotJs] at hj ⊢; omega), hs,
      (hkp 57 (by decide)).trans h57,
      eval_lowBit h58 ((hrep.ctrlOk s hle).imp id fun h => h.resolve_right hnf), by rw [hg34]; exact hrt',
      by rw [hg34]; exact hnew, by rw [hg34]; exact hold, hm.df.trans hit.base.df, hm.kept_ro hA.wf⟩
  refine .done _ (.inr ⟨14, _, hB, ?_⟩)
  show (c.nArgs - (gOf σMirror E 25).toNat) * itW + 1 < (c.nArgs - (E.vars 25).toNat) * itW + 2
  rw [hkp 25 (by decide)]
  exact Nat.lt_succ_self _

end

end ProverX64V3Clmul.Execute.SegRun.Args
