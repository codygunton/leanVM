module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.HashStep
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Conds
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# `next` (x86-64): the probe, on the table and on the masks

- `NoKey`: no bucket of a group holds the key. `probe_absent`: a group with an `EMPTY` byte ends the probe of a key that is not there.
  `probe_more`: a group without one is not the last.
- `isZ32_eval`, `hit_bits`, `empty_bits`, `spec_bits`: the masks of a group. `Hits`: a mask of the group's matches.
- `clr_eval`, `last_eval`: a mask without its lowest bit.
- `match_eval`, `bucket_eval`: the lowest match's bucket.
- `bucket_facts`: a full bucket's entry in memory.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty ctrlDeleted bucketAt)
open ProverX64V3Clmul.Pool.Fixups (byteV low32_eq_zero ctz_spec testBit_and_sub_one and_mask_mod)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

@[expose] public section

/-- No bucket of the group at `pos` holds the key `s`. -/
def NoKey (t : RawTable String Nat) (pos : Nat) (s : String) : Prop :=
  ∀ j < 16, t.Full ((pos + j) &&& t.mask) → t.key ((pos + j) &&& t.mask) ≠ s

/-- **`R` is a mask of matches of the group at `pos`**: its bits are bytes `h2`, and the matches that it has not are other keys'. -/
structure Hits (t : RawTable String Nat) (pos : Nat) (s : String) (R : Nat) : Prop where
  lt : R < 2 ^ 16
  sub : ∀ b, R.testBit b → b < 16 ∧ t.ctrl (pos + b) = h2 (strFoldHash s)
  done : ∀ b < 16, t.ctrl (pos + b) = h2 (strFoldHash s) → ¬ R.testBit b → t.key ((pos + b) &&& t.mask) ≠ s

end

public section

/-! ## The table -/

section
variable {t : RawTable String Nat} {names : List (String × Nat)} {s : String} {pos : Nat}

theorem h2_full (s : String) : (h2 (strFoldHash s)).toNat < 0x80 := HashTable.RawTable.h2_lt (foldStep_lt _ _)

/-- The matches all gone, the group does not hold the key. -/
theorem noKey_of {tm : String → Option Nat} (hr : t.Rep strFoldHash tm) (hpos : pos ≤ t.mask)
    (hd : ∀ b < 16, t.ctrl (pos + b) = h2 (strFoldHash s) → t.key ((pos + b) &&& t.mask) ≠ s) : NoKey t pos s := by
  intro j hj hf hk
  obtain ⟨j', hj', e1, e2⟩ := hr.shape.byte_of_bucket hpos hj
  refine hd j' hj' ?_ (e1 ▸ hk)
  rw [e2, hr.h2Ok _ Nat.and_le_right hf, hk]

theorem Hits.noKey {tm : String → Option Nat} (h : Hits t pos s 0) (hr : t.Rep strFoldHash tm) (hpos : pos ≤ t.mask) : NoKey t pos s :=
  noKey_of hr hpos fun b hb hc ↦ h.done b hb hc (by simp)

/-- **The mask's lowest match**: a full bucket. -/
theorem Hits.low {tm : String → Option Nat} {R : Nat} (h : Hits t pos s R) (hr : t.Rep strFoldHash tm) (hpos : pos ≤ t.mask)
    (h0 : R ≠ 0) : lowB R < 16 ∧ (pos + lowB R) &&& t.mask ≤ t.mask ∧ t.Full ((pos + lowB R) &&& t.mask) := by
  obtain ⟨h1, -, h3⟩ := ctz_spec h.lt h0
  have hc : t.ctrl (pos + lowB R) = h2 (strFoldHash s) := (h.sub _ h1).2
  refine ⟨h3, Nat.and_le_right, ?_⟩
  unfold RawTable.Full
  rw [← hr.shape.ctrl_full (j := lowB R) hpos h3 (by rw [hc]; exact h2_full s), hc]
  exact h2_full s

/-- The lowest match is another key's: the mask without it. -/
theorem Hits.next {R : Nat} (h : Hits t pos s R) (h0 : R ≠ 0) (hk : t.key ((pos + lowB R) &&& t.mask) ≠ s) :
    Hits t pos s (R &&& (R - 1)) := by
  obtain ⟨h1, h2', h3⟩ := ctz_spec h.lt h0
  have hb := testBit_and_sub_one h1 h2'
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left h.lt, fun b hb' ↦ ?_, fun b hb' hc hn ↦ ?_⟩
  · rw [hb, Bool.and_eq_true] at hb'
    exact h.sub b hb'.1
  · by_cases hbl : b = lowB R
    · rw [hbl]; exact hk
    · refine h.done b hb' hc fun h' ↦ hn ?_
      rw [hb, h', Bool.true_and]
      exact decide_eq_true hbl

/-- **The probe ends** at a group with an `EMPTY` byte: the key is not in the table. -/
theorem probe_absent {n : Nat} (hr : t.Rep strFoldHash (nameMap names))
    (hbefore : ∀ n' < n, NoKey t (t.probeAt (strFoldHash s) n') s) (hhere : NoKey t (t.probeAt (strFoldHash s) n) s)
    (hE : ∃ j < 16, t.ctrl (t.probeAt (strFoldHash s) n + j) = ctrlEmpty) : nameMap names s = none := by
  rcases hm : nameMap names s with _ | v
  · rfl
  · obtain ⟨n1, -, j, hj, hf, hk, hn⟩ := hr.reach s v hm
    rcases Nat.lt_trichotomy n1 n with h | rfl | h
    · exact absurd hk (hbefore n1 h j hj hf)
    · exact absurd hk (hhere j hj hf)
    · obtain ⟨j', hj', he⟩ := hE
      exact absurd he (hn n h j' hj')

/-- A table with no `DELETED` byte has an `EMPTY` one in a group of each probe. -/
theorem exists_empty {tm : String → Option Nat} (hr : t.Rep strFoldHash tm) (hd : NoDeleted t) (h : Nat) :
    ∃ m < t.mask + 1, ∃ j < 16, t.ctrl (t.probeAt h m + j) = ctrlEmpty := by
  obtain ⟨e, he, hne⟩ := hr.exists_not_full
  have hec : t.ctrl e = ctrlEmpty := by
    rcases hr.ctrlOk e he with h | h | h
    · exact h
    · have hd : ((List.range (t.mask + 1)).filter fun i ↦ t.ctrl i == ctrlDeleted).length = 0 := hd
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hd
      exact absurd (by rw [h]; exact beq_self_eq_true _) (hd e (List.mem_range.mpr (by omega)))
    · exact absurd h hne
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨b, hb⟩ := hr.pow2
    obtain ⟨m, hm, j, hj, hij⟩ := HashTable.RawTable.probeAt_covers hb h16 h he
    refine ⟨m, Nat.lt_of_lt_of_le hm (Nat.div_le_self _ _), j, hj, ?_⟩
    rw [hr.shape.ctrl_group h16 (t.probeAt_le h m) hj, hij, hec]
  · have h0 := t.probeAt_le h 0
    refine ⟨0, Nat.succ_pos _, t.mask + 1 - t.probeAt h 0, by omega, ?_⟩
    rw [show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega]
    exact hr.shape.ctrl_pad (by omega)

/-- **A group with no `EMPTY` byte is not the probe's last.** -/
theorem probe_more {tm : String → Option Nat} {n : Nat} (hr : t.Rep strFoldHash tm) (hd : NoDeleted t) {h : Nat}
    (hE : ∀ n' < n + 1, ∀ j < 16, t.ctrl (t.probeAt h n' + j) ≠ ctrlEmpty) : n + 1 < t.mask + 1 := by
  obtain ⟨m, hm, j, hj, he⟩ := exists_empty hr hd h
  refine Classical.byContradiction fun hn ↦ hE m (by omega) j hj he

/-- The next group's position. -/
theorem pos_next {n : Nat} {h : Nat} (hlt : t.mask < 2 ^ 64) :
    (BitVec.ofNat 64 16 + (BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 (t.probeAt h n))).toNat &&& t.mask = t.probeAt h (n + 1) := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod hlt]
  show _ = (t.probeAt h n + 16 * n + 16) &&& t.mask
  congr 1
  omega

end

/-! ## The masks -/

section
variable [Kraken.Labels] {E : Env}

theorem isZ32_eval {m : Sym} (h : (m.eval E).toNat < 2 ^ 16) : (isZ32 m).eval E = decide ((m.eval E).toNat = 0) := by
  simp only [isZ32, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (m.eval E))) = low .W32 (m.eval E) by simp [low, ext],
    show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero h]

/-- A group's bytes loaded. -/
theorem byteV_grp {r q : Nat} (hq : q < 16) : byteV E [.load r 0 8, .load r 8 8] q =
    ((E.mem0.get? (E.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt [Sym.load r 0 8, .load r 8 8] (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
  have hb := byteOf_load (env := E) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8) (Nat.mod_lt _ (by decide)) (Nat.le_refl 8)
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

theorem byteV_two {a b : Sym} {q : Nat} (hq : q < 16) :
    byteV E [a, b] q = ((if q < 8 then a else b).eval E).toNat / 2 ^ (8 * (q % 8)) % 256 := by
  unfold byteV
  rcases (by omega : q / 8 = 0 ∧ q < 8 ∨ q / 8 = 1 ∧ ¬ q < 8) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', vlaneAt]

theorem byteV_rep {q : Nat} {x : UInt8} (hq : q < 16) (h : E.vars 47 = rep8bv (BitVec.ofNat 8 x.toNat)) :
    byteV E [.var 47, .var 47] q = x.toNat := by
  rw [byteV_two hq, ite_self]
  show (E.vars 47).toNat / _ % _ = _
  rw [h, ProverX64V3Clmul.Pool.Fixups.rep8bv_byte _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem byteV_ones {q : Nat} (hq : q < 16) : byteV E [.lit 18446744073709551615, .lit 18446744073709551615] q = 255 := by
  rw [byteV_two hq, ite_self]
  have h : ∀ r < 8, (BitVec.ofNat 64 18446744073709551615).toNat / 2 ^ (8 * r) % 256 = 255 := by decide
  exact h _ (Nat.mod_lt _ (by decide))

/-- **The matches of a group** whose bytes are the table's. -/
theorem hit_bits {t : RawTable String Nat} {pos : Nat} {s : String} {g0 g1 : Sym}
    (hb : ∀ q < 16, byteV E [g0, g1] q = (t.ctrl (pos + q)).toNat)
    (h47 : E.vars 47 = rep8bv (BitVec.ofNat 8 (h2 (strFoldHash s)).toNat)) : Hits t pos s ((hitT g0 g1).eval E).toNat := by
  have hbit : ∀ q, ((hitT g0 g1).eval E).toNat.testBit q = (decide (q < 16) && decide (t.ctrl (pos + q) = h2 (strFoldHash s))) := by
    intro q
    rw [← BitVec.getLsbD, hitT, ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_getLsbD]
    by_cases hq : q < 16
    · rw [hb q hq, byteV_rep hq h47]
      simp only [hq, decide_true, Bool.true_and]
      exact decide_eq_decide.mpr UInt8.toNat_inj
    · simp [hq]
  refine ⟨ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_lt _ _, fun b h ↦ ?_, fun b hb hc hn ↦ absurd ?_ hn⟩
  · rw [hbit, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact h
  · rw [hbit]
    simp [hb, hc]

/-- **The `EMPTY` bytes of a group**: none, or one. -/
theorem empty_bits {t : RawTable String Nat} {pos : Nat} {g0 g1 : Sym} (hb : ∀ q < 16, byteV E [g0, g1] q = (t.ctrl (pos + q)).toNat) :
    (isZ32 (emptyT g0 g1)).eval E = true ↔ ∀ q < 16, t.ctrl (pos + q) ≠ ctrlEmpty := by
  rw [isZ32_eval (m := emptyT g0 g1) (ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_lt _ _), decide_eq_true_eq]
  have hbit : ∀ q, ((emptyT g0 g1).eval E).toNat.testBit q = (decide (q < 16) && decide (t.ctrl (pos + q) = ctrlEmpty)) := by
    intro q
    rw [← BitVec.getLsbD, emptyT, ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_getLsbD]
    by_cases hq : q < 16
    · rw [hb q hq, byteV_ones hq]
      simp only [hq, decide_true, Bool.true_and]
      exact decide_eq_decide.mpr ⟨fun h ↦ UInt8.toNat_inj.mp h, fun h ↦ by rw [h]; rfl⟩
    · simp [hq]
  refine ⟨fun h q hq he ↦ ?_, fun h ↦ Nat.eq_of_testBit_eq fun q ↦ ?_⟩
  · have := hbit q
    rw [h, Nat.zero_testBit] at this
    simp [hq, he] at this
  · rw [hbit, Nat.zero_testBit]
    by_cases hq : q < 16
    · simp [hq, h q hq]
    · simp [hq]

/-- **The special bytes of a group.** -/
theorem spec_bits {t : RawTable String Nat} {pos : Nat} {g0 g1 : Sym} (hb : ∀ q < 16, byteV E [g0, g1] q = (t.ctrl (pos + q)).toNat) :
    ((specT g0 g1).eval E).toNat < 2 ^ 16 ∧ ∀ q, ((specT g0 g1).eval E).toNat.testBit q =
      (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)) := by
  have hbit : ∀ q, ((specT g0 g1).eval E).toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)) := by
    intro q
    rw [← BitVec.getLsbD, specT, ProverX64V3Clmul.Pool.Fixups.movmskB_getLsbD (by decide)]
    by_cases hq : q < 16
    · rw [hb q hq]
      congr 1
      have h : ∀ n < 256, Nat.testBit n 7 = decide (0x80 ≤ n) := by decide +kernel
      exact h _ (UInt8.toNat_lt _)
    · simp [hq]
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_, hbit⟩
  rw [hbit]
  simp [show ¬ i < 16 by omega]

/-! ## A mask without its lowest bit -/

theorem dec_eval {R : Nat} (h44 : E.vars 44 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    (Sym.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))).eval E = BitVec.ofNat 64 (R - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hadd : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, h44, hadd, Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

omit [Kraken.Labels] in
theorem and16_eval {R : Nat} (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    BinOp.apply .and .W16 (BitVec.ofNat 64 (R - 1)) (BitVec.ofNat 64 R) = BitVec.ofNat 64 (R &&& (R - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, Width.bits]
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  rw [Nat.mod_eq_of_lt (show R < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show R - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show R - 1 < 2 ^ 16 by omega), Nat.mod_eq_of_lt hR, Nat.and_comm, Nat.mod_eq_of_lt (by omega)]

theorem last_eval {R : Nat} (h44 : E.vars 44 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    lastS.eval E = decide (R &&& (R - 1) = 0) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  show CmpOp.apply .eq .W16 (BinOp.apply .and .W16 ((Sym.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))).eval E)
    (E.vars 44)) (BitVec.ofNat 64 0) = _
  rw [dec_eval h44 h1 hR, h44, and16_eval h1 hR]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem clr_eval {R : Nat} (h44 : E.vars 44 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    nextHitT.eval E = BitVec.ofNat 64 (R &&& (R - 1)) := by
  have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
  show BinOp.apply .merge .W16 ((Sym.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))).eval E)
    (BinOp.apply .and .W16 ((Sym.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))).eval E) (E.vars 44)) = _
  rw [dec_eval h44 h1 hR, h44, and16_eval h1 hR]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply]
  rw [ProverX64V3Clmul.Pool.Fixups.replaceLow_toNat (by simp only [BitVec.toNat_ofNat]; omega), toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-! ## The lowest match's bucket -/

theorem match_eval {p m : Sym} {pos R mask : Nat} (hp : p.eval E = BitVec.ofNat 64 pos) (hm : m.eval E = BitVec.ofNat 64 R)
    (h39 : E.vars 39 = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64) :
    (matchOf p m).eval E = BitVec.ofNat 64 ((pos + lowB R) &&& mask) := by
  have hlow : low .W32 (BitVec.ofNat 64 R) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [matchOf, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hp, hm, h39, hlow]
  rw [and_mask_eq hlt, BitVec.toNat_add, BitVec.toNat_ofNat, toNat_ext]
  unfold lowB
  rw [Nat.mod_add_mod, and_mask_mod hlt]

omit [Kraken.Labels] in
theorem neg24 (x : BitVec 64) : (-x + -x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = 0 - 24#64 * x := by
  grind

/-- **A bucket's end and start.** -/
theorem bucket_eval {i : Sym} {I : Nat} {ctrl : BitVec 64} (hi : i.eval E = BitVec.ofNat 64 I) (h38 : E.vars 38 = ctrl) :
    (bucketEndOf i).eval E = bucketAt ctrl 24 I + 24#64 ∧ (bucketOf i).eval E = bucketAt ctrl 24 I := by
  have h1 : (bucketEndOf i).eval E = bucketAt ctrl 24 I + 24#64 := by
    simp only [bucketEndOf, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hi, h38]
    rw [neg24, show 24#64 * BitVec.ofNat 64 I = BitVec.ofNat 64 (24 * I) by rw [BitVec.ofNat_mul]]
    unfold HashTable.bucketAt
    rw [show 24 * (I + 1) = 24 * I + 24 by omega, BitVec.ofNat_add]
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
    simp [BitVec.sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  show BinOp.apply .add .W64 ((bucketEndOf i).eval E) (BitVec.ofNat 64 18446744073709551592) = _
  rw [h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, show 24#64 + BitVec.ofNat 64 18446744073709551592 = 0#64 from by decide, BitVec.add_zero]

/-! ## A full bucket's entry -/

/-- **A full bucket's entry**: its key's `&str`, the key's bytes among what the function reads, and its value, a `u32`. -/
theorem bucket_facts {c : NC} {cur : List Region} {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64}
    {t : RawTable String Nat} {tm : String → Option Nat} (he : c.Entry) (h : St c cur d hn vn ctrl t tm) {I : Nat} (hI : I ≤ t.mask)
    (hf : t.Full I) : ∃ p : BitVec 64, WordAt d (bucketAt ctrl 24 I) 8 p.toNat ∧
      WordAt d (bucketAt ctrl 24 I + 8#64) 8 (t.key I).utf8ByteSize ∧ WordAt d (bucketAt ctrl 24 I + 16#64) 4 (t.val I) ∧
      BytesAt d p (t.key I).toUTF8.toList ∧ NoWrap p (t.key I).utf8ByteSize ∧ ReadsIn c.R p (t.key I).utf8ByteSize := by
  obtain ⟨⟨⟨p, w1, w2, hb, hn⟩, w3⟩, p', w1', hr⟩ := h.tbl.elems I hI hf
  obtain rfl := word_inj w1 w1'
  exact ⟨p, w1, w2, w3, hb, hn, fun i hi ↦ he.names _ (hr i hi)⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
