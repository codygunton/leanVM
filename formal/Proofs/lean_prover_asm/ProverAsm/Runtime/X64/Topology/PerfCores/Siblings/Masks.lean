module

public import ProverX64V3Clmul.Pool.Fixups.Probe
public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashLoop
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Walks

/-!
# The insert into the set: the groups' masks, and the table

A group's 16 bytes are the two words that a vector register or the frame holds (`Grp`). Of the mask of the bytes that
are the key's, only this counts: each of its bits is a full bucket (`Cand`). A group with an `EMPTY` byte ends the
probe, and there is one (`probe_empty`). `SlotOk` is what the code knows of the bucket it found on the way, and
`SetOk.put` the table with one more string.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet.Rehash (Specials GrpAt testBit7 andZero32 small_of)
open ProverX64V3Clmul.Pool.Fixups (byteV movmskB_getLsbD movmsk_cmpeq_getLsbD movmsk_cmpeq_lt subOne andLowOf zBOf
  clrLowOf eval_zBOf eval_clrLowOf testBit_and_sub_one toNat_ofNat_toNat)
open ProverX64V3Clmul.Shim.Drop.Hints (byteV_reg ctz32_lo)

@[expose] public section

/-- **The words `x` and `y` are the 16 bytes `f`.** -/
def Grp (x y : BitVec 64) (f : Nat → UInt8) : Prop :=
  ∀ q < 16, (if q < 8 then x else y).toNat / 2 ^ (8 * (q % 8)) % 256 = (f q).toNat

/-- **The bits left of a group's mask**: there is one, and each stands for a byte with `P`. -/
def Cand (P : Nat → Prop) (x : BitVec 64) : Prop :=
  1 ≤ x.toNat ∧ x.toNat < 2 ^ 16 ∧ ∀ j < 16, x.toNat.testBit j = true → P j

/-- **A bucket for a new string**: not full, or one that the trailing bytes of a small table gave. -/
def SlotOk (t : SetTab) (s : Nat) : Prop := s ≤ t.mask ∧ (t.Full s → t.mask + 1 < 16)

/-- The low byte `b` in each byte of a word. -/
def repV (b : BitVec 8) : BitVec 64 :=
  let t := b.setWidth 64
  let u := t ||| t <<< 8
  let v := u ||| u <<< 16
  v ||| v <<< 32

/-- The key's byte in each byte of a lane, as `vpbroadcastb` leaves it. -/
def tagS : Sym := rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 (.reg .r15) (.lit 57))))

/-- A lane of ones. -/
abbrev ones : Sym := .lit 18446744073709551615

end

public section

/-! ## The bytes of two words -/

section
variable [Kraken.Labels] {env : Env} {a b c d : Sym} {f g : Nat → UInt8} {x : BitVec 64}

theorem byteV_two (h : Grp (a.eval env) (b.eval env) f) {q : Nat} (hq : q < 16) :
    byteV env [a, b] q = (f q).toNat := by
  rw [← h q hq]
  unfold byteV
  by_cases h8 : q < 8
  · rw [show q / 8 = 0 by omega, ite_eq_left h8]
    rfl
  · rw [show q / 8 = 1 by omega, ite_eq_right h8]
    rfl

theorem grp_reg {r : Nat} (hg : GrpAt env r f) : Grp ((Sym.load r 0 8).eval env) ((Sym.load r 8 8).eval env) f :=
  fun q hq ↦ by
    have h := byteV_reg (env := env) r hq
    rw [hg q hq, Option.getD_some] at h
    rw [← h]
    unfold byteV
    by_cases h8 : q < 8
    · rw [show q / 8 = 0 by omega, ite_eq_left h8]
      rfl
    · rw [show q / 8 = 1 by omega, ite_eq_right h8]
      rfl

theorem grp_ones : Grp (ones.eval env) (ones.eval env) fun _ ↦ ctrlEmpty := by
  show ∀ q < 16, (if q < 8 then BitVec.ofNat 64 18446744073709551615 else BitVec.ofNat 64 18446744073709551615).toNat /
    2 ^ (8 * (q % 8)) % 256 = ctrlEmpty.toNat
  decide +kernel

omit [Kraken.Labels] in
theorem repV_byte : ∀ (b : BitVec 8) (q : Fin 8), (repV b).toNat / 2 ^ (8 * q.val) % 256 = b.toNat := by
  decide +kernel

omit [Kraken.Labels] in
theorem grp_rep (b : BitVec 8) : Grp (repV b) (repV b) fun _ ↦ UInt8.ofBitVec b := fun q _ ↦ by
  rw [ite_self]
  exact repV_byte b ⟨q % 8, Nat.mod_lt _ (by decide)⟩

/-- **The key's byte is a full one**, in each byte of the lane. -/
theorem tag_grp : ∃ y : UInt8, y.toNat < 0x80 ∧ Grp (tagS.eval env) (tagS.eval env) fun _ ↦ y := by
  have hs : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide +kernel
  have e : tagS.eval env = repV (low .W8 ((Sym.un .trunc .W32 (.bin .shr .W64 (.reg .r15) (.lit 57))).eval env)) := by
    simp only [tagS, rep8, eval_mkBin, eval_mkUn, BinOp.apply, low_W64, ext_W64]
    simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hs 8 (by decide), hs 16 (by decide),
      hs 32 (by decide)]
    rfl
  refine ⟨_, ?_, by rw [e]; exact grp_rep _⟩
  have h : ((Sym.un .trunc .W32 (.bin .shr .W64 (.reg .r15) (.lit 57))).eval env).toNat < 0x80 := by
    simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hs 57 (by decide)]
    rw [toNat_ext, toNat_low]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    show (env.regs .r15 >>> 57).toNat < _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (env.regs .r15).isLt
    omega
  show (low .W8 _).toNat < _
  rw [toNat_low]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## The masks -/

/-- A comparison's mask. -/
theorem eq_bit (hf : Grp (a.eval env) (b.eval env) f) (hg : Grp (c.eval env) (d.eval env) g) {j : Nat} (hj : j < 16) :
    ((movmskB 16 (cmpeqBLanes 2 [a, b] [c, d])).eval env).toNat.testBit j = decide (f j = g j) := by
  rw [BitVec.testBit_toNat, movmsk_cmpeq_getLsbD, decide_eq_true hj, Bool.true_and, byteV_two hf hj, byteV_two hg hj]
  exact decide_eq_decide.mpr UInt8.toNat_inj

/-- The mask of the bytes that are not full. -/
theorem special_bits (hf : Grp (a.eval env) (b.eval env) f) : Specials f ((movmskB 16 [a, b]).eval env) := by
  have h : ∀ j, ((movmskB 16 [a, b]).eval env).toNat.testBit j =
      (decide (j < 16) && decide (0x80 ≤ (f j).toNat)) := fun j ↦ by
    rw [BitVec.testBit_toNat, movmskB_getLsbD (by decide)]
    by_cases hj : j < 16
    · rw [byteV_two hf hj, testBit7]
    · simp only [hj, decide_false, Bool.false_and]
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [h, decide_eq_false (by omega), Bool.false_and]
  · rw [h, decide_eq_true hj, Bool.true_and]

/-- `testl` of a mask with itself. -/
theorem mask_zero {s : Sym} (h : (s.eval env).toNat < 2 ^ 16) :
    (SBool.cmp .eq .W32 (.bin .and .W32 s s) (.lit 0)).eval env = decide ((s.eval env).toNat = 0) :=
  andZero32 (Nat.lt_trans h (by decide))

/-- **No byte of the group is `EMPTY`.** -/
theorem no_empty (hf : Grp (a.eval env) (b.eval env) f)
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (movmskB 16 (cmpeqBLanes 2 [a, b] [ones, ones]))
      (movmskB 16 (cmpeqBLanes 2 [a, b] [ones, ones]))) (.lit 0)).eval env = true) : ∀ j < 16, f j ≠ ctrlEmpty :=
  fun j hj he ↦ by
    have h0 := of_decide_eq_true ((mask_zero (movmsk_cmpeq_lt _ _)).symm.trans h)
    have h1 := eq_bit hf grp_ones hj
    rw [h0, Nat.zero_testBit, he, decide_eq_true rfl] at h1
    exact absurd h1 (by decide)

/-- **The bytes that are the key's**: full ones. -/
theorem cand_of {y : UInt8} (hy : y.toNat < 0x80) (hf : Grp (a.eval env) (b.eval env) f)
    (hg : Grp (c.eval env) (d.eval env) fun _ ↦ y)
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (movmskB 16 (cmpeqBLanes 2 [a, b] [c, d]))
      (movmskB 16 (cmpeqBLanes 2 [a, b] [c, d]))) (.lit 0)).eval env = false) :
    Cand (fun j ↦ (f j).toNat < 0x80) ((movmskB 16 (cmpeqBLanes 2 [a, b] [c, d])).eval env) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr (of_decide_eq_false ((mask_zero (movmsk_cmpeq_lt _ _)).symm.trans h)),
    movmsk_cmpeq_lt _ _, fun j hj hb ↦ ?_⟩
  rw [eq_bit hf hg hj] at hb
  rw [of_decide_eq_true hb]
  exact hy

omit [Kraken.Labels] in
/-- The lowest bit. -/
theorem Cand.first {P : Nat → Prop} (h : Cand P x) :
    ∃ c, (UnOp.apply .ctz .W32 x).toNat = c ∧ c < 16 ∧ P c := by
  have hm : x.toNat % 2 ^ 16 = x.toNat := Nat.mod_eq_of_lt h.2.1
  obtain ⟨h1, -, h3⟩ := ctz32_lo x (by rw [hm]; exact Nat.one_le_iff_ne_zero.mp h.1)
  rw [hm] at h1
  exact ⟨_, rfl, h3, h.2.2 _ h3 h1⟩

/-- **The lowest bit cleared.** -/
theorem Cand.next {P : Nat → Prop} {r : Reg64} (h : Cand P (env.regs r)) (hz : (zBOf r).eval env = true) :
    Cand P ((clrLowOf r).eval env) ∧ ((clrLowOf r).eval env).toNat < (env.regs r).toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : env.regs r = BitVec.ofNat 64 (env.regs r).toNat := (toNat_ofNat_toNat _).symm
  have hv := eval_clrLowOf hr h1 h2
  rw [eval_zBOf hr h1 h2, Bool.not_eq_true', decide_eq_false_iff_not] at hz
  have hle : (env.regs r).toNat &&& ((env.regs r).toNat - 1) ≤ (env.regs r).toNat - 1 := Nat.and_le_right
  have hn : ((clrLowOf r).eval env).toNat = (env.regs r).toNat &&& ((env.regs r).toNat - 1) := by
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega, fun j hj hb ↦ h3 j hj ?_⟩, by omega⟩
  rw [hn, Nat.testBit_and, Bool.and_eq_true] at hb
  exact hb.1

end

/-! ## The table -/

section
variable {t : SetTab} {pos j s x : Nat} {k : Str} {c : UInt8}

/-- **A probe reaches a group with an `EMPTY` byte.** -/
theorem probe_empty (h : SetOk t) (x : Nat) :
    ∃ N, 16 * N ≤ t.mask ∧ ∃ j < 16, t.ctrl (t.probeAt x N + j) = ctrlEmpty := by
  obtain ⟨b, hb⟩ := h.shape.pow2
  obtain ⟨e, he, hc⟩ := h.exists_empty
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨n, hn, j, hj, hij⟩ := probeAt_covers hb h16 x he
    exact ⟨n, by omega, j, hj, by rw [h.shape.ctrl_group h16 (probeAt_le t x n) hj, hij, hc]⟩
  · have hp := probeAt_le t x 0
    refine ⟨0, Nat.zero_le _, t.mask + 1 - t.probeAt x 0, by omega, ?_⟩
    rw [show t.probeAt x 0 + (t.mask + 1 - t.probeAt x 0) = t.mask + 1 by omega]
    exact h.shape.ctrl_pad (by omega)

/-- A byte of a group that is not full gives a bucket. -/
theorem slot_of (h : SetOk t) (hp : pos ≤ t.mask) (hj : j < 16) (hs : 0x80 ≤ (t.ctrl (pos + j)).toNat) :
    SlotOk t ((pos + j) &&& t.mask) := ⟨Nat.and_le_right, small_of h.shape hp hj hs⟩

/-- A full byte of a group is a full bucket's. -/
theorem full_of (h : SetOk t) (hp : pos ≤ t.mask) (hj : j < 16) (hf : (t.ctrl (pos + j)).toNat < 0x80) :
    t.Full ((pos + j) &&& t.mask) := by
  rw [RawTable.Full, ← h.shape.ctrl_full hp hj hf]
  exact hf

/-- A bucket that is not full is `EMPTY`. -/
theorem empty_of (h : SetOk t) (hs : s ≤ t.mask) (hf : ¬ t.Full s) : t.ctrl s = ctrlEmpty := by
  rcases h.shape.ctrlOk s hs with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (h.noDel s hs)
  · exact absurd h1 hf

/-- A table with room is allocated. -/
theorem mask_pos (h : SetOk t) (hg : 1 ≤ t.growth) : 3 ≤ t.mask := by
  refine h.small.resolve_left fun h0 ↦ ?_
  have h1 := h.growth
  rw [h0, show capOf 0 = 0 from rfl] at h1
  omega

/-- The set with the string `k` in bucket `s`. -/
@[expose] def ins (t : SetTab) (s : Nat) (k : Str) (c : UInt8) : SetTab :=
  { put t s k c with items := t.items + 1, growth := t.growth - 1 }

/-- **One more string.** -/
theorem ins_ok (h : SetOk t) (hs : s ≤ t.mask) (hf : ¬ t.Full s) (hc : c.toNat < 0x80) (hg : 1 ≤ t.growth) :
    SetOk (ins t s k c) where
  shape := let h1 := put_shape (k := k) h.shape hs hc; ⟨h1.pow2, h1.ctrlOk, h1.mirror⟩
  small := h.small
  noDel := put_noDel (k := k) h.shape h.noDel hs hc
  items := by
    have h1 := (put_strs (k := k) h.shape hs hf hc).length_eq
    rw [List.length_cons, ← count_none_length, ← count_none_length, ← h.items] at h1
    exact h1.symm
  growth := by
    have h1 := h.growth
    show t.growth - 1 + (t.items + 1) = capOf t.mask
    omega

theorem ins_strs (h : SetOk t) (hs : s ≤ t.mask) (hf : ¬ t.Full s) (hc : c.toNat < 0x80) :
    (setStrs (ins t s k c)).Perm (k :: setStrs t) := put_strs h.shape hs hf hc

end

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
