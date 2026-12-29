module

public import ProverX64V3Clmul.Execute.SegRun.Args.Edge
public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmptyDef

/-!
# `Prediction::args` (x86-64): a group of the probe on numbers

- `bit_top`, `bit_eq`: the masks of a group's special bytes and of its bytes equal to one, bit by bit; `eval_z32`: a
  mask's test;
- `cz`, `eval_bucketT`: the bucket of a mask's lowest bit; `first_ctz`: for the special bytes' mask, `firstSpecial`'s;
- `eval_keyAt`, `add_and`: the addresses of a bucket and of a group;
- `probe_ends`: some group of the probe sequence has an `EMPTY` byte;
- `KeyG.keep`, `ProbeG.keep`, `GroupG.keep`; `ProbeG.next`: the next group.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.Fixups (byteV movmskB_getLsbD movmsk_cmpeq_getLsbD movmsk_cmpeq_lt low32_eq_zero ctz_spec
  rep8bv_byte and_mask_mod)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty bucketAt)
open ProverAsm.Model.Segments (foldHash)

@[expose] public section

/-- The lowest bit of a mask. -/
abbrev cz (R : Nat) : Nat := (BitVec.ofNat 32 R).ctz.toNat

end

public section

/-! ## The masks -/

section
variable [Kraken.Labels] {E : Env}

theorem lane2 (a b : Sym) {q : Nat} (hq : q < 16) :
    byteV E [a, b] q = ((if q / 8 = 0 then a else b).eval E).toNat / 2 ^ (8 * (q % 8)) % 256 := by
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [byteV, vlaneAt, h]

omit [Kraken.Labels] in
theorem testBit7 {x : Nat} (hx : x < 256) : x.testBit 7 = decide (128 ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  omega

/-- **The special bytes' mask.** -/
theorem bit_top {ls : List Sym} {f : Nat → UInt8} (h : ∀ q < 16, byteV E ls q = (f q).toNat) (q : Nat) :
    ((movmskB 16 ls).eval E).toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (f q).toNat)) := by
  rw [← BitVec.getLsbD, movmskB_getLsbD (by decide)]
  by_cases hq : q < 16
  · rw [h q hq, testBit7 (UInt8.toNat_lt _)]
  · simp [hq]

theorem top_lt (ls : List Sym) : ((movmskB 16 ls).eval E).toNat < 2 ^ 16 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  rw [← BitVec.getLsbD, movmskB_getLsbD (by decide)]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (by omega)

/-- **The mask of the bytes equal to `y`.** -/
theorem bit_eq {a b : List Sym} {f : Nat → UInt8} {y : UInt8} (ha : ∀ q < 16, byteV E a q = (f q).toNat)
    (hb : ∀ q < 16, byteV E b q = y.toNat) (q : Nat) :
    ((movmskB 16 (cmpeqBLanes 2 a b)).eval E).toNat.testBit q = (decide (q < 16) && decide (f q = y)) := by
  rw [← BitVec.getLsbD, movmsk_cmpeq_getLsbD]
  by_cases hq : q < 16
  · rw [ha q hq, hb q hq]
    simp only [UInt8.toNat_inj]
  · simp [hq]

theorem eval_z32 {s : Sym} (hs : (s.eval E).toNat < 2 ^ 16) : (z32 s).eval E = decide ((s.eval E).toNat = 0) := by
  simp only [z32, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (s.eval E))) = low .W32 (s.eval E) by simp [low, ext],
    show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, low32_eq_zero hs]

/-! ## Addresses -/

theorem eval_cz (s : Sym) : (Sym.un .ctz .W32 s).eval E = BitVec.ofNat 64 (cz (s.eval E).toNat) := by
  have hlow : low .W32 (s.eval E) = BitVec.ofNat 32 (s.eval E).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Sym.eval, UnOp.apply, hlow]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))).symm

omit [Kraken.Labels] in
theorem and_ofNat {x m : BitVec 64} {mask P : Nat} (hm : m = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64)
    (hP : x.toNat &&& mask = P) : x &&& m = BitVec.ofNat 64 P := by
  apply BitVec.eq_of_toNat_eq
  have : P < 2 ^ 64 := hP ▸ Nat.lt_of_le_of_lt Nat.and_le_right hlt
  rw [hm, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt this, hP]

/-- **The bucket of the mask's lowest bit.** -/
theorem eval_bucketT {p b : Sym} {pos mask : Nat} (hp : p.eval E = BitVec.ofNat 64 pos)
    (hm : E.vars 35 = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64) :
    (bucketT p b).eval E = BitVec.ofNat 64 ((pos + cz (b.eval E).toNat) &&& mask) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (p.eval E) ((Sym.un .ctz .W32 b).eval E)) (E.vars 35) = _
  rw [hp, eval_cz]
  simp only [BinOp.apply, low_W64, ext_W64]
  refine and_ofNat hm hlt ?_
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod hlt]

omit [Kraken.Labels] in
theorem bucket_alg (ctrl : BitVec 64) (I : Nat) :
    ctrl + (-BitVec.ofNat 64 I + -BitVec.ofNat 64 I * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 - BitVec.ofNat 64 40 =
      bucketAt ctrl 40 I := by
  unfold ProverAsm.Runtime.HashTable.bucketAt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The address of the bucket's key.** -/
theorem eval_keyAt {p b : Sym} {I : Nat} (h : (bucketT p b).eval E = BitVec.ofNat 64 I) :
    (keyAt p b).eval E = bucketAt (E.vars 34) 40 I := by
  show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (E.vars 34) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
    (UnOp.apply .neg .W64 ((bucketT p b).eval E)) (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 ((bucketT p b).eval E))
      (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 40) = _
  rw [h]
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  exact bucket_alg _ _

theorem key_alias (p b : Sym) : (keyAt p b).eval E + BitVec.ofInt 64 40 =
    (Sym.bin .add .W64 (.var 34) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (bucketT p b))
      (.bin .mul .W64 (.un .neg .W64 (bucketT p b)) (.lit 4))) (.lit 8))).eval E := by
  show BinOp.apply .sub .W64 _ (BitVec.ofNat 64 40) + BitVec.ofNat 64 40 = _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.sub_add_cancel _ _

theorem eval_groupAt {p : Sym} {P mask : Nat} (hm : E.vars 35 = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64)
    (hP : (p.eval E).toNat &&& mask = P) : (groupAt p).eval E = E.vars 34 + BitVec.ofNat 64 P := by
  show BinOp.apply .add .W64 (E.vars 34) (BinOp.apply .and .W64 (p.eval E) (E.vars 35)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [and_ofNat hm hlt hP]

theorem eval_ctrlAt {s : Sym} {n : Nat} (h : s.eval E = BitVec.ofNat 64 n) :
    (ctrlAt s).eval E = E.vars 34 + BitVec.ofNat 64 n := by
  show BinOp.apply .add .W64 (E.vars 34) (s.eval E) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A window's base at a cut. -/
theorem win_base [Host] {k : Nat} {c : Call} {B : Cut2} {mB : List (Nat × Nat)} (hrs : B.rs = baseRs ++ mB)
    {g : Nat → BitVec 64} (hb : BaseG c g) {d : MachineData} {r : Nat} {p : Nat × Nat} (h : mB[r]? = some p) :
    (B.envAt k g d).base (7 + r) = g p.1 :=
  Env.base_eq (n := p.2) (by
    show (B.regions g)[7 + r]? = _
    rw [regions_tail hrs hb (by omega), Nat.add_sub_cancel_left, List.getElem?_map, h]
    rfl)

end

/-! ## The probe's model -/

section
variable {K V : Type} {t : RawTable K V} {pos R : Nat}

/-- **The first special byte** is the mask's lowest bit. -/
theorem first_ctz (hb : ∀ q, R.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (hlt : R < 2 ^ 16) :
    (R = 0 → t.firstSpecial pos = none) ∧ (R ≠ 0 → t.firstSpecial pos = some (cz R) ∧ cz R < 16) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · unfold RawTable.firstSpecial
    refine List.find?_eq_none.mpr fun j hj ↦ ?_
    have h1 := hb j
    rw [h0, Nat.zero_testBit, decide_eq_true (List.mem_range.mp hj), Bool.true_and] at h1
    rw [← h1]
    decide
  · obtain ⟨h1, h2, h3⟩ := ctz_spec hlt h0
    refine ⟨?_, h3⟩
    unfold RawTable.firstSpecial
    refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr h3, fun j hj ↦ ?_⟩
    · rw [hb, Bool.and_eq_true] at h1
      exact h1.2
    · have h4 := h2 j hj
      rw [hb, decide_eq_true (Nat.lt_trans hj h3), Bool.true_and] at h4
      rw [h4]
      rfl

/-- **The probe ends**: some group of the sequence, before `mask + 1`, has an `EMPTY` byte. -/
theorem probe_ends [DecidableEq K] {hash : K → Nat} {mp : K → Option V} (hr : t.Rep hash mp) (h : Nat) :
    ∃ n < t.mask + 1, ∃ j < 16, t.ctrl (t.probeAt h n + j) = ctrlEmpty := by
  have hs := hr.shape
  obtain ⟨e, he, hee⟩ := ProverX64V3Clmul.Execute.WalkMem.Spread.rep_exists_empty hr
  obtain ⟨b, hb⟩ := hr.pow2
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨n, hn, j, hj, hnj⟩ := RawTable.probeAt_covers hb h16 h he
    refine ⟨n, by have := Nat.div_le_self (t.mask + 1) 16; omega, j, hj, ?_⟩
    rw [hs.ctrl_group h16 (RawTable.probeAt_le t h n) hj, hnj, hee]
  · have hp := RawTable.probeAt_le t h 0
    refine ⟨0, by omega, t.mask + 1 - t.probeAt h 0, by omega, ?_⟩
    rw [show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega, hs.ctrl_pad (by omega)]

end

/-! ## The facts across an edge -/

section
variable {c : Call} {g g' : Nat → BitVec 64} {i n : Nat} {t : RawTable Nat ProverAsm.Model.Execute.Cell}

theorem KeyG.keep (h : KeyG c g i) (hg : ∀ j ∈ [40, 41, 42, 43, 44, 45, 46, 62], g' j = g j) : KeyG c g' i :=
  ⟨(hg 40 (by decide)).trans h.key, (hg 41 (by decide)).trans h.hash, (hg 42 (by decide)).trans h.c0,
    (hg 43 (by decide)).trans h.c1, (hg 44 (by decide)).trans h.c2, (hg 45 (by decide)).trans h.count,
    (hg 46 (by decide)).trans h.state, (hg 62 (by decide)).trans h.h2⟩

theorem ProbeG.keep (h : ProbeG c g i t n) (hg : ∀ j ∈ [47, 48, 49, 50], g' j = g j) : ProbeG c g' i t n :=
  ⟨by rw [hg 47 (by decide)]; exact h.pos, (hg 48 (by decide)).trans h.stride, h.nlt, h.noEmpty, by
    rw [hg 49 (by decide), hg 50 (by decide)]; exact h.slot⟩

theorem GroupG.keep (h : GroupG c g i t n) (hg : ∀ j ∈ [52, 53, 54], g' j = g j) : GroupG c g' i t n :=
  ⟨(hg 54 (by decide)).trans h.pos, fun j hj ↦ by
    rw [hg (52 + j / 8) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    exact h.bytes j hj⟩

/-- **The next group**: the group `n` without an `EMPTY` byte, the insert slot as `hs` says. -/
theorem ProbeG.next (h : ProbeG c g i t n) {mp : Nat → Option ProverAsm.Model.Execute.Cell} (hr : t.Rep foldHash mp)
    (hlt : 40 * (t.mask + 1) < 2 ^ 64)
    (hE : ∀ j < 16, t.ctrl (t.probeAt (hashN c i) n + j) ≠ ctrlEmpty)
    (h47 : g' 47 = BitVec.ofNat 64 16 + (g 48 + BitVec.ofNat 64 (t.probeAt (hashN c i) n)))
    (h48 : g' 48 = BitVec.ofNat 64 16 + g 48)
    (hs : (g' 49 = 0#64 ∧ ∀ n' < n + 1, t.firstSpecial (t.probeAt (hashN c i) n') = none) ∨
      (g' 49 = 1#64 ∧ ∃ n1 < n + 1, ∃ j1, t.firstSpecial (t.probeAt (hashN c i) n1) = some j1 ∧
        g' 50 = BitVec.ofNat 64 ((t.probeAt (hashN c i) n1 + j1) &&& t.mask) ∧
        ∀ n' < n1, t.firstSpecial (t.probeAt (hashN c i) n') = none)) : ProbeG c g' i t (n + 1) := by
  have hE' : ∀ n' < n + 1, ∀ j < 16, t.ctrl (t.probeAt (hashN c i) n' + j) ≠ ctrlEmpty := fun n' hn' ↦ by
    rcases Nat.lt_or_ge n' n with h1 | h1
    · exact h.noEmpty n' h1
    · rw [show n' = n by omega]; exact hE
  refine ⟨?_, ?_, ?_, hE', hs⟩
  · rw [h47, h.stride, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod (by omega)]
    show _ = (t.probeAt (hashN c i) n + 16 * n + 16) &&& t.mask
    congr 1
    omega
  · rw [h48, h.stride, ← BitVec.ofNat_add]
    congr 1
    omega
  · obtain ⟨n0, hn0, j, hj, he⟩ := probe_ends hr (hashN c i)
    rcases Nat.lt_or_ge n n0 with h1 | h1
    · omega
    · exact absurd he (hE' n0 (by omega) j hj)

variable [Kraken.Labels] {E : Env}

/-- The group's bytes in XMM2. -/
theorem GroupG.byte (h : GroupG c g i t n) (h52 : E.vars 52 = g 52) (h53 : E.vars 53 = g 53) :
    ∀ q < 16, byteV E [.var 52, .var 53] q = (t.ctrl (t.probeAt (hashN c i) n + q)).toNat := fun q hq ↦ by
  rw [lane2 _ _ hq, ← h.bytes q hq]
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h0 | h0
  · simp only [h0, ↓reduceIte, Sym.eval, h52, Nat.add_zero]
  · simp only [h0, Nat.one_ne_zero, ↓reduceIte, Sym.eval, h53]

/-- XMM1's bytes are the key's `h2`. -/
theorem KeyG.byte (h : KeyG c g i) (h62 : E.vars 62 = g 62) :
    ∀ q < 16, byteV E [.var 62, .var 62] q = (HashTable.h2 (hashN c i)).toNat := fun q hq ↦ by
  rw [lane2 _ _ hq]
  simp only [ite_self, Sym.eval, h62, h.h2]
  rw [rep8bv_byte _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)

theorem ones_byte : ∀ q < 16, byteV E [.lit 18446744073709551615, .lit 18446744073709551615] q = ctrlEmpty.toNat := by
  intro q hq
  rw [lane2 _ _ hq]
  simp only [ite_self, Sym.eval]
  have : q % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize q % 8 = r at this
  interval_cases r <;> decide

end

end

end ProverX64V3Clmul.Execute.SegRun.Args
