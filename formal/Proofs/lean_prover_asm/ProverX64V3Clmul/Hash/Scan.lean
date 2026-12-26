module

public import ProverX64V3Clmul.Hash.Walks
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the scan's and the probe's values

- The flags' tests (`tst16`, `tst64`, `fullS_eval`) and the values the code computes
  (`not32_testBit`, `clear_testBit`, `keyA_eval`, `keyB_eval`, `bkS_eval`).
- The scan of the old table's groups: `Scan.first` (its lowest full bucket left), `Scan.fin` (none
  left in the group), `Scan.next` (the group after), `Scan.adv` (past the lowest), `Scan.all` (no
  entry left).
- `Cp.gap`, `Cp.all`: the new table past buckets that are not full, past the last entry.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

theorem tst16 {x : Sym} : (tst .W16 x).eval env = decide ((x.eval env).toNat % 2 ^ 16 = 0) := by
  show CmpOp.apply .eq .W16 (BinOp.apply .and .W16 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = _
  generalize x.eval env = X
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem tst64 {x : Sym} : (tst .W64 x).eval env = decide ((x.eval env).toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = _
  generalize x.eval env = X
  rw [and64, BitVec.and_self]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp

/-- A conditional's negation. -/
theorem not_cond {b : SBool} {x : Bool} (h : (SBool.not b).eval env = x) : b.eval env = !x := by
  rw [← h]; simp [SBool.eval]

/-- **`cmpb $0, x; jge`**: the byte at region 5 is not full. -/
theorem fullS_eval : fullS.eval env = decide (((env.mem0.get? (env.base 5)).getD 0).toNat < 0x80) := by
  have hl : env.load 5 0 1 = BitVec.ofNat 64 ((env.mem0.get? (env.base 5)).getD 0).toNat := by
    rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 1
    unfold wordOf
    rw [show List.range 1 = [0] from rfl]
    simp
  show (!(low .W8 (BinOp.apply .sub .W8 (env.load 5 0 1) (BitVec.ofNat 64 0))).msb) = _
  rw [hl]
  exact (by decide +kernel : ∀ n < 256, (!(low .W8 (BinOp.apply .sub .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0))).msb) =
    decide (n < 0x80)) _ (UInt8.toNat_lt _)

/-- `not r32`'s low bits. -/
theorem not32_testBit {x : BitVec 64} {q : Nat} (hq : q < 16) :
    (UnOp.apply .not .W32 x).toNat.testBit q = !x.toNat.testBit q := by
  have : (UnOp.apply .not .W32 x) = (~~~(x.setWidth 32)).setWidth 64 := rfl
  rw [this, ← BitVec.getLsbD, BitVec.getLsbD_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_setWidth]
  simp [show q < 32 by omega, show q < 64 by omega, BitVec.getLsbD]

/-- **`blsr r32`**: the lowest set bit cleared. -/
theorem clear_testBit {x : BitVec 64} (h : x.toNat % 2 ^ 16 ≠ 0) {q : Nat} (hq : q < 16) :
    (BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1))).toNat.testBit q =
      (x.toNat.testBit q && decide (q ≠ low1 x)) := by
  obtain ⟨h1, h0, h16⟩ := ctz16 h
  have hx : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..
  have hv : (BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1))).toNat =
      (x.toNat % 2 ^ 32) &&& (x.toNat % 2 ^ 32 - 1) := by
    simp only [BinOp.apply, low, ext, Width.bits]
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, hx, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, hx]
    have hle : (x.toNat % 2 ^ 32) &&& (x.toNat % 2 ^ 32 - 1) ≤ x.toNat % 2 ^ 32 := Nat.and_le_left
    have hs : (2 ^ 32 - ((BitVec.ofNat 64 1).setWidth 32).toNat + x.toNat % 2 ^ 32) % 2 ^ 32 =
        x.toNat % 2 ^ 32 - 1 := by
      rw [show ((BitVec.ofNat 64 1).setWidth 32).toNat = 1 from rfl]; omega
    rw [hs, Nat.mod_eq_of_lt (show x.toNat % 2 ^ 32 - 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.toNat % 2 ^ 32 - 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : ∀ j < 32, (x.toNat % 2 ^ 32).testBit j = x.toNat.testBit j := fun j hj => by
    rw [Nat.testBit_mod_two_pow]; simp [hj]
  rw [hv, ProverX64V3Clmul.Pool.Fixups.testBit_and_sub_one (b := low1 x) (by rw [hb _ (by omega)]; exact h1)
    (fun j hj => by rw [hb _ (by omega)]; exact h0 j hj), hb _ (by omega)]

theorem low_ne {x : BitVec 64} {q : Nat} (hq : q < 16) (h : x.toNat.testBit q = true) :
    x.toNat % 2 ^ 16 ≠ 0 := fun h0 => by
  have h2 := Nat.testBit_mod_two_pow x.toNat 16 q
  rw [h0, Nat.zero_testBit, h] at h2
  simp [hq] at h2

theorem low_zero {x : BitVec 64} (h : ∀ q < 16, x.toNat.testBit q = false) : x.toNat % 2 ^ 16 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < 16
  · simp [h j hj]
  · simp [hj]

theorem bit_zero {x : BitVec 64} (h : x.toNat % 2 ^ 16 = 0) {q : Nat} (hq : q < 16) :
    x.toNat.testBit q = false := by
  have h2 := Nat.testBit_mod_two_pow x.toNat 16 q
  rw [h, Nat.zero_testBit] at h2
  simpa [hq] using h2.symm

theorem toNat_sub_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

/-- The first alias. -/
theorem look_hd {x : Sym} {p : Nat × Int} {l : List (Sym × Nat × Int)} : ((x, p) :: l).lookup x = some p := by
  simp [List.lookup]

/-- An alias past another's. -/
theorem look_tl {x a : Sym} {p q : Nat × Int} {l : List (Sym × Nat × Int)} (h : x ≠ a) (h' : l.lookup x = some q) :
    ((a, p) :: l).lookup x = some q := by
  have : (x == a) = false := beq_eq_false_iff_ne.mpr h
  simp [List.lookup, this, h']

/-- An alias at offset 0, the region's base. -/
theorem base0 {x b : BitVec 64} (h : x = b + BitVec.ofInt 64 0) : b = x := by
  rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- An alias 16 below the region. -/
theorem base16 {x b : BitVec 64} (h : x = b + BitVec.ofInt 64 (-16)) : b = x + BitVec.ofNat 64 16 := by
  rw [h, BitVec.add_assoc, show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 from rfl, BitVec.add_zero]

/-- A region 16 above its alias. -/
theorem alias16 (x : BitVec 64) : x = x + BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 from rfl, BitVec.add_zero]

variable {C : Copy}

/-- The scan's bucket as a number. -/
theorem scanB_toNat {x y : BitVec 64} (h : x.toNat + low1 y < 2 ^ 64) : (scanB x y).toNat = x.toNat + low1 y := by
  unfold scanB
  rw [toNat_add_of (by rw [ctz32_toNat]; exact h), ctz32_toNat]

/-- **The end of the entry of bucket `x + tzcnt y`.** -/
theorem keyA_eval (ok : C.Ok) {x y : Sym} (h : (x.eval env).toNat + low1 (y.eval env) < 2 ^ 64) :
    (C.keyA x y).eval env =
      bucketAt (env.vars 21) C.esz ((x.eval env).toNat + low1 (y.eval env)) + BitVec.ofNat 64 C.esz := by
  rw [ok.keyA, mul_ofNat, scanB_toNat h, bucket_end]

/-- **The entry of bucket `x + tzcnt y`.** -/
theorem keyB_eval (ok : C.Ok) {x y : Sym} (h : (x.eval env).toNat + low1 (y.eval env) < 2 ^ 64) :
    (C.keyB x y).eval env = bucketAt (env.vars 21) C.esz ((x.eval env).toNat + low1 (y.eval env)) := by
  show BinOp.apply .sub .W64 ((C.keyA x y).eval env) (BitVec.ofNat 64 C.esz) = _
  rw [sub64, keyA_eval ok h, BitVec.add_sub_cancel]

/-- **Bucket `x` of the table at `a`.** -/
theorem bkS_eval (ok : C.Ok) {a x : Sym} :
    (C.bkS a x).eval env = bucketAt (a.eval env) C.esz (x.eval env).toNat := by
  show BinOp.apply .add .W64 (a.eval env) ((C.mulS (.un .not .W64 x)).eval env) = _
  rw [add64, ok.mul, ← not_eq]
  congr 2

end

/-! ## The scan -/

variable {C : Copy} [Kraken.Labels] {c : Ctx C} {r8 bp r11 r10 : BitVec 64} {lo : Nat}


/-- The new table past buckets that are not full. -/
theorem Cp.gap {x1 x2 x3 nc nk ng : BitVec 64} {d : MachineData} {nx nx' : Nat}
    (h : Cp c x1 x2 x3 nc nk ng d nx) (hle : nx ≤ nx') (hg : ∀ i, nx ≤ i → i < nx' → ¬c.t.Full i) :
    Cp c x1 x2 x3 nc nk ng d nx' := by
  refine ⟨h.base, h.cap, h.newt, ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [cur_gap c.t nk.toNat fun q hq => hg (nx + q) (by omega) (by omega)]
  exact h.tab

/-- The new table past the last entry. -/
theorem Cp.all (he : Entry c) {x1 x2 x3 nc nk ng : BitVec 64} {d : MachineData} {nx : Nat}
    (h : Cp c x1 x2 x3 nc nk ng d nx) (hl : (done c.t nx).length = c.t.items) :
    Cp c x1 x2 x3 nc nk ng d (c.t.mask + 1) := by
  refine ⟨h.base, h.cap, h.newt, ?_⟩
  have h1 : done c.t nx = c.t.fullList :=
    (done_sub c.t nx).eq_of_length (by rw [hl, fullList_length, ← he.rep.items])
  have : cur c.t nk.toNat (c.t.mask + 1) = cur c.t nk.toNat nx := by
    unfold cur; rw [h1, done_all c.t (Nat.lt_succ_self _)]
  rw [this]
  exact h.tab

/-- No bucket is done at the start. -/
theorem done_zero (t : Tab C) : done t 0 = [] := by rw [done_eq]; simp

/-- **The scan's lowest full bucket left.** -/
theorem Scan.first (h : Scan c r8 bp r11 r10 lo) (hnz : bp.toNat % 2 ^ 16 ≠ 0) :
    lo ≤ low1 bp ∧ ∀ q, lo ≤ q → q < low1 bp → ¬c.t.Full (r8.toNat + q) := by
  obtain ⟨hb1, hb0, hb16⟩ := ctz16 hnz
  have hbit := h.bits _ hb16
  rw [hb1] at hbit
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hbit
  refine ⟨hbit.1, fun q h1 h2 hf => ?_⟩
  have := h.bits q (by omega)
  rw [hb0 q h2] at this
  simp [h1, hf] at this

/-- **A full bucket left**: the new table up to it. -/
theorem Scan.toL (h : Scan c r8 bp r11 r10 lo) (hnz : bp.toNat % 2 ^ 16 ≠ 0)
    {x1 x2 x3 nc nk ng : BitVec 64} {d : MachineData} (hcp : Cp c x1 x2 x3 nc nk ng d (r8.toNat + lo)) :
    ScanL c r8 bp r11 r10 ∧ Cp c x1 x2 x3 nc nk ng d (r8.toNat + low1 bp) := by
  obtain ⟨h1, h2⟩ := h.first hnz
  refine ⟨⟨⟨lo, h⟩, hnz⟩, hcp.gap (by omega) fun i hi hi' => ?_⟩
  have := h2 (i - r8.toNat) (by omega) (by omega)
  rwa [show r8.toNat + (i - r8.toNat) = i by omega] at this

/-- **No full bucket left in the group.** -/
theorem Scan.fin (h : Scan c r8 bp r11 r10 lo) (hz : bp.toNat % 2 ^ 16 = 0) :
    (∀ i, r8.toNat + lo ≤ i → i < r8.toNat + 16 → ¬c.t.Full i) ∧ Scan c r8 bp r11 r10 16 := by
  have hg : ∀ i, r8.toNat + lo ≤ i → i < r8.toNat + 16 → ¬c.t.Full i := fun i h1 h2 hf => by
    have := h.bits (i - r8.toNat) (by omega)
    rw [bit_zero hz (by omega), show r8.toNat + (i - r8.toNat) = i by omega] at this
    simp [hf, show lo ≤ i - r8.toNat by omega] at this
  refine ⟨hg, h.al, h.le, le_rfl, h.r10, fun q hq => ?_, ?_⟩
  · rw [bit_zero hz hq]; simp [show ¬16 ≤ q by omega]
  · have hl := h.left
    have hlo := h.lo16
    have : done c.t (r8.toNat + 16) = done c.t (r8.toNat + lo) := by
      rw [show r8.toNat + 16 = r8.toNat + lo + (16 - lo) by omega]
      exact done_gap' c.t fun q hq => hg _ (by omega) (by omega)
    rw [this]; exact hl

/-- **The group after.** -/
theorem Scan.next (h : Scan c r8 bp r11 r10 16) (hle : r8.toNat + 16 ≤ c.t.mask)
    {r8' bp' r10' : BitVec 64} (h8 : r8'.toNat = r8.toNat + 16) (h10 : r10' = c.ctrl + r8')
    (hb : ∀ q < 16, bp'.toNat.testBit q = decide (c.t.Full (r8.toNat + 16 + q))) :
    Scan c r8' bp' r11 r10' 0 := by
  have := h.al
  refine ⟨by omega, by omega, by omega, h10, fun q hq => ?_, ?_⟩
  · rw [hb q hq, h8]; simp
  · rw [h8, Nat.add_zero]; exact h.left

/-- **The scan's start.** -/
theorem Scan.start {bp' r11' r10' : BitVec 64} (h11 : r11'.toNat = c.t.items) (h10 : r10' = c.ctrl)
    (hb : ∀ q < 16, bp'.toNat.testBit q = decide (c.t.Full (0 + q))) :
    Scan c (BitVec.ofNat 64 0) bp' r11' r10' 0 := by
  have h0 : (BitVec.ofNat 64 0).toNat = 0 := rfl
  refine ⟨by rw [h0], by omega, by omega, h10.trans (BitVec.add_zero _).symm, fun q hq => ?_, ?_⟩
  · rw [hb q hq, h0]; simp
  · rw [h0, done_zero]; exact h11

/-- **Past the scan's lowest full bucket.** -/
theorem Scan.adv (he : Entry c) (h : Scan c r8 bp r11 r10 lo) (hnz : bp.toNat % 2 ^ 16 ≠ 0)
    {bp' r11' : BitVec 64}
    (hb : ∀ q < 16, bp'.toNat.testBit q = (bp.toNat.testBit q && decide (q ≠ low1 bp)))
    (h11 : r11'.toNat + 1 = r11.toNat) : Scan c r8 bp' r11' r10 (low1 bp + 1) := by
  obtain ⟨hf, hle, hb16, hb0, -, -⟩ := ScanL.bucket he ⟨⟨lo, h⟩, hnz⟩
  obtain ⟨h1, h2⟩ := h.first hnz
  refine ⟨h.al, h.le, by omega, h.r10, fun q hq => ?_, ?_⟩
  · rw [hb q hq]
    by_cases hlt : q ≤ low1 bp
    · rcases Nat.lt_or_eq_of_le hlt with hlt | heq
      · rw [hb0 q hlt]; simp [show ¬low1 bp + 1 ≤ q by omega]
      · simp [heq]
    · rw [h.bits q hq]; simp [show q ≠ low1 bp by omega, show lo ≤ q by omega, show low1 bp + 1 ≤ q by omega]
  · have hl := h.left
    have hd : done c.t (r8.toNat + low1 bp) = done c.t (r8.toNat + lo) := by
      rw [show r8.toNat + low1 bp = r8.toNat + lo + (low1 bp - lo) by omega]
      refine done_gap' c.t fun q hq => ?_
      have := h2 (lo + q) (by omega) (by omega)
      rwa [← Nat.add_assoc] at this
    rw [show r8.toNat + (low1 bp + 1) = r8.toNat + low1 bp + 1 by omega, done_succ, hd]
    simp only [hf, hle, and_self, ↓reduceIte, List.length_append, List.length_singleton]
    omega

/-- **The new table has a slot** while an entry is left: a bucket that is not full. -/
theorem NewT.free (he : Entry c) {nc : BitVec 64} {nm : Nat} {d : MachineData} (h : NewT c nc nm d) (nx : Nat) :
    (cur c.t nm nx).Shape ∧ ∃ e ≤ (cur c.t nm nx).mask, ¬(cur c.t nm nx).Full e := by
  have hr := cur_rep he.ok he.rep h.pow2 h.m3 (by have := h.cap; omega) nx
  exact ⟨hr.shape, hr.exists_not_full⟩

end

end ProverX64V3Clmul.Hash
