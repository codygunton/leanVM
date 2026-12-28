module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.State
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval

/-!
# `rows_and_sums`' claim closures: words, addresses, and the worker's slot

- `byteOf_inj`, `f192Byte_limb`: a word is its bytes, an `F192`'s bytes are its limbs'; `alias_eq`, `off_row`: addresses by their regions;
- `slot_acc`, `slot_none`: the words of a full slot are its sums', an empty slot's sums are zero; `full_iff`, `full_cmp`: the code's test;
- `tag_none`, `tag_full`: the slot's first word after the claim.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

/-- Input `i`, whose limbs are ghosts. -/
def inG (g : Nat → BitVec 64) (i : Nat) : F192 := ⟨g (100 + 3 * i), g (101 + 3 * i), g (102 + 3 * i)⟩

end

public section

/-! ## Words and bytes -/

/-- A word is its bytes. -/
theorem byteOf_inj {a b : BitVec 64} (h : ∀ i < 8, Sym.byteOf a i = Sym.byteOf b i) : a = b := by
  have e : ∀ i < 8, a.toNat / 2 ^ (8 * i) % 256 = b.toNat / 2 ^ (8 * i) % 256 := fun i hi ↦ by
    have := congrArg UInt8.toNat (h i hi)
    simpa [Sym.byteOf] using this
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
  have e4 := e 4 (by decide); have e5 := e 5 (by decide); have e6 := e 6 (by decide); have e7 := e 7 (by decide)
  have ha := a.isLt; have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem f192Byte_limb (y : F192) {q o : Nat} (hq : q < 3) (ho : o < 8) : f192Byte y (8 * q + o) = Sym.byteOf (limb y q) o := by
  unfold f192Byte limb Sym.byteOf
  have e : (8 * q + o) % 8 = o := by omega
  simp only [e, Nat.pow_mul]
  interval_cases q
  · rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- An alias's value and its region's base. -/
theorem alias_eq {B v b : BitVec 64} {y z : Nat} {o : Int} (hv : v = B + BitVec.ofNat 64 y) (hb : b = B + BitVec.ofNat 64 z)
    (h : (z : Int) + o = y) : v = b + BitVec.ofInt 64 o := by
  rw [hv, hb, BitVec.add_assoc]
  congr 1
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, h]

/-- An offset from an address. -/
theorem add_off {b B : BitVec 64} {y o z : Nat} (h : b = B + BitVec.ofNat 64 y) (h2 : y + o = z) : b + BitVec.ofNat 64 o = B + BitVec.ofNat 64 z := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add, h2]

/-- The low bits of an even number. -/
theorem and14 (p : Nat) : 2 * p &&& 14 = 2 * p % 16 := by
  have e : 2 * p &&& 14 = 2 * p &&& 15 &&& 14 := by rw [Nat.and_assoc]; rfl
  rw [e, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h : ∀ a < 16, a % 2 = 0 → a &&& 14 = a := by decide
  exact h _ (Nat.mod_lt _ (by decide)) (by omega)

theorem and15 (s : Nat) : s &&& 15 = s % 16 := by rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A row's byte's offset. -/
theorem off_row {R : BitVec 64} {s i : Nat} (h : 96 * s + i < 2 ^ 64) :
    (R + BitVec.ofNat 64 (96 * s) + BitVec.ofNat 64 i - R).toNat = 96 * s + i := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable {d : DataMem} {a : BitVec 64}

/-- The bytes of a mapped `F192Unreduced`. -/
theorem unredAt_byte (hm : ∀ i < 48, (d.get? (a + BitVec.ofNat 64 i)).isSome) {i : Nat} (hi : i < 48) :
    d.get? (a + BitVec.ofNat 64 i) = some (unredByte (unredAt d a) i) := by
  have key : ∀ o, o + 16 ≤ 48 → ∀ i < 16, d.get? (a + BitVec.ofNat 64 (o + i)) =
      some (UInt8.ofNat ((BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 o) 16)).toNat / 256 ^ i)) := fun o ho i hi ↦ by
    have hw : WordAt d (a + BitVec.ofNat 64 o) 16 (wordOf d (a + BitVec.ofNat 64 o) 16) := ⟨fun j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega), rfl⟩
    have hlt := wordOf_lt_pow d (a + BitVec.ofNat 64 o) 16
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hw.byte hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
  unfold unredByte unredAt
  by_cases h0 : i < 16
  · have := key 0 (by decide) i h0
    rw [Nat.zero_add, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
    simp only [h0, ite_true, show i % 16 = i by omega]
    exact this
  · by_cases h1 : i < 32
    · have := key 16 (by decide) (i - 16) (by omega)
      rw [show 16 + (i - 16) = i by omega] at this
      simp only [h0, h1, ite_true, ite_false, show i % 16 = i - 16 by omega]
      exact this
    · have := key 32 (by decide) (i - 32) (by omega)
      rw [show 32 + (i - 32) = i by omega] at this
      simp only [h0, h1, ite_false, show i % 16 = i - 32 by omega]
      exact this

/-- **A full slot's words are its sums'.** -/
theorem slot_acc (hf : slotFull d a) (hm : ∀ i < 104, (d.get? (a + BitVec.ofNat 64 i)).isSome) {j i : Nat} (hj : j < 12) (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (8 + 8 * j + i)) = some (Sym.byteOf (accW (slotAcc d a) j) i) := by
  classical
  have e : slotAcc d a = (unredAt d (a + 8#64), unredAt d (a + 56#64)) := by
    unfold slotAcc slotSums
    rw [ite_eq_left hf]; rfl
  have hb : ∀ q < 96, d.get? (a + BitVec.ofNat 64 (8 + q)) = some (sumsByte (slotAcc d a) q) := fun q hq ↦ by
    rw [e]
    unfold sumsByte
    by_cases h : q < 48
    · rw [ite_eq_left h, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact unredAt_byte (fun i hi ↦ by
        rw [show a + 8#64 = a + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)) h
    · rw [ite_eq_right h, show 8 + q = 56 + (q - 48) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact unredAt_byte (fun i hi ↦ by
        rw [show a + 56#64 = a + BitVec.ofNat 64 56 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)) (by omega)
  rw [show 8 + 8 * j + i = 8 + (8 * j + i) by omega, hb _ (by omega), sumsByte_eq _ (by omega)]
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

/-- An empty slot's sums are zero. -/
theorem slot_none (hf : ¬ slotFull d a) {j : Nat} (hj : j < 12) : accW (slotAcc d a) j = 0#64 := by
  classical
  have e : slotAcc d a = (unredZero, unredZero) := by
    unfold slotAcc slotSums
    rw [ite_eq_right hf]; rfl
  rw [e]
  interval_cases j <;> rfl

/-- A digit of a number's low half. -/
theorem digit_low {i : Nat} (hi : i < 4) (n : Nat) : n % 2 ^ 32 / 256 ^ i % 2 ^ 8 = n / 2 ^ (8 * i) % 2 ^ 8 := by
  have e1 : (2 : Nat) ^ 32 = 256 ^ i * 256 ^ (4 - i) := by
    rw [← Nat.pow_add, show i + (4 - i) = 4 by omega]
    decide
  have e2 : 2 ^ 8 ∣ 256 ^ (4 - i) := by
    rw [show 4 - i = (3 - i) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  rw [e1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ e2, Nat.pow_mul]

/-- The slot is full when the low half of its first word is `1`. -/
theorem full_iff {v : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i)) : slotFull d a ↔ v.toNat % 2 ^ 32 = 1 := by
  have hv : v.toNat % 2 ^ 32 < 256 ^ 4 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by decide)
  have hw : wordOf d a 4 = v.toNat % 2 ^ 32 := (wordAt_of_digits hv fun i hi ↦ by
    rw [h i (by omega)]
    refine congrArg some (UInt8.toNat_inj.mp ?_)
    exact UInt8.toNat_ofNat'.trans ((digit_low hi _).symm.trans UInt8.toNat_ofNat'.symm)).2
  unfold slotFull
  rw [hw]

end

/-- The code's test of the slot's first word. -/
theorem full_cmp [Kraken.Labels] {E : Env} (j : Nat) :
    (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var j)) (.lit 1)).eval E = decide ((E.vars j).toNat % 2 ^ 32 = 1) := by
  show CmpOp.apply .eq .W32 (Sym.bytesOf (E.vars j) 0 4) (BitVec.ofNat 64 1) = _
  generalize E.vars j = v
  have e : (low .W32 (Sym.bytesOf v 0 4)).toNat = v.toNat % 2 ^ 32 := by
    show ((Sym.bytesOf v 0 4).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    show (BitVec.ofNat 64 (v.toNat / 2 ^ (8 * 0) % 2 ^ (8 * 4))).toNat % 2 ^ 32 = _
    rw [BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    omega
  simp only [CmpOp.apply]
  by_cases hv : v.toNat % 2 ^ 32 = 1
  · have : low .W32 (Sym.bytesOf v 0 4) = low .W32 (BitVec.ofNat 64 1) := BitVec.eq_of_toNat_eq (by rw [e, hv]; rfl)
    rw [decide_eq_true hv, this]
    exact beq_self_eq_true _
  · have : low .W32 (Sym.bytesOf v 0 4) ≠ low .W32 (BitVec.ofNat 64 1) := fun he ↦ hv (by rw [← e, he]; rfl)
    rw [decide_eq_false hv]
    exact beq_eq_false_iff_ne.mpr this

variable {x : Cx}

/-- The first word's bytes, after the claim. -/
theorem tag_at {i : Nat} (hi : i < 8) : ¬ (x.sl + BitVec.ofNat 64 i - (x.sl + 8#64)).toNat < 96 ∧
    (x.sl + BitVec.ofNat 64 i - x.sl).toNat = i := by
  have e : x.sl + BitVec.ofNat 64 i - (x.sl + 8#64) = BitVec.ofNat 64 i - 8#64 := by
    generalize BitVec.ofNat 64 i = z
    bv_omega
  refine ⟨?_, by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
  rw [e]
  interval_cases i <;> decide

/-- An empty slot is made full. -/
theorem tag_none (hf : ¬ slotFull x.m0.dmem x.sl) : Tag x (BitVec.ofNat 64 1) := fun i hi acc ↦ by
  classical
  obtain ⟨e1, e2⟩ := tag_at (x := x) hi
  rw [get?_writeSlot, ite_eq_right e1, ite_eq_left ⟨hf, by omega⟩, e2]
  interval_cases i <;> rfl

/-- A full slot keeps its first word. -/
theorem tag_full (hf : slotFull x.m0.dmem x.sl) {v : BitVec 64} (h : ∀ i < 8, x.m0.dmem.get? (x.sl + BitVec.ofNat 64 i) = some (Sym.byteOf v i)) :
    Tag x v := fun i hi acc ↦ by
  classical
  obtain ⟨e1, -⟩ := tag_at (x := x) hi
  rw [get?_writeSlot, ite_eq_right e1, ite_eq_right fun h' ↦ h'.1 hf]
  exact h i hi

/-- An input's ghosts, from its bytes. -/
theorem inG_of {d : DataMem} {a : BitVec 64} {y : F192} {g : Nat → BitVec 64} {i : Nat}
    (hy : ∀ o < 24, d.get? (a + BitVec.ofNat 64 o) = some (f192Byte y o))
    (hk : ∀ q < 3, ∀ o < 8, d.get? (a + BitVec.ofNat 64 (8 * q + o)) = some (Sym.byteOf (g (100 + 3 * i + q)) o)) : inG g i = y := by
  have e : ∀ q < 3, g (100 + 3 * i + q) = limb y q := fun q hq ↦ byteOf_inj fun o ho ↦ by
    have := (hk q hq o ho).symm.trans (hy (8 * q + o) (by omega))
    rw [f192Byte_limb y hq ho] at this
    exact Option.some.inj this
  obtain ⟨y0, y1, y2⟩ := y
  unfold inG
  rw [show 101 + 3 * i = 100 + 3 * i + 1 by omega, show 102 + 3 * i = 100 + 3 * i + 2 by omega]
  exact congr (congr (congrArg F192.mk (e 0 (by decide))) (e 1 (by decide))) (e 2 (by decide))

/-- A part of an object that the closure reads. -/
theorem obj_sub [Kraken.Labels] {x : Cx} {a : BitVec 64} {M o m : Nat} (h : NoWrap a M) (hs : o + m ≤ M) (h0 : 0 < m) (hR : ∀ q, InRange a M q → x.R q) :
    Obj x (a + BitVec.ofNat 64 o) m := by
  refine ⟨(noWrap_sub h hs h0).1, h0, fun i hi ↦ .inl (hR _ ?_)⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact in_of h (by omega)

/-- An input's bytes at a cut. -/
theorem elt_bytes [Kraken.Labels] {x : Cx} (h : Good x) {d : MachineData} (hK : Keep x d) {a : BitVec 64} {m : Nat} {f : ℕ → F192} (hf : F192sAt x.m0.dmem a m f)
    (hw : NoWrap a (24 * m)) (hR : ∀ q, InRange a (24 * m) q → x.R q) {j : Nat} (hj : j < m) {b : BitVec 64} (hb : b = a + BitVec.ofNat 64 (24 * j)) :
    ∀ o < 24, d.dmem.get? (b + BitVec.ofNat 64 o) = some (f192Byte (f j) o) := fun o ho ↦ by
  rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, hK.read h (.inl (hR _ (in_of hw (by omega))))]
  exact hf j hj o ho

/-- The rows' bytes are the chunk's. -/
theorem row_chunk {x : Cx} {t : Nat} (hn : 96 * x.n < 2 ^ 64) {s m i : Nat} (hs : 1024 * t ≤ s) (hm : s + m ≤ 1024 * t + chunkLen x.n t) (hr : 1024 * t + chunkLen x.n t ≤ x.n)
    (hi : i < 96 * m) : InChunk x.E x.n t (x.E.rowsP + BitVec.ofNat 64 (96 * s) + BitVec.ofNat 64 i) := by
  have e := off_row (R := x.E.rowsP) (s := s) (i := i) (by omega)
  refine (inChunk_iff hn).2 ?_
  rw [e]
  unfold rowChunk
  omega

/-- The rows before step `s`, after a run that writes the claim's stack, its slot and rows from `s` on. -/
theorem rows_before [Kraken.Labels] {x : Cx} (h : Good x) {d d' : DataMem} {b : BitVec 64} {s m : Nat} (hb : b = x.E.rowsP + BitVec.ofNat 64 (96 * s)) (hsm : s + m ≤ x.n)
    (hs : SameOutside d d' fun a ↦ scratch x.m0 x.S a ∨ InRange x.sl 104 a ∨ InRange b (96 * m) a) (hR : RowsTo x d s) : RowsTo x d' s := by
  have hn := h.geo.rowsN
  refine hR.keep hs fun p hp hr ↦ ?_
  rcases hp with hp | hp | hp
  · exact absurd (.inr (.inl hr)) (h.off p (LibcWitness.scratch_scratchRet hp))
  · exact absurd (slotV_slots (w := x.c.worker) ⟨h.w, hp⟩) (h.geo.rowsApart p hr).2
  · have hi : (p - b).toNat < 96 * m := hp
    have e := off_row (R := x.E.rowsP) (s := s) (i := (p - b).toNat) (by clear hs hR; omega)
    rw [← hb, BarFix.at_off] at e
    rw [e]
    exact Nat.le_add_right _ _

/-- The slot is found: a chunk of one slot is not empty. -/
theorem slot_check [Kraken.Labels] {x : Cx} (h : Good x) {E : Env} (h32 : E.vars 32 = BitVec.ofNat 64 x.T) (h38 : E.vars 38 = BitVec.ofNat 64 x.c.worker) :
    let r : Sym := .bin .sub .W64 (.var 32) (.var 38)
    let c : Sym := .ite (.not (.cmp .ult .W64 r (.lit 1))) (.lit 1) r
    (SBool.cmp .eq .W64 (.bin .and .W64 c c) (.lit 0)).eval E = false := by
  have hsN := h.geo.slotsN
  have hwT := h.w
  unfold NoWrap at hsN
  have h1 := nv_sub (a := .var 32) (b := .var 38) (E := E) h32 h38 (Nat.le_of_lt hwT)
  have h2 := nv_ite (nv_not (nv_lt h1 (nv_lit 1) (by omega) (by decide))) (nv_lit 1) h1
  have h3 : (if ¬ x.T - x.c.worker < 1 then 1 else x.T - x.c.worker) = 1 := by split <;> omega
  rw [h3] at h2
  refine (ProverAsm.Bus.X64.Sort.ev_eq _ _).trans (decide_eq_false fun h4 ↦ ?_)
  have h4 : BinOp.apply .and .W64 _ _ = BitVec.ofNat 64 0 := h4
  rw [h2] at h4
  exact absurd h4 (by decide)

/-- A word of a `Vec`'s header that the closure reads, from its bytes. -/
theorem head_word [Kraken.Labels] {x : Cx} (h : Good x) {d : MachineData} (hK : Keep x d) {g : Nat → BitVec 64} {j v : Nat} {a b : BitVec 64}
    {f : ℕ → BitVec 64} (hw : WordsAt x.m0.dmem (b + 8#64) 2 f) (hn : NoWrap b 24) (hR : ∀ q, InRange (b + 8#64) 16 q → x.R q) (ha : a = b + 8#64)
    (hj : j < 2) (hk : ∀ i < 8, d.dmem.get? (a + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (g v) i)) : g v = f j := byteOf_inj fun i hi ↦ by
  have h1 := hk i hi
  have hn' : NoWrap (b + 8#64) 16 := (noWrap_sub (o := 8) hn (by decide) (by decide)).1
  rw [ha, hK.read h (.inl (hR _ (in_of hn' (by omega)))), BitVec.ofNat_add, ← BitVec.add_assoc, (hw j hj).byte hi] at h1
  rw [(Option.some.inj h1).symm]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

theorem num_inj {y z : Nat} (h : BitVec.ofNat 64 y = BitVec.ofNat 64 z) (hy : y < 2 ^ 64) (hz : z < 2 ^ 64) : y = z := by
  have h1 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] at h1

/-- **The condition of the loop over a chunk's pairs**: the next pair's rows at `a`, the pairs' end at `b`. -/
theorem loop_cond [Kraken.Labels] {E : Env} {R : BitVec 64} {a b : Sym} {T p m : Nat} (ha : a.eval E = R + BitVec.ofNat 64 (T + 192 * (p + 1)))
    (hb : b.eval E = R + BitVec.ofNat 64 (T + 192 * m)) (hm : T + 192 * m < 2 ^ 64) (hp : p < m) :
    SBool.eval E (.not (.cmp .eq .W64 a b)) = !decide (p + 1 = m) := by
  have hT : T + 192 * (p + 1) < 2 ^ 64 := by omega
  have h0 : SBool.eval E (.cmp .eq .W64 a b) = decide (a.eval E = b.eval E) := ProverAsm.Bus.X64.Sort.ev_eq a b
  have h1 : SBool.eval E (.cmp .eq .W64 a b) = decide (p + 1 = m) := by
    by_cases hq : p + 1 = m
    · have h2 : a.eval E = b.eval E := ha.trans ((congrArg (fun y ↦ R + BitVec.ofNat 64 (T + 192 * y)) hq).trans hb.symm)
      exact h0.trans ((decide_eq_true h2).trans (decide_eq_true hq).symm)
    · have h2 : ¬ a.eval E = b.eval E := fun he ↦ hq (by
        have h3 := num_inj ((BitVec.add_right_inj R).mp (ha.symm.trans (he.trans hb))) hT hm
        clear ha hb he h0
        omega)
      exact h0.trans ((decide_eq_false h2).trans (decide_eq_false hq).symm)
  exact congrArg (fun c ↦ !c) h1

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
