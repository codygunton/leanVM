module

public import ProverX64V3Clmul.Shim.Start.Insert.S102

/-!
# The hint map's `insert`: a group's end

`step116`: at the end of group `n` (`c116`), its special and `EMPTY` bytes. With a slot found and
an `EMPTY` byte, the slot (`c149`); without an `EMPTY` byte, the next group (`c95`, group `n + 1`,
which the table has: `Rep.exists_empty`); without a slot so far, the group's first special byte is
the search's slot (`slotFrom_at`), the slot if the group has an `EMPTY` byte, else carried to the
next group.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt)

public section

variable [Host] {k : Nat} {c : Ctx}

/-! ## The group's masks -/

/-- Byte `q` of the group's ghosts is its control byte. -/
theorem byte116 {env : Env} {p : Nat} (hg : Grp c p env.vars) {q : Nat} (hq : q < 16) :
    byteV env [.var 27, .var 28] q = (c.t.ctrl (p + q)).toNat := by
  rw [byteV_vars 27 hq]
  exact hg q hq

/-- **The `EMPTY` mask**: bit `q` set exactly when byte `q` is `EMPTY`. -/
theorem emMsk_bit {env : Env} {p : Nat} (hg : Grp c p env.vars) (q : Nat) :
    (emMsk.eval env).toNat.testBit q = (decide (q < 16) && decide (c.t.ctrl (p + q) = ctrlEmpty)) := by
  rw [emMsk, cmpMsk_bit]
  by_cases hq : q < 16
  · rw [byte116 hg hq, byteV_ones hq]
    simp only [hq, decide_true, Bool.true_and]
    congr 1
    apply propext
    constructor
    · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
    · intro h; rw [h]; rfl
  · simp [hq]

/-- **The special mask**: bit `q` set exactly when byte `q` is `EMPTY` or `DELETED`. -/
theorem spMsk_bit' {env : Env} {p : Nat} (hg : Grp c p env.vars) (q : Nat) :
    (spMsk.eval env).toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (c.t.ctrl (p + q)).toNat)) := by
  rw [spMsk, spMsk_bit]
  by_cases hq : q < 16
  · rw [byte116 hg hq]
  · simp [hq]

/-- No `EMPTY` byte: the mask is zero. -/
theorem noEmpty {env : Env} {p : Nat} (hg : Grp c p env.vars) (h : (emMsk.eval env).toNat = 0) :
    ∀ j < 16, c.t.ctrl (p + j) ≠ ctrlEmpty := fun j hj he ↦ by
  have := emMsk_bit hg j
  rw [h, Nat.zero_testBit] at this
  simp [hj, he] at this

/-- An `EMPTY` byte is special. -/
theorem special_of_empty {x : UInt8} (h : x = ctrlEmpty) : 0x80 ≤ x.toNat := by rw [h]; decide

/-- No special byte: the group has no slot. -/
theorem noSpecial {env : Env} {p : Nat} (hg : Grp c p env.vars) (h : (spMsk.eval env).toNat = 0) :
    ∀ j < 16, (c.t.ctrl (p + j)).toNat < 0x80 := fun j hj ↦ by
  have := spMsk_bit' hg j
  rw [h, Nat.zero_testBit] at this
  simp [hj] at this
  omega

theorem firstSpecial_none_of {p : Nat} (h : ∀ j < 16, (c.t.ctrl (p + j)).toNat < 0x80) :
    c.t.firstSpecial p = none := by
  unfold firstSpecial
  rw [List.find?_eq_none]
  intro j hj
  have := h j (List.mem_range.1 hj)
  simp only [decide_eq_true_eq]
  omega

/-- **The group's first special byte from its mask** of top bits. -/
theorem firstSpecial_of_mask {p X : Nat}
    (hX : ∀ q, X.testBit q = (decide (q < 16) && decide (0x80 ≤ (c.t.ctrl (p + q)).toNat)))
    (hlt : X < 2 ^ 16) (h : X ≠ 0) :
    c.t.firstSpecial p = some (BitVec.ofNat 32 X).ctz.toNat := by
  obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hlt h
  rw [hX] at hbit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
  obtain ⟨j', hj', hfs⟩ := firstSpecial_isSome hbit.1 hbit.2
  rcases Nat.eq_or_lt_of_le hj' with rfl | hlt'
  · exact hfs
  · exfalso
    obtain ⟨-, hsp⟩ := firstSpecial_some hfs
    have := hlow j' hlt'
    rw [hX] at this
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    omega

/-- **The group's first special byte** is the special mask's lowest bit. -/
theorem firstSpecial_ctz {env : Env} {p : Nat} (hg : Grp c p env.vars)
    (h : (spMsk.eval env).toNat ≠ 0) :
    c.t.firstSpecial p = some (BitVec.ofNat 32 (spMsk.eval env).toNat).ctz.toNat ∧
      (BitVec.ofNat 32 (spMsk.eval env).toNat).ctz.toNat < 16 :=
  ⟨firstSpecial_of_mask (spMsk_bit' hg) (msk_lt _) h, (ctz_spec (msk_lt _) h).2.2⟩

/-! ## The next group -/

/-- A group without `EMPTY` byte is not the probe's last: the table has one further on. -/
theorem Facts.next_le (he : Facts c) {n : Nat}
    (hb : ∀ n' < n, ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n' + j) ≠ ctrlEmpty)
    (hn : ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n + j) ≠ ctrlEmpty) : n + 1 ≤ c.M := by
  obtain ⟨ne, hne, j, hj, hE⟩ := he.rep.exists_empty he.grow c.hs
  rcases Nat.lt_trichotomy ne n with h | rfl | h
  · exact absurd hE (hb ne h j hj)
  · exact absurd hE (hn j hj)
  · simp only [Ctx.M]; omega

theorem Pos.slot_le {i : Nat} (h : c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some i) :
    i ≤ c.M := by
  obtain ⟨n, -, -, j, -, rfl, -⟩ := slotFrom_spec c.t c.hs _ 0 _ h
  exact Nat.and_le_right

/-- The table's buckets are fewer than `2 ^ 58`. -/
theorem Facts.M_lt58 (he : Facts c) : c.M + 1 < 2 ^ 58 := by
  obtain ⟨-, -, h⟩ := he.geo
  simp only [Ctx.blkN] at h
  omega

/-- The stride's next value. -/
theorem eval_r9n {env : Env} {n : Nat} (he : Facts c) (h23 : (env.vars 23).toNat = 16 * n)
    (hn : n + 1 ≤ c.M) : (r9n.eval env).toNat = 16 * (n + 1) := by
  have hM := he.M_lt58
  show (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (env.vars 23)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h23]
  omega

/-- The next group's position. -/
theorem eval_r8n {env : Env} {n : Nat} (he : Facts c) (h23 : (env.vars 23).toNat = 16 * n)
    (h22 : (env.vars 22).toNat = c.t.probeAt c.hs n) (hn : n + 1 ≤ c.M) :
    (r8n.eval env).toNat &&& c.M = c.t.probeAt c.hs (n + 1) := by
  have hM := he.M_lt58
  have hp := probeAt_le c.t c.hs n
  show (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
    (BinOp.apply .add .W64 (env.vars 23) (env.vars 22))).toNat &&& c.M = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h23, h22]
  simp only [Ctx.M] at hM hp hn ⊢
  rw [Nat.mod_eq_of_lt (a := 16 * n + c.t.probeAt c.hs n) (by omega), Nat.mod_eq_of_lt (by omega)]
  show _ = (c.t.probeAt c.hs n + 16 * n + 16) &&& c.t.mask
  congr 1
  omega

/-- A group at `ctrl + (x & mask)` is a window. -/
theorem Facts.win_and (he : Facts c) (x : BitVec 64) :
    InBlk c (c.ctrl + (x &&& BitVec.ofNat 64 c.M)) 16 := by
  have h := he.and_mask x
  have hl : x.toNat &&& c.M ≤ c.M := Nat.and_le_right
  rw [show x &&& BitVec.ofNat 64 c.M = BitVec.ofNat 64 (x.toNat &&& c.M) by
    rw [← h, ofNat_toNat64]]
  exact he.win_ctrl (by decide) (by omega)

/-- A slot is a window of one byte. -/
theorem Facts.win_slot (he : Facts c) {x : BitVec 64} (h : x.toNat ≤ c.M) :
    InBlk c (c.ctrl + x) 1 := by
  rw [← ofNat_toNat64 x]
  exact he.win_ctrl (by decide) (by omega)

/-- The slot the group's first special byte names, as the code computes it. -/
theorem eval_slotS {env : Env} {p : Nat} (he : Facts c) (h22 : (env.vars 22).toNat = p)
    (hp : p ≤ c.M) (h21 : env.vars 21 = BitVec.ofNat 64 c.M) (hb : (BitVec.ofNat 32 (spMsk.eval env).toNat).ctz.toNat < 16) :
    (slotS.eval env).toNat = (p + (BitVec.ofNat 32 (spMsk.eval env).toNat).ctz.toNat) &&& c.M := by
  have hM := he.M_lt
  have hc := eval_ctz (X := spMsk) (env := env) (ofNat_toNat64 _).symm (msk_lt _)
  show (BinOp.apply .and .W64 (BinOp.apply .add .W64 (env.vars 22) ((Sym.un .ctz .W32 spMsk).eval env))
    (env.vars 21)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h21, he.and_mask, BitVec.toNat_add, hc, h22, Nat.mod_eq_of_lt (by omega)]

/-- The alias of the head's group, `c95`'s. -/
theorem al95 {g' : Nat → BitVec 64} {d : MachineData} (h : g' 30 = g' 20 + (g' 22 &&& g' 21)) :
    ∀ q ∈ c95.aliases, q.1.eval (c95.envAt k g' d) =
      (c95.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [c95, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 20) (BinOp.apply .and .W64 (g' 22) (g' 21)) =
    (c95.envAt k g' d).base 5 + BitVec.ofInt 64 0
  rw [envAt_base (A := c95) (r := 5) (x := 30) (n := 16) rfl, h]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-- The alias of the slot's byte, `c149`'s. -/
theorem al149 {g' : Nat → BitVec 64} {d : MachineData} (h : g' 34 = g' 20 + g' 25) :
    ∀ q ∈ c149.aliases, q.1.eval (c149.envAt k g' d) =
      (c149.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [c149, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 20) (g' 25) = (c149.envAt k g' d).base 5 + BitVec.ofInt 64 0
  rw [envAt_base (A := c149) (r := 5) (x := 34) (n := 1) rfl, h]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-- The next group's facts. -/
theorem P95_next {n : Nat} {g' : Nat → BitVec 64} {d : MachineData}
    (hgb : GB c (FrW c) g' d) (h23 : (g' 23).toNat = 16 * (n + 1)) (hn : n + 1 ≤ c.M)
    (hnoE : ∀ n' < n + 1, ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n' + j) ≠ ctrlEmpty)
    (hslot : SlotSt c (n + 1) g') (h22 : (g' 22).toNat &&& c.M = c.t.probeAt c.hs (n + 1)) :
    P95 c g' d :=
  ⟨hgb, n + 1, ⟨h23, hn, hnoE, hslot⟩, h22⟩

/-- No `EMPTY` byte before group `n + 1`. -/
theorem noE_succ {n : Nat}
    (hb : ∀ n' < n, ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n' + j) ≠ ctrlEmpty)
    (hn : ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n + j) ≠ ctrlEmpty) :
    ∀ n' < n + 1, ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n' + j) ≠ ctrlEmpty := fun n' h ↦ by
  rcases Nat.lt_or_ge n' n with h' | h'
  · exact hb n' h'
  · rw [show n' = n by omega]; exact hn

end

end ProverX64V3Clmul.Shim.Start.Insert
