module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Checks
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Slot
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Hints.Words
public import Elf.X64.Sym.ReplaceLow

/-!
# `Segment::over` (x86-64): the values

What the body's terms (`Checks`) are: the cell and its hash (`eval_hashS`, `eval_h2S`, `h2At_h2L`),
the flags of the next segment's first frame and of a foreign cell (`bp_val`, `fo_val`,
`flags_val`), the cell's page (`page_val`, `zPage_val`, `pcell_val`), the slot's offset
(`eval_slotOff`), a cell's fourth word (`lane_of_cell`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt)
open ProverAsm.Model.Segments (foldHash inRange)
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At foldC foldHash_lo_hi hi_lt h2_eq
  toNat_ushiftRight' rep8bv_byte)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL byteV_onesL)

@[expose] public section

/-- A flag's byte. -/
def bit (b : Bool) : BitVec 8 := if b then 1#8 else 0#8

end

public section

variable [Kraken.Labels] {env : Env} {x : Nat}

omit [Kraken.Labels] in
theorem trunc32_toNat (v : BitVec 64) : (UnOp.apply .trunc .W32 v).toNat = v.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]

omit [Kraken.Labels] in
/-- A register's low half. -/
theorem trunc32_of {v : BitVec 64} (h : v.toNat % 2 ^ 32 = x) :
    UnOp.apply .trunc .W32 v = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [trunc32_toNat, h, BitVec.toNat_ofNat]
  omega

/-! ## The hash -/

theorem cS_eval (h : (env.regs .rsi).toNat % 2 ^ 32 = x) : cS.eval env = BitVec.ofNat 64 x :=
  trunc32_of h

theorem kS_eval : kS.eval env = foldC := rfl

/-- **The hash.** -/
theorem eval_hashS (h : (env.regs .rsi).toNat % 2 ^ 32 = x) :
    hashS.eval env = BitVec.ofNat 64 (foldHash x) := by
  have hc := cS_eval h
  have hx : x < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  simp only [hashS, Sym.eval, kS_eval, hc]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, hxl]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
    Nat.xor_comm]

/-- **The low half's top 7 bits are the hash's `h2`.** -/
theorem eval_h2S (h : (env.regs .rsi).toNat % 2 ^ 32 = x) :
    (h2S.eval env).toNat = (ProverAsm.Model.Segments.h2 (foldHash x)).toNat := by
  have hc := cS_eval h
  have hx : x < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  rw [h2_eq hx]
  simp only [h2S, Sym.eval, kS_eval, hc, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, toNat_ushiftRight',
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]

/-- **XMM3's bytes are the hash's `h2`.** -/
theorem h2At_h2L (h : (env.regs .rsi).toNat % 2 ^ 32 = x) {z : BitVec 512} (hv : VecOk env h2L z) :
    H2At z (ProverAsm.Model.Segments.h2 (foldHash x)).toNat := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  have hl : vlaneAt h2L (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S)) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2L, mkLanes, h]
  have he : (Sym.un .trunc .W32 h2S).eval env = UnOp.apply .trunc .W32 (h2S.eval env) := rfl
  have hlt := (ProverAsm.Model.Segments.h2 (foldHash x)).toNat_lt
  rw [hl, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide)), toNat_low, he]
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
  rw [eval_h2S h]
  omega

/-- **XMM0 all ones.** -/
theorem h2At_ones {z : BitVec 512} (hv : VecOk env onesL z) : H2At z 0xFF := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  exact byteV_onesL (env := env) hq

/-! ## The flags -/

omit [Kraken.Labels] in
theorem low8_merge (u v : BitVec 64) : low .W8 (BinOp.apply .merge .W8 u v) = low .W8 v :=
  setWidth_replaceLow u (low .W8 v)

omit [Kraken.Labels] in
theorem low8_and (u v : BitVec 64) :
    low .W8 (BinOp.apply .and .W8 u v) = low .W8 u &&& low .W8 v := low_ext .W8 _

omit [Kraken.Labels] in
theorem low8_or (u v : BitVec 64) :
    low .W8 (BinOp.apply .or .W8 u v) = low .W8 u ||| low .W8 v := low_ext .W8 _

omit [Kraken.Labels] in
theorem low8_not (u : BitVec 64) : low .W8 (UnOp.apply .not .W8 u) = ~~~ low .W8 u := low_ext .W8 _

omit [Kraken.Labels] in
theorem low8_trunc (u : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 u) = low .W8 u := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_low, trunc32_toNat]
  simp only [Width.bits]
  omega

theorem low8_flag (b : SBool) : low .W8 ((flagS b).eval env) = bit (b.eval env) := by
  show low .W8 (if b.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  cases b.eval env <;> rfl

omit [Kraken.Labels] in
theorem ult32 {a b : BitVec 64} {u v : Nat} (ha : a.toNat % 2 ^ 32 = u) (hb : b.toNat % 2 ^ 32 = v) :
    CmpOp.apply .ult .W32 a b = decide (u < v) := by
  simp only [CmpOp.apply, BitVec.ult, toNat_low, Width.bits, ha, hb]

omit [Kraken.Labels] in
theorem eq32 {a b : BitVec 64} {u v : Nat} (ha : a.toNat % 2 ^ 32 = u) (hb : b.toNat % 2 ^ 32 = v) :
    CmpOp.apply .eq .W32 a b = decide (u = v) := by
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low]
  simp only [Width.bits]
  rw [ha, hb]

/-- A `u32` loaded. -/
theorem load32 {r o v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 v) :
    ((Sym.load r o 4).eval env).toNat % 2 ^ 32 = v := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h
  rw [ProverX64V3Clmul.Pool.Fixups.load_eval h, BitVec.toNat_ofNat]
  omega

section flags

variable {n0 n1 pl : Nat} (hx : (env.regs .rsi).toNat % 2 ^ 32 = x)
  (h0 : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 240) 4 n0)
  (h1 : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 244) 4 n1)

include hx h0 h1

/-- **BPL: `c` lies in the next segment's first frame.** -/
theorem bp_val : low .W8 (bpS.eval env) = bit (inRange (n0, n1) x) := by
  have e1 : nxLt.eval env = decide (x < n1) := ult32 hx (load32 h1)
  have e2 : nxLe.eval env = (decide (n0 < x) || decide (n0 = x)) := by
    show (CmpOp.apply .ult .W32 _ (env.regs .rsi) || CmpOp.apply .eq .W32 _ (env.regs .rsi)) = _
    rw [ult32 (load32 h0) hx, eq32 (load32 h0) hx]
  have e : inRange (n0, n1) x = (nxLt.eval env && nxLe.eval env) := by
    rw [e1, e2, Bool.eq_iff_iff]
    simp only [inRange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq]
    omega
  rw [e]
  simp only [bpS, Sym.eval, low8_merge, low8_and, low8_flag]
  generalize nxLt.eval env = a
  generalize nxLe.eval env = b
  cases a <;> cases b <;> rfl

/-- **R12B: `c` is foreign.** -/
theorem fo_val (h2 : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 256) 4 pl) :
    low .W8 (foS.eval env) = bit (!inRange (n0, n1) x && Nat.ble ProverAsm.Model.Segments.low x &&
      Nat.ble pl x) := by
  have e1 : plLe.eval env = Nat.ble pl x := by
    show (!CmpOp.apply .ult .W32 (env.regs .rsi) _) = _
    rw [ult32 hx (load32 h2), Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.ble_eq]
    omega
  have e2 : loLe.eval env = Nat.ble ProverAsm.Model.Segments.low x := by
    show (!CmpOp.apply .ult .W32 (env.regs .rsi) (BitVec.ofNat 64 65536)) = _
    rw [ult32 hx (show (BitVec.ofNat 64 65536).toNat % 2 ^ 32 = 65536 from rfl), Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.ble_eq, ProverAsm.Model.Segments.low]
    omega
  have hb := bp_val hx h0 h1
  rw [← e1, ← e2]
  simp only [foS, r12a, Sym.eval, low8_merge, low8_and, low8_not, low8_trunc, low8_flag, hb]
  generalize plLe.eval env = a
  generalize loLe.eval env = b
  generalize inRange (n0, n1) x = d
  cases a <;> cases b <;> cases d <;> rfl

end flags

/-- The two flags tested. -/
theorem flags_val {u v : Bool} (h1 : low .W8 (env.regs .rbp) = bit u)
    (h2 : low .W8 (env.regs .r12) = bit v) : zFlags.eval env = !(u || v) := by
  show (low .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (env.regs .rbp)
    (BinOp.apply .or .W8 (env.regs .rbp) (env.regs .r12))) (BitVec.ofNat 64 1)) ==
      low .W8 (BitVec.ofNat 64 0)) = _
  rw [low8_and, low8_merge, low8_or, h1, h2]
  cases u <;> cases v <;> rfl

/-- The `abandoned` byte. -/
theorem ab_val {u v : Bool} (h1 : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 264) 1 (if u then 1 else 0))
    (h2 : low .W8 (foS.eval env) = bit v) :
    ((Sym.bin .or .W8 (.load 1 264 1) foS).eval env).toNat = if (u || v) then 1 else 0 := by
  show (BinOp.apply .or .W8 ((Sym.load 1 264 1).eval env) (foS.eval env)).toNat = _
  rw [ProverX64V3Clmul.Pool.Fixups.load_eval h1]
  simp only [BinOp.apply, toNat_ext, h2]
  cases u <;> cases v <;> rfl

/-! ## The page -/

/-- The cell's page. -/
theorem page_val (h : (env.regs .rsi).toNat % 2 ^ 32 = x) :
    pageS.eval env = BitVec.ofNat 64 (x / 65536) := by
  have hx : x < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  simp only [pageS, Sym.eval]
  rw [show cS.eval env = BitVec.ofNat 64 x from trunc32_of h]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext]
  rw [show shiftCount .W32 (BitVec.ofNat 64 16) = 16 from rfl, toNat_ushiftRight', toNat_low,
    Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

/-- The page's bound. -/
theorem zPage_val {n : Nat} (h : (env.regs .rsi).toNat % 2 ^ 32 = x)
    (hn : env.regs .r13 = BitVec.ofNat 64 n) (hlt : n < 2 ^ 64) :
    zPage.eval env = !decide (x / 65536 < n) := by
  have hx : x < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  show (!CmpOp.apply .ult .W64 (pageS.eval env) (env.regs .r13)) = _
  rw [page_val h, hn]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show x / 65536 < 2 ^ 64 by omega)]

/-- The cell's address in its page. -/
theorem pcell_val {q : BitVec 64} (hx : x < 2 ^ 32) (hb : env.regs .rbx = BitVec.ofNat 64 x)
    (hq : WordAt env.mem0 (env.base 2) 8 q.toNat) :
    pcellS.eval env = q + BitVec.ofNat 64 (32 * (x % 65536)) := by
  have hl : (Sym.load 2 0 8).eval env = q := by
    rw [ProverX64V3Clmul.Pool.Fixups.load0_eval hq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval env) (BinOp.apply .shl .W32
    (UnOp.apply (.zext .W16) .W32 (env.regs .rbx)) (BitVec.ofNat 64 5)) = _
  rw [hl, hb]
  have : BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (x % 65536)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, UnOp.apply, toNat_ext]
    rw [show shiftCount .W32 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.toNat_shiftLeft, toNat_low, toNat_ext,
      BitVec.toNat_setWidth, toNat_low, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Width.bits]
    omega
  rw [this]
  simp only [BinOp.apply, low_W64, ext_W64]

/-! ## The slot -/

/-- `-48` times the slot. -/
theorem eval_slotOff {I : Nat} (h : env.regs .rdx = BitVec.ofNat 64 I) :
    slotOff.eval env = 0 - BitVec.ofNat 64 (48 * I) := by
  simp only [slotOff, Sym.eval, h, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_mul,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

/-- The low bit of an `EMPTY` or `DELETED` byte. -/
theorem eval_lowBit {b : UInt8} (hr : env.regs .r8 = BitVec.ofNat 64 b.toNat)
    (hb : b = ProverAsm.Runtime.HashTable.ctrlEmpty ∨ b = ProverAsm.Runtime.HashTable.ctrlDeleted) :
    lowBit.eval env = if b = ProverAsm.Runtime.HashTable.ctrlEmpty then 1#64 else 0#64 := by
  show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (env.regs .r8)
    (BinOp.apply .and .W8 (env.regs .r8) (BitVec.ofNat 64 1))) = _
  rw [hr]
  rcases hb with rfl | rfl <;> decide +kernel

/-! ## A cell's fourth word -/

omit [Kraken.Labels] in
/-- The word of a cell's count and state. -/
theorem lane_of_cell {r : Nat} {b : BitVec 64} (hb : env.base r = b) {cell : ProverAsm.Model.Execute.Cell}
    (h : CellAt env.mem0 b cell) : (env.load r 24 8).toNat % 2 ^ 32 = cell.count ∧
      (env.load r 24 8).toNat / 2 ^ 32 % 256 = stateCode cell.state := by
  have hc := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.count
  have hs := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.state
  have key : ∀ i < 5, ∀ v, env.mem0.get? (b + BitVec.ofNat 64 (24 + i)) = some (UInt8.ofNat v) →
      (env.load r 24 8).toNat / 256 ^ i % 256 = v % 256 := fun i hi v hv ↦ by
    have h1 := byteOf_load (env := env) (r := r) (off := 24) (n := 8) (t := i) (by omega) le_rfl
    rw [hb, hv, Option.getD_some, ProverX64V3Clmul.Hints.byteOf_eq'] at h1
    simpa using congrArg UInt8.toNat h1
  have hcb : ∀ i < 4, (env.load r 24 8).toNat / 256 ^ i % 256 = cell.count / 256 ^ i % 256 := fun i hi ↦
    key i (by omega) _ (by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h.count.byte hi)
  have h4 := key 4 (by decide) (stateCode cell.state) (by
    have := h.state.byte (i := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [show b + BitVec.ofNat 64 (24 + 4) = b + 28#64 from rfl, this]
    simp)
  have c0 := hcb 0 (by decide); have c1 := hcb 1 (by decide)
  have c2 := hcb 2 (by decide); have c3 := hcb 3 (by decide)
  simp only [Nat.reducePow, Nat.div_one] at c0 c1 c2 c3 h4 hc hs ⊢
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
