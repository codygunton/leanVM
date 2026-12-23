module

public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Hints.Find.Loop
import Mathlib.Tactic.IntervalCases

/-!
# The g-power index's probe, inlined: its terms, generic in where the index sits

rustc inlines `Index::find` on a `GPow`'s index (`FindProof.Co`) wherever a caller logs: the home
slot of the key `x` (the mix of `x` masked by the slot count `n - 1` in 32 bits), its bounds check
against the tags' length, the tag bit's shift (the mix past the slot count's `e` bits), then the
tag byte and the slots from the home slot. A walk reads the `GPow` in region `g`, the slot count at
its offset `o`, the tags' length at `o'`; it holds the tag byte or the slot it probes in region `r`.

`walk::<Mem>`'s `Deref` reads the `Mem`'s `GPow` (`g = 2`, `o = 88`, `o' = 112`, `r = 5`);
`walk::<Segment>`'s copies of `g_log_below` read the shared `GPow` itself (`g = 2`, `o = 40`,
`o' = 64`, `r = 3`). `WalkMem.E4.Deref`'s `homeR`, `shR` and `boundC` are `homeAt 2 88`,
`shAt 2 88` and `boundAt 2 88 112` by definition.

- `homeAt_eval`, `shAt_eval`, `boundAt_false`: the home slot, the tag bit's shift, the bounds check
  passing;
- `clearAt_eval`, `emptyAt_eval`, `keyAt_eval`: the tag test, the slot empty, the slot's key;
- `zeroAt_eval`, `nextAt_eval`: no slots, the next slot;
- `k_eq_zero`, `find_of_slot`: an empty slot, `Index::find` at the key's slot.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf idx_eq ctz_pow kOf kOf_eq find_of_found)
open LeanVM.Parameters (K)

@[expose] public section

/-- `Index::home`'s mix of `x`: bits `32` on of its product by `0x9E3779B97F4A7C15`. -/
def mixAt (x : Sym) : Sym :=
  .bin .shr .W64 (.bin .mul .W64 x (.lit 11400714819323198485)) (.lit 32)

/-- The index's mask, `n - 1`, the slot count at `o` of region `g`. -/
def maskAt (g o : Nat) : Sym := .bin .add .W64 (.load g o 8) (.lit 18446744073709551615)

/-- The home slot of `x`: the mix masked by `n - 1` in 32 bits. -/
def homeAt (g o : Nat) (x : Sym) : Sym := .bin .and .W32 (.un .trunc .W32 (maskAt g o)) (mixAt x)

/-- The tag bit's shift: the mix past the slot count's bits. -/
def shAt (g o : Nat) (x : Sym) : Sym := .bin .shr .W64 (mixAt x) (.un .ctz .W64 (.load g o 8))

/-- The home slot of `x` past the tags' length at `o'`: the bounds check's panic. -/
def boundAt (g o o' : Nat) (x : Sym) : SBool :=
  (SBool.cmp .ult .W64 (homeAt g o x) (.load g o' 8)).not

/-- The tag bit clear: bit `s & 7` of the tag byte (region `r`), `s` the tag bit's shift. -/
def clearAt (r : Nat) (s : Reg64) : SBool :=
  (SBool.cmp .bit .W32 (.un (.zext .W8) .W32 (.load r 0 1)) (.bin .and .W32 (.reg s) (.lit 7))).not

/-- The slot (region `r`) empty: its key zero. -/
def emptyAt (r : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load r 0 8) (.load r 0 8)) (.lit 0)

/-- The slot's key (region `r`) is `y`. -/
def keyAt (r : Nat) (y : Sym) : SBool := .cmp .eq .W64 (.load r 0 8) y

/-- No slots (the slot count in register `n`). -/
def zeroAt (n : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg n) (.reg n)) (.lit 0)

/-- The probe's next slot: `(i + 1) & (n - 1)`, register `i` the slot, `m` the mask. -/
def nextAt (i m : Reg64) : Sym := .bin .and .W64 (.bin .add .W64 (.reg i) (.lit 1)) (.reg m)

end

public section

variable [Kraken.Labels] {env : Env} {g o : Nat}

/-- The mix of `x`. -/
theorem mixAt_eval (x : Sym) : (mixAt x).eval env = mixB (x.eval env) := by
  show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 _))
    (BitVec.ofNat 64 32) = _
  simp only [mixB, BinOp.apply, low_W64, ext_W64]
  rfl

/-- The index's mask `n - 1`, its slot count `2 ^ e`. -/
theorem maskAt_eval {e : Nat} (hn : env.load g o 8 = BitVec.ofNat 64 (2 ^ e)) :
    (maskAt g o).eval env = BitVec.ofNat 64 (2 ^ e - 1) := by
  show BinOp.apply .add .W64 (env.load g o 8) (BitVec.ofNat 64 _) = _
  simp only [BinOp.apply, low_W64, ext_W64, hn]
  have h2 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ e + 18446744073709551615 = (2 ^ e - 1) + 2 ^ 64 := by
    generalize 2 ^ e = N at *
    omega
  rw [← BitVec.ofNat_add, e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

/-- **The home slot** of `x` in the index `co`, its slot count at `o`. -/
theorem homeAt_eval {co : Co} {d : DataMem} (hco : co.At d)
    (hn : env.load g o 8 = BitVec.ofNat 64 co.n) (x : Sym) :
    (homeAt g o x).eval env = BitVec.ofNat 64 (homeOf co (x.eval env)) := by
  have he := hco.e_lt
  have hn' : env.load g o 8 = BitVec.ofNat 64 (2 ^ co.e) := by rw [hn, hco.pow]
  have hlt := hco.home_lt (x.eval env)
  have hle := hco.n_le
  apply BitVec.eq_of_toNat_eq
  rw [LoopEnv.toNat_ofNat64 (by omega), hco.home_eq, ← idx_eq _ co.e he,
    show (homeAt g o x).eval env = BinOp.apply .and .W32
      (UnOp.apply .trunc .W32 ((maskAt g o).eval env)) ((mixAt x).eval env) from rfl,
    maskAt_eval hn', mixAt_eval]
  generalize mixB (x.eval env) = M
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq]

/-- **The tag bit's shift**: the mix of `x` past the index's `e` bits. -/
theorem shAt_eval {co : Co} {d : DataMem} (hco : co.At d)
    (hn : env.load g o 8 = BitVec.ofNat 64 co.n) (x : Sym) :
    (shAt g o x).eval env = mixB (x.eval env) >>> co.e := by
  have he := hco.e_lt
  have hn' : env.load g o 8 = BitVec.ofNat 64 (2 ^ co.e) := by rw [hn, hco.pow]
  have hctz : (Sym.un .ctz .W64 (.load g o 8)).eval env = BitVec.ofNat 64 co.e := by
    show UnOp.apply .ctz .W64 (env.load g o 8) = _
    simp only [UnOp.apply, low_W64, ext_W64, hn']
    exact ctz_pow co.e he
  have he' : shiftCount .W64 (BitVec.ofNat 64 co.e) = co.e := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 0x3f = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show (shAt g o x).eval env = BinOp.apply .shr .W64 ((mixAt x).eval env)
    ((Sym.un .ctz .W64 (.load g o 8)).eval env) from rfl, hctz, mixAt_eval]
  simp only [BinOp.apply, low_W64, ext_W64, he', BitVec.ushiftRight_eq]

/-- **The bounds check passes**: the home slot is below the tags' length `n` (at `o'`). -/
theorem boundAt_false {co : Co} {d : DataMem} (hco : co.At d) {o' : Nat}
    (hn : env.load g o 8 = BitVec.ofNat 64 co.n) (hn' : env.load g o' 8 = BitVec.ofNat 64 co.n)
    (x : Sym) : (boundAt g o o' x).eval env = false := by
  have hlt := hco.home_lt (x.eval env)
  have hle := hco.n_le
  show (!CmpOp.apply .ult .W64 ((homeAt g o x).eval env) (env.load g o' 8)) = false
  rw [homeAt_eval hco hn x, hn', LoopEnv.ult_eval (by omega) (by omega), decide_eq_true hlt]
  rfl

/-- **The tag test**: bit `s & 7` of the tag byte `b` (region `r`). -/
theorem clearAt_eval {r : Nat} (s : Reg64) (b : UInt8)
    (hb : env.load r 0 1 = BitVec.ofNat 64 b.toNat) :
    (clearAt r s).eval env =
      !(b.toBitVec.setWidth 32).getLsbD (((env.regs s) &&& 7#64).toNat % 32) := by
  show (!CmpOp.apply .bit .W32 ((Sym.un (.zext .W8) .W32 (.load r 0 1)).eval env)
    ((Sym.bin .and .W32 (.reg s) (.lit 7)).eval env)) = _
  congr 1
  rw [show (Sym.bin .and .W32 (.reg s) (.lit 7)).eval env
    = BinOp.apply .and .W32 (env.regs s) (BitVec.ofNat 64 7) from rfl]
  simp only [CmpOp.apply, Sym.eval, BinOp.apply, UnOp.apply, low, ext, hb, Width.bits]
  congr 1
  · rw [show b.toNat = b.toBitVec.toNat from rfl, BitVec.ofNat_toNat]
    generalize b.toBitVec = bb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  · generalize env.regs s = z
    have h : (((z.setWidth 32 &&& (7#64).setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
        z &&& 7#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
    rw [← h]
    generalize z.setWidth 32 &&& (7#64).setWidth 32 = A
    have := A.isLt
    simp only [BitVec.toNat_setWidth]
    omega

/-- The slot's key `l` (region `r`) is zero. -/
theorem emptyAt_eval {r : Nat} {l : BitVec 64} (h : env.load r 0 8 = l) :
    (emptyAt r).eval env = decide (l = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load r 0 8) (env.load r 0 8))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- The slot's key `l` (region `r`) is `y`'s value. -/
theorem keyAt_eval {r : Nat} {l : BitVec 64} (h : env.load r 0 8 = l) (y : Sym) :
    (keyAt r y).eval env = decide (l = y.eval env) := by
  show CmpOp.apply .eq .W64 (env.load r 0 8) (y.eval env) = _
  simp only [CmpOp.apply, low_W64, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- No slots: the slot count `n` in register `r` is zero. -/
theorem zeroAt_eval {r : Reg64} {n : Nat} (h : env.regs r = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : (zeroAt r).eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.regs r) (env.regs r))
    (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  exact LoopEnv.eq_eval hn (by decide)

/-- **The next slot**: `(q + 1) & (n - 1)`, `n` the index's slot count. -/
theorem nextAt_eval {co : Co} {d : DataMem} (hco : co.At d) {q : Nat} (hq : q < co.n)
    {i m : Reg64} (hi : env.regs i = BitVec.ofNat 64 q)
    (hm : env.regs m = BitVec.ofNat 64 (co.n - 1)) :
    (nextAt i m).eval env = BitVec.ofNat 64 ((q + 1) % co.n) := by
  have hn := hco.n_le
  have hn2 := hco.n_pos
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (env.regs i) (BitVec.ofNat 64 1))
    (env.regs m) = _
  simp only [BinOp.apply, low_W64, ext_W64, hi, hm, hco.n_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show q + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ co.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
    Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
    Nat.mod_eq_of_lt (show (q + 1) % co.n < 2 ^ 64 by
      have := Nat.mod_lt (q + 1) (show 0 < co.n by omega); omega)]

end

public section

/-! ## Words of `K` -/

/-- A `K` is zero exactly where its lane is. -/
theorem k_eq_zero {a : K} : a = 0 ↔ a.lane.toBitVec = 0#64 := by
  cases a with
  | ofLane l =>
    constructor
    · intro h
      have : l = 0 := K.ofLane.inj h
      subst this
      rfl
    · intro h
      have : l = 0 := UInt64.toBitVec_inj.mp h
      subst this
      rfl

/-- **The key `y` in slot `q`** (not empty): `Index::find` gives the slot's exponent. -/
theorem find_of_slot {co : Co} (hwf : co.t.WF) {q : Nat} (hq : q < co.n) {y : BitVec 64}
    (hk : (co.t.slots[q]!).1.lane.toBitVec = y) (hne : (co.t.slots[q]!).1.lane.toBitVec ≠ 0#64) :
    co.t.find (kOf y) = some (co.t.slots[q]!).2 := by
  have hk' : (co.t.slots[q]!).1 = kOf y := kOf_eq hk
  have hne' : kOf y ≠ 0 := fun h0 ↦ hne (k_eq_zero.mp (hk'.trans h0))
  have hslot : co.t.slots[q]? = some co.t.slots[q]! := by
    rw [getElem!_pos co.t.slots q hq, getElem?_pos co.t.slots q hq]
  exact find_of_found hwf hne' (j := q) (hslot.trans (congrArg some (Prod.ext hk' rfl)))

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
