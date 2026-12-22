module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkProd
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxProbe
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowEval
public import ProverX64V3Clmul.Execute.WalkMem.Head
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the probe's terms, evaluated

The prefix looks up the pointer `p` (3470–3489) and the product `p · g^o2` (4809–4828) in the
`Mem`'s g-power index with the same code: the tag byte of the key's home slot, then the slots from
it (`IdxProbe`).

- The leaves' terms evaluated: the home slot (`homeR_eval`), the tag bit's shift (`shR_eval`), the
  tag test (`clearC_eval`), the slot's tests (`emptyC_eval`, `keyC_eval`), the next slot
  (`nextS_eval`), the bounds check (`boundC_false`).
- The `a2`/`a3` checks' terms and `GPow::log_miss`'s flags (`a2S_eval`, `bigC_eval`, `a3C_eval`,
  `noneC_eval`, `none2C_eval`); `p`'s upper limbs (`wildC_eval`); the tags' length (`On.l112`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf idx_eq ctz_pow probe_loop FullBelow
  slotAt find_of_empty find_of_found kOf_eq)
open LeanVM.Semantics (DerefMode)
open LeanVM.Parameters (K)

public section

/-! ## The terms, evaluated -/

section
variable [Kraken.Labels] {env : Env}

/-- The mix of `x`. -/
theorem mixR_eval (x : Sym) : (mixR x).eval env = mixB (x.eval env) := by
  show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 _))
    (BitVec.ofNat 64 32) = _
  simp only [mixB, BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The home slot** of `x` in the index `co`, its slot count at the `Mem`'s `88`. -/
theorem homeR_eval {co : Co} {d : DataMem} (hco : co.At d)
    (hn : env.load 2 88 8 = BitVec.ofNat 64 co.n) (x : Sym) :
    (homeR x).eval env = BitVec.ofNat 64 (homeOf co (x.eval env)) := by
  have he := hco.e_lt
  have hn' : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ co.e) := by rw [hn, hco.pow]
  have hlt := hco.home_lt (x.eval env)
  have hle := hco.n_le
  apply BitVec.eq_of_toNat_eq
  rw [E1.toNat_ofNat_lt (by omega), hco.home_eq, ← idx_eq _ co.e he,
    show (homeR x).eval env = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (Modes.maskS.eval env))
      ((mixR x).eval env) from rfl, Modes.maskS_eval hn', mixR_eval]
  generalize mixB (x.eval env) = M
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq]

/-- **The tag bit's shift**: the mix of `x` past the index's `e` bits. -/
theorem shR_eval {co : Co} {d : DataMem} (hco : co.At d)
    (hn : env.load 2 88 8 = BitVec.ofNat 64 co.n) (x : Sym) :
    (shR x).eval env = mixB (x.eval env) >>> co.e := by
  have he := hco.e_lt
  have hn' : env.load 2 88 8 = BitVec.ofNat 64 (2 ^ co.e) := by rw [hn, hco.pow]
  have hctz : (Sym.un .ctz .W64 (.load 2 88 8)).eval env = BitVec.ofNat 64 co.e := by
    show UnOp.apply .ctz .W64 (env.load 2 88 8) = _
    simp only [UnOp.apply, low_W64, ext_W64, hn']
    exact ctz_pow co.e he
  have he' : shiftCount .W64 (BitVec.ofNat 64 co.e) = co.e := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 0x3f = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show (shR x).eval env = BinOp.apply .shr .W64 ((mixR x).eval env)
    ((Sym.un .ctz .W64 (.load 2 88 8)).eval env) from rfl, hctz, mixR_eval]
  simp only [BinOp.apply, low_W64, ext_W64, he', BitVec.ushiftRight_eq]

/-- **The bounds check passes**: the home slot is below the tags' length `n` (the `Mem`'s `112`). -/
theorem boundC_false {co : Co} {d : DataMem} (hco : co.At d)
    (hn : env.load 2 88 8 = BitVec.ofNat 64 co.n) (hn' : env.load 2 112 8 = BitVec.ofNat 64 co.n)
    (x : Sym) : (boundC x).eval env = false := by
  have hlt := hco.home_lt (x.eval env)
  have hle := hco.n_le
  show (!CmpOp.apply .ult .W64 ((homeR x).eval env) (env.load 2 112 8)) = false
  rw [homeR_eval hco hn x, hn', ult64 (by omega) (by omega), decide_eq_true hlt]
  rfl

/-- **The tag test**: bit `RDX & 7` of the tag byte `b` (region `5`). -/
theorem clearC_eval (b : UInt8) (hb : env.load 5 0 1 = BitVec.ofNat 64 b.toNat) :
    clearC.eval env = !(b.toBitVec.setWidth 32).getLsbD (((env.regs .rdx) &&& 7#64).toNat % 32) := by
  show (!CmpOp.apply .bit .W32 ((Sym.un (.zext .W8) .W32 (.load 5 0 1)).eval env)
    ((Sym.bin .and .W32 (.reg .rdx) (.lit 7)).eval env)) = _
  congr 1
  rw [show (Sym.bin .and .W32 (.reg .rdx) (.lit 7)).eval env
    = BinOp.apply .and .W32 (env.regs .rdx) (BitVec.ofNat 64 7) from rfl]
  simp only [CmpOp.apply, Sym.eval, BinOp.apply, UnOp.apply, low, ext, hb, Width.bits]
  congr 1
  · rw [show b.toNat = b.toBitVec.toNat from rfl, BitVec.ofNat_toNat]
    generalize b.toBitVec = bb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  · generalize env.regs .rdx = z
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

/-- No slots: the slot count `n` in RCX is zero. -/
theorem zeroC_eval {n : Nat} (h : env.regs .rcx = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    zeroC.eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.regs .rcx) (env.regs .rcx))
    (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  exact eq64 hn (by decide)

/-- The slot's key `l` is zero. -/
theorem emptyC_eval {l : BitVec 64} (h : env.load 5 0 8 = l) : emptyC.eval env = decide (l = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 5 0 8) (env.load 5 0 8))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- The slot's key `l` is register `r`'s. -/
theorem keyC_eval {l : BitVec 64} (h : env.load 5 0 8 = l) (r : Reg64) :
    (keyC r).eval env = decide (l = env.regs r) := by
  show CmpOp.apply .eq .W64 (env.load 5 0 8) (env.regs r) = _
  simp only [CmpOp.apply, low_W64, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- **The next slot**: `(q + 1) & (n - 1)`, `n` the index's slot count. -/
theorem nextS_eval {co : Co} {d : DataMem} (hco : co.At d) {q : Nat} (hq : q < co.n)
    (h12 : env.regs .r12 = BitVec.ofNat 64 q) (hax : env.regs .rax = BitVec.ofNat 64 (co.n - 1)) :
    nextS.eval env = BitVec.ofNat 64 ((q + 1) % co.n) := by
  have hn := hco.n_le
  have hn2 := hco.n_pos
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (env.regs .r12) (BitVec.ofNat 64 1))
    (env.regs .rax) = _
  simp only [BinOp.apply, low_W64, ext_W64, h12, hax, hco.n_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
    show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.mod_eq_of_lt (show q + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ co.e - 1 < 2 ^ 64 by rw [← hco.pow]; omega),
    Nat.and_two_pow_sub_one_eq_mod, ← hco.pow,
    Nat.mod_eq_of_lt (show (q + 1) % co.n < 2 ^ 64 by
      have := Nat.mod_lt (q + 1) (show 0 < co.n by omega); omega)]

/-- `setb`'s byte: `1` where the slot's exponent `e` (region `5`'s `8`) is below `MAX_CELLS`. -/
theorem smallX_eval {e : Nat} (h : env.load 5 8 4 = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    smallX.eval env = if e < 268435456 then 1#64 else 0#64 := by
  have hc : (SBool.cmp .ult .W32 (.load 5 8 4) (.lit 268435456)).eval env =
      decide (e < 268435456) := by
    show CmpOp.apply .ult .W32 (env.load 5 8 4) (BitVec.ofNat 64 268435456) = _
    rw [h, ult32 he (by decide)]
  show BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if (SBool.cmp .ult .W32 (.load 5 8 4) (.lit 268435456)).eval env = true then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hc]
  by_cases h' : e < 268435456 <;> simp only [h', decide_true, decide_false] <;> rfl

/-- The pointer's probe's test of the exponent: below `MAX_CELLS`. -/
theorem small1C_eval {e : Nat} (h : env.load 5 8 4 = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    small1C.eval env = decide (e < 268435456) := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (smallX.eval env) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0)) = _
  rw [smallX_eval h he]
  by_cases h' : e < 268435456 <;> simp only [h', decide_true, decide_false, ↓reduceIte] <;> rfl

/-- `GPow::log_miss`'s flag in AL: `None` exactly where bit `0` is clear. -/
theorem noneC_eval {r : Option Nat}
    (h : (env.regs .rax).setWidth 32 = (if r.isSome then 1 else 0)) : noneC.eval env = r.isNone := by
  have h8 : (env.regs .rax).setWidth 8 = (if r.isSome then 1#8 else 0#8) := by
    rw [← BitVec.setWidth_setWidth_of_le (env.regs .rax) (show 8 ≤ 32 by decide), h]
    split <;> rfl
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide), h8]
  cases r <;> simp only [Option.isSome_some, Option.isSome_none, Option.isNone_some,
    Option.isNone_none, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- `GPow::log_miss`'s flag in EAX: `None` exactly where it is not `1`. -/
theorem none2C_eval {r : Option Nat}
    (h : (env.regs .rax).setWidth 32 = (if r.isSome then 1 else 0)) :
    none2C.eval env = r.isNone := by
  show (!CmpOp.apply .eq .W32 (env.regs .rax) (BitVec.ofNat 64 1)) = _
  simp only [CmpOp.apply, low, Width.bits]
  rw [h]
  cases r <;> rfl

/-- The product's probe's test of the exponent: below `MAX_CELLS`. -/
theorem small2C_eval {e : Nat} (h : env.load 5 8 4 = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    small2C.eval env = decide (e < 268435456) := by
  show CmpOp.apply .eq .W32 (smallX.eval env) (BitVec.ofNat 64 1) = _
  rw [smallX_eval h he]
  by_cases h' : e < 268435456 <;> simp only [h', decide_true, decide_false, ↓reduceIte] <;> rfl

/-- A register's low 32 bits. -/
theorem trunc32_eval {r : Reg64} {v : Nat} (h : (env.regs r).toNat % 2 ^ 32 = v) :
    (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`a2 = b + o2`**, `b` and `o2` the low 32 bits of RDX and RBX. -/
theorem a2S_eval {b o : Nat} (hb : (env.regs .rdx).toNat % 2 ^ 32 = b)
    (ho : (env.regs .rbx).toNat % 2 ^ 32 = o) : a2S.eval env = BitVec.ofNat 64 (b + o) := by
  show BinOp.apply .add .W64 ((Sym.un .trunc .W32 (.reg .rdx)).eval env)
    ((Sym.un .trunc .W32 (.reg .rbx)).eval env) = _
  rw [trunc32_eval hb, trunc32_eval ho]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- **`a2` past `MAX_CELLS`**. -/
theorem bigC_eval {n : Nat} (h : a2S.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    bigC.eval env = decide (268435456 ≤ n) := by
  show ((!CmpOp.apply .ult .W64 (a2S.eval env) (BitVec.ofNat 64 268435455)) &&
    !CmpOp.apply .eq .W64 (a2S.eval env) (BitVec.ofNat 64 268435455)) = _
  rw [h, ult64 hn (by decide), eq64 hn (by decide), Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- **`a3 = fp + o3`**, `fp` at `48(%rsp)`, `o3` in `r`. -/
theorem a3S_eval {r : Reg64} {fp o : Nat} (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (hr : env.regs r = BitVec.ofNat 64 o) : (a3S r).eval env = BitVec.ofNat 64 (fp + o) := by
  show BinOp.apply .add .W64 (env.load 0 56 8) (env.regs r) = _
  rw [h0, hr]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- **`a3` below `MAX_CELLS`**. -/
theorem a3C_eval {r : Reg64} {fp o : Nat} (h0 : env.load 0 56 8 = BitVec.ofNat 64 fp)
    (hr : env.regs r = BitVec.ofNat 64 o) (hn : fp + o < 2 ^ 64) :
    (a3C r).eval env = decide (fp + o < 268435456) := by
  show CmpOp.apply .ult .W64 ((a3S r).eval env) (BitVec.ofNat 64 268435456) = _
  rw [a3S_eval h0 hr, ult64 hn (by decide)]

end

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

/-- **`p`'s upper limbs**, R15 and `96(%rsp)`'s: not both zero. -/
theorem wildC_eval [Kraken.Labels] {env : Env} {p : LeanVM.Parameters.E}
    (h15 : env.regs .r15 = BitVec.ofNat 64 p.c2.lane.toNat)
    (h104 : env.load 0 104 8 = BitVec.ofNat 64 p.c1.lane.toNat) :
    wildC.eval env = !decide (p.c1 = 0 ∧ p.c2 = 0) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (env.regs .r15) (env.load 0 104 8))
    (BitVec.ofNat 64 0)) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, h15, h104, Modes.lane_ofNat]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.or_eq_zero_iff, ← k_eq_zero, ← k_eq_zero]
  exact and_comm

/-! ## The index's length, from `Held` -/

/-- The index's tags' length (the `Mem`'s `112`): its slot count. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l112 [Host] {c : Ctx} {s : LS} {L : Nat}
    {m : MachineData} (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    (c.env m ex ro ret).load 2 112 8 = BitVec.ofNat 64 s.mem.g.index.slots.size := by
  have hw := h.held.idx.2.1.2.2.1
  refine E3.mem_load ?_
  rwa [ma_add, ma_add] at hw

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
