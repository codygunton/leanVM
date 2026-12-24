module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' checks

The values the modes' walks compute and test, from the environment's words:

- `trunc32_eval`: a register's low 32 bits, of a `u32` cell;
- `usedLe_eval`: `cmp t, used` (`jbe`), `used ≤ t`;
- `modeByte_eval`: the mode's byte at `448(%rsp)` against a literal.

And the model's `Cell` mode by the handler's checks (`derefCell_link`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (Mem)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- A register's low 32 bits, of a value below `2^32`. -/
theorem trunc32_eval {r : Reg64} {a : Nat} (h : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs r)).toNat = _
  rw [h]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The check `used ≤ t`** (`cmp t, 736(%r11)`; `jbe`), `used` the `Mem`'s word at `736`. -/
theorem usedLe_eval {t : Sym} {u a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 u)
    (ht : t.eval env = BitVec.ofNat 64 a) (hu64 : u < 2 ^ 64) (ha64 : a < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 (.load 2 736 8) t) (.cmp .eq .W64 (.load 2 736 8) t)).eval env =
      decide (u ≤ a) := by
  have e1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u < a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt ha64]
  have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u = a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [E1.toNat_ofNat_lt hu64, E1.toNat_ofNat_lt ha64] at this
    · rintro rfl; rfl
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) (t.eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) (t.eval env)) = _
  rw [hu, ht, e1, e2, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  omega

/-- **The mode's byte** at `448(%rsp)` (region `0`'s `456`) against `v`. -/
theorem modeByte_eval {b v : Nat} (h : env.load 0 456 1 = BitVec.ofNat 64 b) (hb : b < 256)
    (hv : v < 256) :
    (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 0 456 1))) (.lit v)).eval
      env = decide (b = v) := by
  show CmpOp.apply .eq .W32 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.zext .W8) .W32
    (env.load 0 456 1))) (BitVec.ofNat 64 v) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, low, ext, Width.bits] at this
    omega
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, low, ext, Width.bits]
    omega

end

/-! ## The model's `Cell` mode -/

variable {T : Type}

/-- A cell at or past `used` is not written. -/
theorem isWritten_of_ge {m : Mem T} {a : Nat} (h : m.used ≤ a) : m.isWritten a = false := by
  simp only [Mem.isWritten, Mem.covered, show ¬ a < m.used by omega, ↓reduceIte]

/-- **Neither cell covered**: `link`. -/
theorem derefCell_link {m : Mem T} {a2 a3 : Nat} (h2 : m.isWritten a2 = false)
    (h3 : m.isWritten a3 = false) : m.derefCell a2 a3 = .ok (m.link a2 a3) := by
  simp only [Mem.derefCell, h2, h3, Bool.false_eq_true, ↓reduceIte]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
