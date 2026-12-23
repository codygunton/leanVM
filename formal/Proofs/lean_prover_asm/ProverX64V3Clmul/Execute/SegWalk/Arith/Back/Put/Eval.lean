module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the code's values

The values the walks compute from the ghosts, as numbers, where they differ from `Arith/Put/`'s
(`Arith.Put.Eval`): the code reads `t` as `u32`s (`movl %ebx, %eax`), so `t`'s low half
(`tLo_eval`, `trunc_eval`), `t + 1` (`t1_eval`), `ensure`'s new `used` (`usedB_eval`), the page's
index and the cell's offset in its page (`idxB_eval`, `offB_eval`), the page table's bound
(`idxLt_eval`) and the not-own flag (`flagB_low`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (eq64)

public section

variable [Kraken.Labels] {env : Env}

/-- **A ghost's low half**, a `u32`. -/
theorem trunc_eval {j c : Nat} (h : env.vars j = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.un .trunc .W32 (.var j)).eval env = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.vars j)).toNat = _
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, h]
  rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]

/-- **`t`'s low half** (`movl %ebx, %eax`). -/
theorem tLo_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    tLo.eval env = BitVec.ofNat 64 c :=
  trunc_eval h hc

/-- **`t + 1`.** -/
theorem t1_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    t1.eval env = BitVec.ofNat 64 (c + 1) := by
  have e : t1.eval env = Arith.Put.ac1'.eval env := by
    show BinOp.apply .add .W64 (tLo.eval env) _ = BinOp.apply .add .W64 (env.vars 33) _
    rw [tLo_eval h hc, h]
  rw [e]
  exact Arith.Put.add1_eval h (by omega)

/-- **`ensure`'s new `used`**: `max used (t + 1)`. -/
theorem usedB_eval {c u : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h44 : env.vars 44 = BitVec.ofNat 64 u) (hc : c < 2 ^ 32) (hu : u < 2 ^ 64) :
    usedB.eval env = BitVec.ofNat 64 (max u (c + 1)) := by
  show (if ((CmpOp.apply .ult .W64 (t1.eval env) (env.vars 44)) = false &&
      (CmpOp.apply .eq .W64 (t1.eval env) (env.vars 44)) = false) then t1.eval env
    else env.vars 44) = _
  rw [t1_eval h33 hc, h44, ult_ofNat (by omega) hu, eq64 (by omega) hu]
  by_cases h1 : c + 1 < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : c + 1 = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ c + 1)]

/-- **The page's index** `t >> 16` (`movl %eax, %ecx; shrl $16, %ecx`), RAX `t`. -/
theorem idxB_eval {c : Nat} (h : env.vars 49 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    idxB.eval env = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.var 49)).eval env)
    (BitVec.ofNat 64 16)).toNat = _
  rw [trunc_eval h hc]
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  simp only [BinOp.apply, h16, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 16).toNat = x.toNat / 65536 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The page table's bound**: `t >> 16 < n`. -/
theorem idxLt_eval {c n : Nat} (h49 : env.vars 49 = BitVec.ofNat 64 c)
    (h46 : env.vars 46 = BitVec.ofNat 64 n) (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 idxB (.var 46)).eval env = decide (c / 65536 < n) := by
  show CmpOp.apply .ult .W64 (idxB.eval env) (env.vars 46) = _
  rw [idxB_eval h49 hc, h46, ult_ofNat (by omega) hn]

/-- **The cell's offset in its page** `32 · (t mod 2^16)` (`movzwl %ax, %eax; shll $5, %eax`). -/
theorem offB_eval {c : Nat} (h : env.vars 49 = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    offB.eval env = BitVec.ofNat 64 (32 * (c % 65536)) := by
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := rfl
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (env.vars 49))
    (BitVec.ofNat 64 5)).toNat = _
  rw [h]
  simp only [BinOp.apply, UnOp.apply, h5, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt hc, toNat_ofNat_lt (show 32 * (c % 65536) < 2 ^ 64 by omega)]
  omega

/-- **The not-own flag** (`seta %r8b; orb %cl, %r8b`, stored as `movl %r8d`): its low byte set
exactly when `t` is not in the second own range. -/
theorem flagB_low {c lo hi : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h42 : env.vars 42 = BitVec.ofNat 64 lo) (h43 : env.vars 43 = BitVec.ofNat 64 hi)
    (hc : c < 2 ^ 32) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    ((Sym.un .trunc .W32 flagB).eval env).setWidth 8 =
      if decide (lo ≤ c) && decide (c < hi) then 0#8 else 1#8 := by
  have e := Arith.Put.outFlag_low (.reg .r8) (.reg .rcx) h33 h42 h43 hc hlo hhi
  rw [← e]
  show (UnOp.apply .trunc .W32 (flagB.eval env)).setWidth 8 = (flagB.eval env).setWidth 8
  simp only [UnOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 8 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
    Nat.mod_mod_of_dvd _ (show 2 ^ 8 ∣ 2 ^ 32 from Nat.pow_dvd_pow 2 (by decide))]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
