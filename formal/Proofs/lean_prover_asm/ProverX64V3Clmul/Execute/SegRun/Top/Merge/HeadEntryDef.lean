module

public import ProverX64V3Clmul.Execute.SegRun.Top.BridgeDef

/-!
# Part of `HeadEntry` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry`:
`apart_swap`, `apart_win`, `noWrap_win`, `win_toNat`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

public section

/-- A window's start, in a non-wrapping range. -/
theorem win_toNat {x : BitVec 64} {n off : Nat} (hnw : NoWrap x n) (h : off < n) :
    (x + BitVec.ofNat 64 off).toNat = x.toNat + off :=
  toNat_add_ofNat x off (by unfold NoWrap at hnw; omega64)

/-- A window of a range does not wrap. -/
theorem noWrap_win {x : BitVec 64} {n off m : Nat} (hnw : NoWrap x n) (hm : 0 < m)
    (h : off + m ≤ n) : NoWrap (x + BitVec.ofNat 64 off) m := by
  have e := win_toNat hnw (show off < n by omega)
  unfold NoWrap at hnw ⊢
  rw [e]
  omega64

/-- A window of a range apart from `y` is apart from `y`. -/
theorem apart_win {x y : BitVec 64} {n off m k : Nat} (hnw : NoWrap x n) (hm : 0 < m)
    (h : off + m ≤ n) (hap : Apart x n y k) : Apart (x + BitVec.ofNat 64 off) m y k := by
  have e := win_toNat hnw (show off < n by omega)
  unfold Apart at hap ⊢
  rw [e]
  omega

/-- `Apart` both ways. -/
theorem apart_swap {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
