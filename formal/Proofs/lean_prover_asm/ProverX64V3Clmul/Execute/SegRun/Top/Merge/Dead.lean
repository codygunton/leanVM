module

public import Elf.X64.Sym.Mem

/-!
# The merge's first half in `segments::run` (x86-64): its panics are dead

The panics the first half's walks reach, each refuted from the ghosts' facts:

- `4958` (`bounds[j + 1]` past the end): its condition is `j = L` (the frame's words `240` and
  `424`, ghosts `128` and `132`), false for `j < L` (`dead4958`);
- `5094` (a cell's page past the pages, in the seeds' check and the deltas): the cell `x`, a
  `u32`, is below `used` (ghost `64`) but its page `x >> 16` is not below the pages' count (ghost
  `66`), false for `used ≤ PAGE · pages` (`dead5094`).

The lemmas are about plain values, in a module that does not import `SegRun.Top.Cuts`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- Two numbers below `2 ^ 64` that differ are different words. -/
theorem ofNat_ne_of_lt {j L : Nat} (h : j < L) (hL : L < 2 ^ 64) :
    BitVec.ofNat 64 j ≠ BitVec.ofNat 64 L := by
  intro e
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h hL),
    Nat.mod_eq_of_lt hL] at e'
  exact Nat.ne_of_lt h e'

/-- **Panic `4958` is dead**: `j = L` is false for `j < L`. -/
theorem dead4958 [Kraken.Labels] {env : Env} {j L : Nat}
    (h128 : env.vars 128 = BitVec.ofNat 64 j) (h132 : env.vars 132 = BitVec.ofNat 64 L)
    (hjL : j < L) (hL : L < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var 128) (.var 132)).eval env = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h128, h132, beq_eq_false_iff_ne]
  exact ofNat_ne_of_lt hjL hL

/-- A loaded `u32` is below `2 ^ 32`. -/
theorem load4_lt [Kraken.Labels] (env : Env) (r o : Nat) : (env.load r o 4).toNat < 2 ^ 32 := by
  unfold Env.load
  generalize hl : ((List.range 4).map fun i =>
    (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) = l
  have hlen : l.length = 4 := by rw [← hl]; simp
  have h1 := toNat_ofInt_ofBytes l (by omega)
  have h2 := (ofBytes_nonneg_lt l).2
  rw [hlen, show (2 : Int) ^ (8 * 4) = 4294967296 from rfl] at h2
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
  omega

/-- The page of a `u32` cell `x` below `used ≤ PAGE · pages` is below the pages. -/
theorem page_lt {x u pg : Nat} (hxu : x < u) (hu : u ≤ 65536 * pg) :
    x / 65536 < pg := by
  omega

/-- **Panic `5094` is dead**: a cell `x` (a `u32`) below `used` (ghost `64`) has its page
`x >> 16` below the pages' count (ghost `66`) when `used ≤ PAGE · pages`. -/
theorem dead5094 [Kraken.Labels] {env : Env} {x : Sym} (hx : (x.eval env).toNat < 2 ^ 32)
    (hu : (env.vars 64).toNat ≤ 65536 * (env.vars 66).toNat)
    (hlt : ((SBool.cmp .ult .W64 (.var 64) x).or (SBool.cmp .eq .W64 (.var 64) x)).eval env =
      false) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 x (.lit 16)) (.var 66)).eval env = true := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64] at hlt ⊢
  rw [Bool.or_eq_false_iff] at hlt
  generalize x.eval env = a at hx hlt ⊢
  generalize env.vars 64 = u at hu hlt
  generalize env.vars 66 = pg at hu ⊢
  obtain ⟨h1, h2⟩ := hlt
  have h1' : ¬ u.toNat < a.toNat := fun h ↦ by simp [BitVec.ult, h] at h1
  have h2' : u.toNat ≠ a.toNat := fun h ↦ by simp [BitVec.eq_of_toNat_eq h] at h2
  have hau : a.toNat < u.toNat := by omega
  have hsc : shiftCount Width.W32 (BitVec.ofNat 64 16) = 16 := rfl
  rw [hsc]
  have hlow : (low .W32 a).toNat = a.toNat := by
    rw [low, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hx
  have hdiv : a.toNat / 2 ^ 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  have hv : (ext .W32 ((low .W32 a).ushiftRight 16)).toNat = a.toNat / 65536 := by
    rw [ext, BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, hlow,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt hdiv
  have hlt : (ext .W32 ((low .W32 a).ushiftRight 16)).toNat < pg.toNat := by
    rw [hv]
    exact page_lt hau hu
  simpa [BitVec.ult] using hlt

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
