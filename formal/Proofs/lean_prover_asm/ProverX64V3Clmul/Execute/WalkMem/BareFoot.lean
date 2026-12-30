module

public import ProverX64V3Clmul.Execute.WalkMem.BareAt
public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
public import ProverX64V3Clmul.Execute.SegWalk.Sites
import ProverAsm.Heavy

/-!
# The sites of a program without functions and lines (x86-64)

`bare_noLong`: they are 40 bytes, so no long name is in them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (NoLong sitesFoot)

public section

variable {d : DataMem} {p : BitVec 64}

/-- **The sites are the 40 bytes from `32`.** -/
theorem BareAt.foot (h : BareAt d p) {q : BitVec 64} (hq : sitesFoot d p q) : ∃ j < 40, q = p + 32#64 + BitVec.ofNat 64 j := by
  rcases hq with hq | ⟨fp, fl, lp, ll, -, hfl, -, hll, hq⟩
  · exact hq
  obtain rfl : fl = 0 := hfl.2.symm.trans h.1.2
  obtain rfl : ll = 0 := hll.2.symm.trans h.2.2
  rcases hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩ <;> omega

/-- **No long name is in them.** -/
theorem bare_noLong (h : BareAt d p) : NoLong (sitesFoot d p) := fun a n _ hX ↦ by
  by_contra hn
  obtain ⟨j, hj, e⟩ := h.foot (hX 0 (by omega))
  obtain ⟨j1, hj1, e1⟩ := h.foot (hX (40 - j) (by omega))
  rw [show a = p + 32#64 + BitVec.ofNat 64 j by rw [← e]; simp, BitVec.add_assoc (p + 32#64), ← BitVec.ofNat_add, Nat.add_sub_cancel' hj.le] at e1
  have := congrArg BitVec.toNat (BitVec.add_right_inj (p + 32#64) |>.mp e1)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.bare_noLong
