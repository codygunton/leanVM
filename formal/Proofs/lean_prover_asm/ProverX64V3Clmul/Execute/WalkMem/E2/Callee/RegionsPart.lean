module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldMore
public import ProverX64V3Clmul.Execute.WalkMem.E5.ReadPart
public import ProverX64V3Clmul.Execute.WordDef
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Hints.Dlog.EndsDef

/-!
# Part of `Regions` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions`:
`not_apart_self`, `apart_of_bytes`, `inRange_add_ofNat`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints

public section

/-- A region apart from itself is empty. -/
theorem not_apart_self {b : Region} (hb : 0 < b.2) (h : Apart b.1 b.2 b.1 b.2) : False := by
  unfold Apart at h; omega

/-- The byte at offset `i < n` of a range. -/
theorem inRange_add_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  show (a + BitVec.ofNat 64 i - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **Two nonempty ranges without a common byte are apart.** -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · exact h b (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)
  · exact h a (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
