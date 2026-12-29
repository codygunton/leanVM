module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MidDef

/-!
# The merge in `segments::run` (x86-64): `end`'s `fp` and `next_free` in the frame

`Prediction::start(b)` (`segments.rs:372`) is computed at the start check (`2437`): its `fp` goes to
the frame's word `684`, its `next_free` to `944`. The merge's end (`3551`) moves both into the run
(`segments.rs:441-442`). `EndW` says so; it holds from `bcmp`'s return on.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Model.Segments (Prediction Arg)

public section

/-- **`end`'s `fp` and `next_free`** (`end = Prediction::start(b)`), at the frame's words `684` and
`944`, four bytes each. -/
@[expose] def EndW [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (b : Nat) (d : DataMem) : Prop :=
  WordAt d (c.R + 684#64) 4 (p.start b).fp ∧ WordAt d (c.R + 944#64) 4 (p.start b).nextFree

/-- `EndW` where the frame's two words are the same. -/
theorem EndW.agree [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {b : Nat} {d d' : DataMem}
    (h : EndW c p b d)
    (hfr : ∀ u, (684 ≤ u ∧ u < 688) ∨ (944 ≤ u ∧ u < 948) →
      d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u)) :
    EndW c p b d' :=
  ⟨WordAt.of_agree h.1 fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr (684 + i) (by omega),
    WordAt.of_agree h.2 fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr (944 + i) (by omega)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
