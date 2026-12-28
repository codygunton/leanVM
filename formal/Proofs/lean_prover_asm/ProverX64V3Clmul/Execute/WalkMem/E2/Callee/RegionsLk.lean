module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldLk
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions
public import ProverX64V3Clmul.Execute.WalkMem.MemCallLk

/-!
# The `Mem`'s regions around a call on its g-power table (x86-64)

A call on the `Mem`'s g-power table (`GPow::log_miss`, `GPow::extend`, `heap_base::<Mem>`) changes
the table's 648 bytes at `ma + 48` and its blocks. What the bridges (`E2/Callee/Bridge.lean`) need
of the other regions:

- `MemHdrs.base`: the `Mem`'s blocks but the table's, so that `hm.blocks x = hm.base x ++ hm.gh.blocks x.g`;
- `handed_apart`: a block a call handed out is apart from a region of bytes it could not take;
- `Moved.apart`, `offTable_step`: the table's new blocks, and `TABLE`'s, apart from such a region;
- `MemHeld.gpow_off`: the bytes of the `Mem`'s other regions are not the table's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off not_both_off)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow babyTable)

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

section

variable {n : Nat} {σ σ' : RtState} {m m' : MachineData}

end

/-! ## The `Mem`'s regions but the table -/

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
