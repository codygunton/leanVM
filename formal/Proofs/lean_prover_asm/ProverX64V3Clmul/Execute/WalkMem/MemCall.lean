module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.WalkMem.Acc
public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s handlers: the loop's state after a call on the `Mem` (x86-64)

A handler calls the `Mem`'s functions (`Mem::grow`, `Mem::spread`, `Mem::link`, `Mem::conflict`,
and the g-power table's `GPow::extend`, `GPow::log_miss`, `Index::insert`) by MemCallees' contracts
(`WalkMem/Callees.lean`): from `On.memCallPre`, a call returns in `MemCallPost`, the `Mem` in
memory as `MemHeld`. `Held.of_call` puts the loop's `Held` back together: the new `Mem` and its
blocks, the runtime's new state and `TABLE`, the rest of the loop's objects where memory agrees.

The argument is about the regions: the loop's regions are the others (`others`: the frame, the
result, the `Run`, the `Vec<Lanes>` and the other blocks) and the `Mem`'s (`memRegions`), up to
order (`regions_perm`). A new block of the `Mem`'s, or of `TABLE`'s, is fresh: each of its bytes
was the runtime's, unmapped or an old block's of the `Mem`'s (`apart_of_fresh`), so it is apart
from every region that had none of those (`Safe`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

open ProverX64V3Clmul.Hints (GPowHdr tableNew TableStep OffTable TableMem tableLabel tableBytes
  lookupLabels vtableLabel)

open ProverAsm.Model.Hints (GPow babyTable)

open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- The loop's regions besides the `Mem`'s: the frame, the result, the `Run`, the `Vec<Lanes>`'s
header, the blocks besides the `Mem`'s. -/
def others (c : Ctx) (s : LS) : List Region :=
  [c.frameReg, (c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++ s.otherBlocks

/-- **A safe region** in `d` for the runtime at `σ`: not wrapping, not empty, each byte data
memory, not the runtime's and not `G`'s. -/
def Safe (σ : RtState) (d : DataMem) (G : BitVec 64 → Prop) (r : Region) : Prop :=
  NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ G q

end

public section

variable {d d' : DataMem}

section

variable [Host] {c : Ctx} {s : LS}

/-! ## The loop's state after a call on the `Mem` -/

open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt isNone_of_kept
  not_isNone_of_isSome)

open ProverX64V3Clmul.Execute.SegWalk (handed_byte)

/-- The loop's stack in numbers: the callees' `S + 8` bytes below `R`, the frame above it. -/
theorem On.stackN {L : Nat} {m : MachineData} (h : On c s L m) :
    c.S + 8 ≤ c.R.toNat ∧ c.R.toNat + 2688 ≤ 2 ^ 64 := by
  have hT := h.rt.1.1
  rw [h.rsp] at hT
  have hw := h.frame_noWrap
  unfold NoWrap at hw
  rw [toNat_sub_of_le (S := 8) (by omega)] at hw
  have hfb : frameBytes = 2696 := rfl
  omega

end

end

end ProverX64V3Clmul.Execute.WalkMem
