module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
import ProverAsm.Heavy

/-!
# The links' static empty group along `segments::run` (x86-64)

`ExecOnce.LinksStatic`: a links' table with no bucket has hashbrown's static group. `walk::<Mem>`'s contract keeps the group of such a table
(`WalkMem.LinksKept`), and so does each step that leaves the `Mem`'s bytes alone; so the fact stays (`LinksStatic.kept`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (LinksKept memBytes)

public section

section
variable [Kraken.Labels] {ma : BitVec 64} {d d' : DataMem}

omit [Kraken.Labels] in
/-- The two words of the links' table are the same. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.LinksKept.of_words
    (h : ∀ i, 696 ≤ i → i < 712 → d'.get? (ma + BitVec.ofNat 64 i) = d.get? (ma + BitVec.ofNat 64 i)) : LinksKept ma d d' := linksKept_of fun i hi ↦ by
  rw [show ma + 696#64 + BitVec.ofNat 64 i = ma + BitVec.ofNat 64 (696 + i) by rw [BitVec.add_assoc, BitVec.ofNat_add]]
  exact h _ (by omega) (by omega)

omit [Kraken.Labels] in
/-- The `Mem`'s bytes are the same. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.LinksKept.of_same (h : ∀ q, InRange ma memBytes q → d'.get? q = d.get? q) : LinksKept ma d d' :=
  .of_words fun _ _ hi ↦ h _ (ProverX64V3Clmul.Hints.inRange_off0 (Nat.lt_trans hi (show 712 < 768 by decide)))

end

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {q : BitVec 64}

omit [Host] in
theorem mem_obj [Kraken.Labels] (c : Ctx) : (c.ma, memBytes) ∈ objRegions c := by simp [objRegions]

/-- **A byte of the `Mem`'s** is safe, and in no block of the call's. -/
theorem Sofar.mem_byte (hL : Layout c) (so : Sofar c σ lv tb d) (hq : InRange c.ma memBytes q) : Safe c σ d q ∧ ∀ b ∈ lv, ¬ InRange b.1 b.2 q :=
  ⟨so.obj_safe hL (mem_obj c) hq, fun b hb h ↦ ProverAsm.Commit.X64.not_inRange_of_apart' (so.objsLive _ (mem_obj c) b (so.live_of_lv hb))
    (hL.objs_noWrap _ (mem_obj c)) (so.apart.2.2 b (so.live_of_lv hb)).2.1 hq h⟩

/-- The walks' result is none of the `Mem`'s. -/
theorem Layout.res_mem (hL : Layout c) (h : InRange c.res 104 q) : ¬ InRange c.ma memBytes q := fun hq ↦
  ProverAsm.Commit.X64.not_inRange_of_apart' (hL.apart 1 3 (c.res, 104) (c.ma, 768) (by decide) (by decide) rfl rfl)
    (hL.noWrap (c.res, 104) (by simp [baseRegions])) (hL.objs_noWrap _ (mem_obj c)) h hq

end

end ProverX64V3Clmul.Execute.SegRun.Top
