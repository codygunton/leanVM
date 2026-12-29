module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStepDef
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeDef

/-!
# Part of `Own` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own`:
`frame_notCallee`, `frame_in`, `inRange_base_add`, `calleeRet_le`, `frame_win_in`, `ownToNat_add`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

public section

/-- `a + k`, not wrapping. -/
theorem ownToNat_add {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h), Nat.mod_eq_of_lt h]

/-- The callee's stack and its return address end at the caller's: `F` the caller's frame and the callee's stack `W`
(`segRunFrame_eq`), below the bound `N`. -/
theorem calleeRet_le {r s F W N : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) (h2 : r + 8 ≤ N) :
    r - (s + F) + (s + W + 8) ≤ N := by
  omega

/-- The byte `b + i` is one of the `n` from `b`, `i < n`. -/
theorem inRange_base_add {b : BitVec 64} {n i : Nat} (h : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

end

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}

/-- **The frame's byte `R + o`** (`o < 2448`) is in region `0` (`R - 8`, `2456` bytes). -/
theorem frame_in (o : Nat) (ho : o < 2448) :
    InRange (c.R - 8#64) 2456 (c.R + BitVec.ofNat 64 o) := by
  rw [← Merge.frame_add c o]
  exact inRange_base_add (by omega)

/-- **A window of the frame from `R` on** is in region `0`. -/
theorem frame_win_in {o n : Nat} (hon : o + n ≤ 2448) {q : BitVec 64}
    (hq : InRange (c.R + BitVec.ofNat 64 o) n q) : InRange (c.R - 8#64) 2456 q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame_in _ (by omega)

/-- **The frame's byte `R + o`** is off the callee's stack and its return address (RSP `R - 8`). -/
theorem frame_notCallee {d : DataMem} (h : Sofar c σ lv tb d) {m : MachineData}
    (hrsp : rspOf m = c.R - 8#64) {o : Nat} (ho : o < 2448) :
    ¬ scratchRet m (c.S + WalkMem.walkFrame) (c.R + BitVec.ofNat 64 o) := fun hs ↦ by
  obtain ⟨hsb, -, hR, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  have hw : c.sb.toNat + (c.S + WalkMem.walkFrame + 8) ≤ 2 ^ 64 := by
    rw [hsb]
    exact calleeRet_le (s := c.S) (F := segRunFrame) (W := WalkMem.walkFrame) hn h1 h2
  have hr : c.R.toNat + o < 2 ^ 64 := by
    clear hs
    rw [hR]
    omega64
  unfold scratchRet at hs
  rw [hrsp, c.callStk_base] at hs
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw, hsb, ownToNat_add hr, hR] at hs
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
