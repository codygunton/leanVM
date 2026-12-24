module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Gen

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s observes: the leaves' tests

The tests an observe's walks branch on, as the model's: the second own range (`bl_eval`, BL),
BL's test (`blv_eval`), the state byte (`state_eval`), the events full (`full_eval`), the next
segment's first frame (`next_eval`); `inRange_eq`, `own_eq`: the model's ranges as numbers.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (CellState)

public section

theorem inRange_eq (r : Nat × Nat) (c : Nat) :
    inRange r c = (decide (r.1 ≤ c) && decide (c < r.2)) := by
  unfold inRange
  have e1 : Nat.ble r.1 c = decide (r.1 ≤ c) := by
    cases h : Nat.ble r.1 c <;> simp_all [Nat.ble_eq]
    exact Nat.lt_of_not_le fun h' ↦ by simp [Nat.ble_eq_true_of_le h'] at h
  have e2 : Nat.blt c r.2 = decide (c < r.2) := by
    cases h : Nat.blt c r.2 <;> simp_all [Nat.blt_eq]
    exact Nat.le_of_not_lt fun h' ↦ by rw [(Nat.blt_eq ▸ h' : Nat.blt c r.2 = true)] at h; cases h
  rw [e1, e2]

/-- `own` of a cell outside the first own range: the second's test. -/
theorem own_eq {s : SegMem GPow} {c : Nat} (h : inRange s.seg.own.1 c = false) :
    s.own c = (decide (s.seg.own.2.1 ≤ c) && decide (c < s.seg.own.2.2)) := by
  simp [SegMem.own, h, inRange_eq]

theorem lt32_of_word4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) :
    v < 2 ^ 32 := lt_of_lt_of_eq (wordAt_lt h) (by norm_num)

section
variable [Kraken.Labels] {env : Env}

/-- **BL's second-range test** (`.LBB520_827`): BL not `1` exactly when the cell is in the
second own range `[lo, hi)`. -/
theorem bl_eval {x c lo hi : Nat} (hx : Lo32 (env.vars x) c) (ra : Sym)
    (hlo : (Sym.load 1 232 4).eval env = BitVec.ofNat 64 lo)
    (hhi : (Sym.load 1 236 4).eval env = BitVec.ofNat 64 hi) (hlo' : lo < 2 ^ 32)
    (hhi' : hi < 2 ^ 32) :
    (SBool.not (.cmp .eq .W8 (blS x ra) (.lit 1))).eval env =
      (decide (lo ≤ c) && decide (c < hi)) := by
  have h := blS_low hx ra hlo hhi hlo' hhi'
  simp only [SBool.eval, CmpOp.apply]
  rw [h]
  simp only [Sym.eval]
  generalize (decide (lo ≤ c) && decide (c < hi)) = P
  cases P <;> decide

/-- **BL's flag test** (`testb %bl, %bl`), BL a ghost. -/
theorem blv_eval {j : Nat} {f : Bool} (hr : low .W8 (env.vars j) = if f then 1#8 else 0#8) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.var j)) (.lit 0)).eval env = !f := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_ext, hr]
  cases f <;> decide

/-- BL's byte from the second range's test. -/
theorem bl_low {x c lo hi : Nat} (hx : Lo32 (env.vars x) c) (ra : Sym)
    (hlo : (Sym.load 1 232 4).eval env = BitVec.ofNat 64 lo)
    (hhi : (Sym.load 1 236 4).eval env = BitVec.ofNat 64 hi) (hlo' : lo < 2 ^ 32)
    (hhi' : hi < 2 ^ 32) :
    low .W8 ((blS x ra).eval env) =
      if !(decide (lo ≤ c) && decide (c < hi)) then 1#8 else 0#8 := by
  rw [blS_low hx ra hlo hhi hlo' hhi']
  generalize (decide (lo ≤ c) && decide (c < hi)) = P
  cases P <;> rfl

end

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
