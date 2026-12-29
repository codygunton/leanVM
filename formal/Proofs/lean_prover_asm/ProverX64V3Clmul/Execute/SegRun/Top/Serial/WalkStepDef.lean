module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverAsm.Layout.X64.Build.Size.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.CallPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.BackPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCallDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB

/-!
# Part of `WalkStep` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep`:
`inLim_win`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region} {tb tb' : Option GPowHdr}
  {d d1 : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {stop : ProverAsm.Model.Execute.Stop} {m m1 : MachineData}

omit [Host] in
/-- A byte of a window of a region is in the window's range. -/
theorem inLim_win {E : Env} {k : Nat} {b : BitVec 64} {sz o n : Nat} {a : BitVec 64}
    (hr : E.regions[k]? = some (b, sz)) (hnw : NoWrap b sz) (hon : o + n ≤ sz)
    (h : InRange (b + BitVec.ofNat 64 o) n a) {lim : List (Nat × Nat × Nat)}
    (hm : (k, o, o + n) ∈ lim) : InLim E lim a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  unfold NoWrap at hnw
  have hlt : b.toNat + o < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) hnw
  have e := toNat_add_ofNat b o hlt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by
    rw [e, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hon _) hnw), e] at h
  refine ⟨_, hm, b, sz, hr, h.1, ?_⟩
  show a.toNat < b.toNat + (o + n)
  rw [← Nat.add_assoc]
  exact h.2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
