module

public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.E3Facts
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall

/-!
# `segments::run`'s serial part (x86-64): a call of `walk::<Mem>` between two templates

`walk_call`: from the leaf of a walk at a template that calls `walk::<Mem>` with the objects, the
result at body `1024` and the stop at `1744`, to the template at its return, with `Walked` (the
objects at the model's state, `segments::run`'s precondition there), or the run stops. The callee
writes the result's window, the objects, the objects' blocks and `TABLE`'s memory; the template's
other regions are static (`serial_static`), so the call keeps them.

`TableOff`: neither the pool's environment nor the plan's first word reads `TABLE`'s memory. The loop
carries it (`Walked.tableOff`). OPEN at the entry; producer: `execute_once`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region InRegions)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt inRange_off0)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)

open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region} {tb tb' : Option GPowHdr}
  {d d1 : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {stop : ProverAsm.Model.Execute.Stop} {m m1 : MachineData}

/-! ## The call -/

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
