module

public import ProverAsm.Runtime.X64.LoneDisp
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s closure on the caller's thread

With fewer than two tasks or one thread, `transform` calls the closure itself, with all tasks as one claim. The claim's
segments make one run of the program (`LocalJob.lone`). There is no pool.

- `lone_last`: the claim from the closure's entry to its return (`LoneEnd`), given its last run.
- `lone_lanes`, `lone_win`: the same from the placed code, for a pass that stages a lane-major message and for a pass
  with its source in the window.
- `GJob.whole`: the claim of all tasks writes each byte of the window.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

/-- **The claim of all tasks writes the whole window.** -/
theorem GJob.whole {κ : SrcKind} {y : GJob κ} {n b : Nat} (hn : ∀ b < y.winLen, y.task b < n) (hb : b < y.winLen) :
    y.W ⟨0, n, 0⟩ (y.w + BitVec.ofNat 64 b) :=
  ⟨b, hb, rfl, Nat.zero_le _, hn b hb⟩

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {e : MachineData} {k ka kf kr : Nat} {κ : SrcKind} {y : GJob κ}

/-- **The closure's claim of all tasks on the caller's thread**, given its last run. -/
theorem lone_last (L : LoneLib rt (tbs 0)) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hT : LastRun k (loneDisp rt S tbs off job cell σ lines e) y)
    (h : Site (loneDisp rt S tbs off job cell σ lines e) y)
    (hG : GrowOk (loneDisp rt S tbs off job cell σ lines e) y) (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, job.tasks, 0⟩ e) (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q →
      ¬ InRange y.w y.winLen q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e) T y.W
      (y.Q e.dmem) ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  LocalJob.lone (c := ⟨0, job.tasks, 0⟩) (m0 := e) (localJob_of_last hk hkr hka hkf hT h hG fun _ hs => hs) rfl L
    h.ok (fun _ hs => hs) ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩ hpre rfl (fun hx => hx.elim) rfl h0 ht
    fun w hw hn q hq =>
      ⟨fun hx => (hoff w hw hn q hq).1 hx.win, (hoff w hw hn q hq).2⟩

variable {ks kl k0 k1 k2 kt : Nat}

/-- **The claim of all tasks of a pass that stages a lane-major message**, from the placed code. -/
theorem lone_lanes {y : GJob} (P : NumPlaced ks kl k0 k1 k2 kt) (L : LoneLib rt (tbs 0))
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hL : LaneOk y)
    (htk : job.tasks = y.gp.step / 8) (h : Site (loneDisp rt S tbs off job cell σ lines e) y)
    (hG : GrowOk (loneDisp rt S tbs off job cell σ lines e) y) (hroom : rt.budget + 2384 ≤ S) (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, job.tasks, 0⟩ e) (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q →
      ¬ InRange y.w y.winLen q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e) T y.W
      (y.Q e.dmem) ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  lone_last L hk hkr hka hkf (fun _ _ _ _ _ _ hco St A ht hg hpl hh =>
    task_run hk (P.loopCalls hk (Nat.le_refl _)) h hG hL htk hroom (fun _ hs => hs) hco St A ht hg hpl hh) h hG hpos
      hpre h0 ht hoff

/-- **The claim of all tasks of a pass on the window**, from the placed code. -/
theorem lone_win [κ.Win] (P : NumPlaced ks kl k0 k1 k2 kt) (L : LoneLib rt (tbs 0))
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {N0 : Nat} (hN : 1824 ≤ N0)
    (h : SrcSite (loneDisp rt S tbs off job cell σ lines e) y N0) (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, job.tasks, 0⟩ e) (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q →
      ¬ InRange y.w y.winLen q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e) T y.W
      (y.Q e.dmem) ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  lone_last L hk hkr hka hkf (src_last_run hk (task_runs hk (P.wide hN)) h) h.site h.grow hpos hpre h0 ht hoff

end

end

#guard_axioms lone_lanes
#guard_axioms lone_win

end ProverX64V3Clmul.Ntt.GatheredRun
