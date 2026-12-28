module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RunIn
public import ProverX64V3Clmul.Execute.SegRun.Args.Spec
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Claim
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.OutDrop
public import ProverX64V3Clmul.DropGlue.RunVec2

/-!
# The segment worker's callees in a run (x86-64): `Prediction::args` and the output's drop

- `args_e`, `args_callee`: `ArgsE`, on the C library's contracts of the run, its only stop an allocation failure;
- `outDrop_e`: `OutDropE` at the worker's kit, on `free`'s contract.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {ρ : RunCfg} {S : Nat}

/-- **`Prediction::args` in the run `ρ`**, on the contract of the seeds' `reserve_rehash` in it. -/
theorem args_eOf {k : Nat} (hp : Placed PredictionArgs.code k) (hρ : ρ.Acc) (hre : Args.SeedsReserveFor ρ (fun _ ↦ True) ρ.rt S) : ArgsE ρ ρ.rt S :=
  fun σ p hc hd ha m0 ⟨h, hI⟩ ↦ Args.args_run (c := ⟨ρ, ρ.rt, S, σ, p, hc, hd, ha, m0⟩) hp
    { h with
      rtE := rfl, stkE := hI.stk, outE := hI.out, predE := hI.pred, argsE := hI.args, tableE := hI.table, constsE := hI.consts, thaw := hI.thaw } hρ
    fun add σ ctrl t mp h1 h2 h3 m ⟨a, b, _⟩ ↦ hre add σ ctrl t mp h1 h2 h3 m ⟨a, b, trivial⟩

/-- **`Prediction::args` in the run `ρ`**, its code, the seeds' `reserve_rehash` and `fallible_with_capacity` placed. -/
theorem args_e {k kr kc : Nat} (hρ : ρ.Ok) (hp : Placed PredictionArgs.code k) (hr : Placed ExecuteCellClosure0.code kr)
    (hc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc) (hS : ρ.rt.budget + 184 ≤ S) : ArgsE ρ ρ.rt S :=
  args_eOf hp hρ.acc (Args.Seeds.seedsReserve_run hρ hr hc hS)

/-- **`Prediction::args` as the worker calls it** (`Callees.argsS`, `Callees.args`), with the worker's `S` bytes of callees' stack. -/
theorem args_callee {k kr kc : Nat} (hρ : ρ.Ok) (hp : Placed PredictionArgs.code k) (hr : Placed ExecuteCellClosure0.code kr)
    (hc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc) (hS : ρ.rt.budget + 408 ≤ S) : Args.argsFrame ≤ S ∧ ArgsE ρ ρ.rt (S - Args.argsFrame) :=
  have hF : Args.argsFrame = 224 := rfl
  ⟨by omega, args_e hρ hp hr hc (by omega)⟩

/-- **The output's drop in the run `ρ`**, at the worker's kit, its two callees placed. -/
theorem outDrop_e {ko kr ks : Nat} (hρ : ρ.Ok) (ho : Placed ProverX64V3Clmul.DropGlue.RunVec2.oCode ko)
    (hr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr) (hs : Placed ProverX64V3Clmul.DropGlue.Seg.sCode ks) (hS : ρ.rt.budget + 80 ≤ S)
    (reads : BitVec 64 → Prop) (entries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    OutDropE ρ (SegWalk.Kit.workerKit reads entries) ρ.rt S := fun σ g bl m ⟨h, hI⟩ ↦ by
  obtain ⟨bl', hp, hin, hok, hpre⟩ := Top.Merge.outDrop_pre h
  refine Eventually.monoR (ProverX64V3Clmul.DropGlue.RunVec2.runVec2DropE_placed ho hr hs hρ.acc rfl (hρ.free _ (Nat.le_refl _)) hS σ bl' m
    ⟨⟨hok, hpre⟩, hI.stk, fun o hm d q hq ↦ ?_, hin ▸ hI.thaw⟩) fun _ ⟨hpc, hsp, hQ⟩ ↦ .inl ⟨hpc, hsp, Top.Merge.outDrop_post h.1 hp hin hQ⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact hI.out d q hq

end

#guard_axioms args_callee
#guard_axioms outDrop_e

end ProverX64V3Clmul.Execute.SegRun.Worker
