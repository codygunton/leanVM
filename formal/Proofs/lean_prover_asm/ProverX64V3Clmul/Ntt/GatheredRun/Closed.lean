module

public import ProverX64V3Clmul.Ntt.GatheredRun.LeafRuns
public import ProverX64V3Clmul.Ntt.GatheredRun.ReplLoop
public import ProverAsm.Commit.X64.RunLayers.LiveRun
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job from the placed code

The closure's loops call `Stage::fill` and `run_layers`, which calls its three leaves, which call `twiddle`. `NumPlaced`
says that this code is placed. From it alone:

- `NumPlaced.wide`: `RunLayersWide N0`, from 1824 bytes of stack above the runtime's budget: 1600 for `s0`, and 224.
  `NumPlaced.live`: `RunLayersLive N0`, the same for any list of live rows.
- `NumPlaced.loopCalls`: `LoopCalls k N`, from 2384 bytes: 560 more.
- `dispatch_lanes_placed`, `dispatch_win_placed`: a dispatch of the job, for a pass that stages a lane-major message and
  for a pass with its source in the window.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

/-- **The numeric code below the closure is placed**: `Stage::fill`, `run_layers`, its leaves of three, two and one
layers, and `twiddle`. -/
structure NumPlaced [Host] (kf kl k0 k1 k2 kt : Nat) : Prop where
  fill : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kf
  layers : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code kl
  oct : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k0
  quad : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k1
  lone : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code k2
  twiddle : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kt

section
variable [Host] {kf kl k0 k1 k2 kt : Nat}

/-- The same code, with another cause of a refused request. -/
theorem NumPlaced.because (P : NumPlaced kf kl k0 k1 k2 kt) (short : Prop) : @NumPlaced (Host.because short) kf kl k0 k1 k2 kt := by
  because_of P at short

/-- **`run_layers` within the caller's bytes**, for a table of its own dimension. -/
theorem NumPlaced.wide (P : NumPlaced kf kl k0 k1 k2 kt) {N0 : Nat} (hN : 1824 ≤ N0) : RunLayersWide N0 :=
  ProverAsm.Commit.X64.RunLayers.Wide.run_layers_wide (NL := 1600) P.layers (oct_in P.oct P.twiddle (Nat.le_refl _))
    (quad_in P.quad P.twiddle (by omega)) (lone_in P.lone P.twiddle (by omega)) hN

/-- **`run_layers` within the caller's bytes, for any list of live rows.** -/
theorem NumPlaced.live (P : NumPlaced kf kl k0 k1 k2 kt) {N0 : Nat} (hN : 1824 ≤ N0) :
    ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0 :=
  ProverAsm.Commit.X64.RunLayers.Wide.run_layers_live (NL := 1600) P.layers (oct_in P.oct P.twiddle (Nat.le_refl _))
    (quad_in P.quad P.twiddle (by omega)) (lone_in P.lone P.twiddle (by omega)) hN

/-- **What is left of the closure's code**, from the placed code. -/
theorem NumPlaced.loopCalls (P : NumPlaced kf kl k0 k1 k2 kt) {k N : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hN : 2384 ≤ N) : LoopCalls k N :=
  loopCalls_placed hk P.fill P.oct P.quad P.lone P.twiddle (P.wide (Nat.le_refl 1824)) (by omega) (by omega)

variable {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf' kr : Nat}

/-- **A dispatch of the job of a pass that stages a lane-major message**, from the placed code. -/
theorem dispatch_lanes_placed (P : NumPlaced kf kl k0 k1 k2 kt) {y : GJob} (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf') (hL : LaneOk y)
    (htk : job.tasks = y.gp.step / 8) (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18) (hroom : rt.budget + 2384 ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf') st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  dispatch_tasks hd hA hk hkr hka hkf (fun short => @NumPlaced.loopCalls (Host.because short) _ _ _ _ _ _ (P.because short) _ _ hk (Nat.le_refl _)) hL htk hgp hg (by omega) hroom hn hm hstop hS

/-- **A dispatch of the job of a pass on the window**, from the placed code. -/
theorem dispatch_win_placed (P : NumPlaced kf kl k0 k1 k2 kt) {κ : SrcKind} [κ.Win] {y : GJob κ}
    (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf') {N0 : Nat} (hN : 1824 ≤ N0)
    (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18) (hfit : y.need ≤ 2 ^ 58) (hroom : rt.budget + 640 ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf') st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      SrcSite (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y N0) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  dispatch_win hd hA hk hkr hka hkf (P.wide hN) hgp hg hfit hroom hn hm hstop hS

end

end

#guard_axioms NumPlaced.wide
#guard_axioms NumPlaced.loopCalls
#guard_axioms dispatch_lanes_placed
#guard_axioms dispatch_win_placed

end ProverX64V3Clmul.Ntt.GatheredRun
