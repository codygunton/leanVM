module

public import ProverX64V3Clmul.Ntt.Transform.WpGather
public import ProverX64V3Clmul.Ntt.GatheredRun.ReplLoop
import ProverAsm.Heavy

/-!
# `transform`: a pass whose source is in the window, on the pool, to the end of the wait

`Call.wPool_gathered`: from the cut at 619 in the record between two passes, under the pool's contract, a stop, or
directive 678 with the wait over and memory as `DrainEnd` says for the pass's effect.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- **At the end of the wait** (678) of the pass from the layer `s`, the dispatch opened with the runtime at `σ` and the
workers' lines `ls`, `m` the sequential view of `drain`'s call: the job is over, and memory is `m`'s with the pass's
effect, as `DrainEnd` says. -/
structure Call.WGathered [Host] (c : Call) (it : BitVec 64) (k S s : Nat) (inP : Bool) (ev tb : BitVec 64)
    (stream : Bool) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d0 : DataMem) (m : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 678)
  regs : Quiet.Inv ((winSite s).waitCtx c.pool m) (k + 660) (winSite s).waitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry (winSite s) c it k S ls σ d0 o m
  post : ∃ σ' lines', DrainEnd S c.T (c.winJob s) 0 (c.wjob s inP ev tb stream).eff
    (CellsLate σ c.wp c.T c.sc.tbs c.sc.off) c.rt σ c.sc.tbs c.sc.off ls m { m with dmem := st.data.dmem } σ' lines'
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem
  win : Mapped m.dmem c.a.w (8 * (c.a.windowRows * c.a.numNtts))

end

public section

variable [Host] {Stp : MachineState → Prop} {k kg kr ka kf N0 : Nat} {c : Call} {S s : Nat} {inP : Bool} {it : BitVec 64} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {R : BitVec 64 → Prop}

/-- **A pass whose source is in the window, on the pool**, from directive 619 to the end of the wait. -/
theorem Call.wPool_gathered (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hok : StopsOk Stp)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hRL : RunLayersWide N0)
    (hp : Pre c) (hl : c.LayerOk s) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hps : c.PassShared it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 640 ≤ S)
    (hN0 : c.rt.budget + N0 + 560 ≤ S) (hnl : c.a.numNtts ≤ 4096) (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.WPool it s inP) g st (rtRel R))
    (hL : c.LateP it σ ls st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ ∃ ev tb stream m, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧
      (c.wjob s inP ev tb stream).Inv st.data.dmem ∧ PoolSite (winSite s) c it ls σ st.data ∧
      c.WGathered it k S s inP ev tb stream σ ls st.data.dmem m st') st := by
  have h := Call.wPool_site hp hsh hin hs hps ht hA hL
  obtain ⟨ev, tb, stream, hNt, hal, hI⟩ := Call.wInv hp hin hps (B := c619) rfl
    (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw)) hA hA.p.1 hL
  refine (h.to_drain hk (winSite_ok s) hp hs hs.vt hS (by omega) hA.pc).bind fun o ⟨_, E⟩ => ?_
  have hDA := E.dispatchStop hok hk (winSite_ok s) hp hs hs.vt hS h
  have hout : Host.addrOf (k + (winSite s).ret + (winSite s).out) = Host.addrOf (k + 678) :=
    congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 660 18)
  -- the window at `drain`'s entry
  have hwin : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S ls σ st.data.dmem (c.poView (winSite s) k S σ.thr o.data) q := fun q hq =>
    E.wfree (inP := inP) (stream := stream) h hp hs hin ht hps hS hNt (.inr hq)
  have hnw : 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ _) hI.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg : (c.wjob s inP ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  have hheld : 0 < c.a.windowRows := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, hrows, -⟩ := hp.pre
    rcases hrows with e | ⟨e, -⟩ <;> rw [e] <;> exact Nat.two_pow_pos _
  refine (dispatch_win (y := c.wjob s inP ev tb stream) hd hDA hkg hkr hka hkf hRL (hl.gp_ok hp) hg
    (GJob.need_window SrcKind.Win.ne hg hnl) hroom hnw
    (fun i hi => (hwin _ (ProverAsm.Runtime.inRange_ofLt hi)).mapped) hnull fun stk mem P => ?_).mono
    fun st' h' => h'.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨ev, tb, stream, _, hNt, hI, h, h1.trans hout, h2, h3, ⟨o, E⟩, h4, h5,
        fun i hi => (hwin _ (ProverAsm.Runtime.inRange_ofLt hi)).mapped⟩
  exact E.srcSite h hp hl hs hin ht hps (fun q hq => hL.same hp (ht.far hq)) hS hroom hN0 hnl hNt hal hI
    (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil) rfl (hDA.entry stk mem) (hDA.pool stk mem) P

end

#guard_axioms Call.wPool_gathered

end ProverX64V3Clmul.Ntt.Transform
