module

public import ProverX64V3Clmul.Ntt.Transform.Transpose
public import ProverX64V3Clmul.Ntt.Transform.PoGather
public import ProverX64V3Clmul.Ntt.GatheredRun.Tasks
public import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch, the pool's path: through the pool to the end of the wait

`Call.PoolAt.gathered`: from the cut at 619, under the pool's contract, a stop, or directive 678 with the wait over and
memory as `DrainEnd` says for the gathered pass's effect.

The premises beside `TransformPre` are `LoopCalls`, for the calls that the closure's loops make; `Call.PubShared`,
`Call.InlShared` and `Call.ScratchTls`, on the caller's memory; and that the message's address is not 0 (`hmsg`).
`Call.Entry.of_pre` (`WholePre.lean`) gives the last four from `TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- **At the end of the wait** (678), the dispatch opened with the runtime at `σ` in the memory `d0` of 619, `m` the
sequential view of `drain`'s call: the job is over, and memory is `m`'s with the pass's effect, as `DrainEnd` says. -/
structure Call.Gathered [Host] (c : Call) (it : BitVec 64) (k S : Nat) (ev tb : BitVec 64) (stream : Bool)
    (σ : RtState) (d0 : DataMem) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 678)
  regs : Quiet.Inv (passSite.waitCtx c.pool m) (k + 660) passSite.waitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry passSite c it k S c.sc.lines σ d0 o m
  post : ∃ σ' lines', DrainEnd S c.T c.passJob 0 (c.gjob ev tb stream).eff (CellsLate σ c.wp c.T c.sc.tbs c.sc.off) c.rt
    σ c.sc.tbs c.sc.off c.sc.lines m { m with dmem := st.data.dmem } σ' lines'
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem

end

public section

variable [Host] {Stp : MachineState → Prop} {k kg kr ka kf N : Nat} {c : Call} {Sc S : Nat} {it : BitVec 64}

/-- **The message as the closure reads it**, for a pass that reads the lanes. -/
theorem Pre.laneOk (hp : Pre c) (hrl : ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (hmsg : c.a.msgPtr ≠ 0#64)
    (ev tb : BitVec 64) {stream : Bool} (hal : stream = true → c.a.w.toNat % 64 = 0) :
    LaneOk (c.gjob ev tb stream) := by
  obtain ⟨-, -, -, -, -, -, -, -, htab, -, _, _, -, -, -, -, -, -, h63, -, -, hdom, -, -, -, -, -, -, hlen, hnl0, -, -,
    -, -, -, -, -, hR, -⟩ := hp.pre
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hbase : NoWrap (c.fr 88) 8 := by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 88).toNat + 8 ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  exact ⟨hmsg, hrl.2.1, hp.num_pos, hp.lanes_le, hnl0, hlen, Call.eight_le_step hrl, h63, hdom, hal,
    (hR.entry (r := (c.a.win, windowBytes)) (by simp [TransformArgs.regions])).1.1, hbase,
    (hR.entry (r := (reg c.m0 .rsi, nttBytes)) (by simp [TransformArgs.regions, nttRegions])).1.1,
    fun t ht => ⟨(htab t ht).2.2.1, (htab t ht).1.2⟩⟩

/-- **`transform`'s first gathered pass on the pool**, from directive 619 to the end of the wait. -/
theorem Call.PoolAt.gathered (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hok : StopsOk Stp)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 640 ≤ S) (hN : c.rt.budget + N ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hT : ∀ short : Prop, @LoopCalls (Host.because short) kg N)
    (hmsg : c.a.msgPtr ≠ 0#64) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ ev tb stream σ m,
      NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧ c.runInv ev tb stream s.data.dmem ∧
        c.Gathered it k S ev tb stream σ s.data.dmem m st) s := by
  obtain ⟨σ, -, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  obtain ⟨ev, tb, stream, hNt, hI, hal, htl⟩ := Call.PoolAt.inv hp hit harg hSc hin ht hA
  refine (h.to_drain hk passSite_ok hp hs hs.vt hS (by omega) hA.pc).bind fun o ⟨_, E⟩ => ?_
  have hDA := E.dispatchStop hok hk passSite_ok hp hs hs.vt hS h
  have hout : Host.addrOf (k + passSite.ret + passSite.out) = Host.addrOf (k + 678) :=
    congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 660 18)
  -- the window at `drain`'s entry
  have hwin : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S c.sc.lines σ s.data.dmem (c.poView passSite k S σ.thr o.data) q := fun q hq =>
    E.free (stream := stream) h hp hs hin ht hS hNt (.inr hq)
  have hnw : 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ _) hI.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg : (c.gjob ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  refine (dispatch_tasks (y := c.gjob ev tb stream) hd hDA hkg hkr hka hkf hT
    (hp.laneOk hA.p.1.1.plan.2.2.2.2.2.2.2.2.2 hmsg ev tb hal) rfl hp.passGp_ok hg hroom hN hnw
    (fun i hi => (hwin _ (ProverAsm.Runtime.inRange_ofLt hi)).mapped) hnull fun stk mem P => ?_).mono
    fun st h' => h'.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨ev, tb, stream, σ, _, hNt, hI, h1.trans hout, h2, h3, ⟨o, E⟩, h4, h5⟩
  exact E.gsite h hp hs hin ht htl hS (by omega) hNt hI (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil) rfl
    (hDA.entry stk mem) (hDA.pool stk mem) P

end

#guard_axioms Call.PoolAt.gathered

end ProverX64V3Clmul.Ntt.Transform
