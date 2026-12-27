module

public import ProverX64V3Clmul.Ntt.Transform.PoGather
public import ProverX64V3Clmul.Ntt.GatheredRun.Post
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch, the pool's path: through the pool to the end of the wait

`Call.PoolAt.gathered`: from the cut at 619, under the pool's contract, a stop, or directive 678 with the wait over and
memory as `DrainEnd` says for the gathered pass's effect.

**The open inputs**: `LaterSpec` for the closure's code from its borrow on; and the premises on the caller's memory,
`Call.PubShared`, `Call.InlShared` and `Call.ScratchTls`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- **At the end of the wait** (678), the dispatch opened with the runtime at `σ` in the memory `d0` of 619, `m` the
sequential view of `drain`'s call: the job is over, and memory is `m`'s with the pass's effect, as `DrainEnd` says. -/
structure Call.Gathered [Host] (c : Call) (k S : Nat) (ev tb : BitVec 64) (stream : Bool) (σ : RtState) (d0 : DataMem)
    (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 678)
  regs : Quiet.Inv (poWaitCtx c.pool m) (k + 660) poWaitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry c k S σ d0 o m
  post : ∃ σ' lines', DrainEnd S c.T c.passJob 0 (c.gjob ev tb stream).eff (CellsLate σ c.wp c.T c.sc.tbs c.sc.off) c.rt
    σ c.sc.tbs c.sc.off c.sc.lines m { m with dmem := st.data.dmem } σ' lines'
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem

end

public section

variable [Host] {k kg kr : Nat} {c : Call} {Sc S : Nat} {it : BitVec 64}

/-- **`transform`'s first gathered pass on the pool**, from directive 619 to the end of the wait. -/
theorem Call.PoolAt.gathered (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 568 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hL : LaterSpec kg) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ ev tb stream σ m,
      NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧ c.runInv ev tb stream s.data.dmem ∧
        c.Gathered k S ev tb stream σ s.data.dmem m st) s := by
  obtain ⟨σ, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  obtain ⟨ev, tb, stream, hN, hI, htl⟩ := Call.PoolAt.inv hp hit harg hSc hin ht hA
  refine (pool_to_drain hk hp hs hS (by omega) hA.pc h).bind fun o ⟨_, E⟩ => ?_
  have hDA := E.dispatchAt hk hp hs hS h
  -- the window at `drain`'s entry
  have hwin : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S σ s.data.dmem (c.poView k S σ.thr o.data) q := fun q hq =>
    E.free (stream := stream) h hp hs hin ht hS hN (.inr hq)
  have hnw : 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_left _ _) hI.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine (dispatch_of (y := c.gjob ev tb stream) hd hDA hkg hkr hp.passGp_ok hnw
    (fun i hi => (hwin _ (ProverAsm.Runtime.inRange_ofLt hi)).mapped) (fun _ h => h) hL fun stk mem P => ?_).mono
    fun st h' => h'.imp_right fun ⟨h1, h2, h3, h4, h5⟩ => ⟨ev, tb, stream, σ, _, hN, hI, h1, h2, h3, ⟨o, E⟩, h4, h5⟩
  exact E.gsite h hp hs hin ht htl hS hroom hN hI (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil) rfl
    (hDA.entry stk mem) (hDA.pool stk mem) P

end

#guard_axioms Call.PoolAt.gathered

end ProverX64V3Clmul.Ntt.Transform
