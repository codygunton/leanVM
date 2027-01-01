module

public import ProverX64V3Clmul.Ntt.Transform.TpSite
public import ProverX64V3Clmul.Ntt.Transpose.Dispatch
import ProverAsm.Heavy

/-!
# `transform`'s transpose, the pool's path: through the pool to the end of the wait

`Call.PoolT.transposedStop`: from the cut at 305, under the pool's contract, a stop, or directive 366 with the wait over and
every tile of the output in memory, made from the message at 305 (`Transpose.TlmEnd`). Two cases of it:
- `Call.PoolT.transposedNull`, for at most 4096 lanes: the only stop is that of a failed `posix_memalign` in a claim's
  scratch (`ClaimNull (growCalls kf)`);
- `Call.PoolT.transposed`: the stop is at any stop entry.

The premises on the caller's memory are `Call.PubShared`, `Call.TpShared`, `Call.InlShared` and `Call.ScratchTls`.
`Call.Entry.of_pre` (`WholePre.lean`) gives them from `TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **At the end of the wait** (366), the dispatch opened with the runtime at `σ` in the memory `d0` of 305, `m` the
sequential view of `drain`'s call: the job is over, and memory is as `TlmEnd` says. -/
structure Call.Transposed [Host] (c : Call) (it : BitVec 64) (k S : Nat) (σ : RtState) (d0 : DataMem) (m : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 366)
  regs : Quiet.Inv (tileSite.waitCtx c.pool m) (k + 347) tileSite.waitTable st
  waited : ∃ j, Waited (reg m .rdi) j st.data.dmem
  entry : ∃ o, DrainEntry tileSite c it k S c.sc.lines σ d0 o m
  post : ∃ σ' lines', ProverX64V3Clmul.Ntt.Transpose.TlmEnd c.rt S c.T c.sc.tbs c.sc.off c.wp σ c.sc.lines m c.tcap d0
    σ' lines' st.data.dmem
  woken : Woken c.T c.wp σ.thr m.dmem st.data.dmem
  site : ∃ s0 : MachineData, s0.dmem = d0 ∧ σ.live = c.σ.live ∧ PoolSite tileSite c it c.sc.lines σ s0

end

public section

variable [Host] {k kt kr ka kf : Nat} {c : Call} {Sc S : Nat} {it : BitVec 64}

/-- **`transform`'s transpose on the pool**, from directive 305 to the end of the wait. `stop` holds the claims' stops:
those of a failed call of the allocator (`hnull`), and those of a tile of `2 ^ 55` lines or more (`hbig`). -/
theorem Call.PoolT.transposedStop {stop : MachineState → Prop} (hok : StopsOk stop)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hbig : 2 ^ 55 ≤ c.tcap.need → ∀ st : MachineState,
      st.pc = Kraken.label! ProverAsm.Runtime.X64.Reserve.handleErrorSym → stop st)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ ∃ σ m, c.Transposed it k S σ s.data.dmem m st) s := by
  obtain ⟨σ, hl, h⟩ := Call.PoolT.site hp hSc hsh hs hv.vt hA
  have hJ := Call.PoolT.job hp hA
  have hrl := hA.p.1.plan.noLanes
  -- the `tls_index` is the entry's
  have htl : ∀ q, TlsByte q → s.data.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    hA.p.1.mem.far_same hp hSc (ht.stack q hq) (ht.own q hq) (ht.src q hq) (ht.inTask q hq)
      (BarFix.mapped ht.index.1 hq)
  refine (h.to_drain hk tileSite_ok hp hs hv.vt hS (by omega) hA.pc).bind fun o ⟨_, E⟩ => ?_
  have hDA := E.dispatchStop hok hk tileSite_ok hp hs hv.vt hS h
  have hout : Host.addrOf (k + tileSite.ret + tileSite.out) = Host.addrOf (k + 366) :=
    congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 347 19)
  refine (ProverX64V3Clmul.Ntt.Transpose.tlm_dispatch hd hDA hkt hkr hka hkf (t := c.tcap) rfl hJ.geometry hJ.outWrap hnull
    fun stk mem P => ?_).mono fun st h' => h'.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨σ, _, h1.trans hout, h2, h3, ⟨o, E⟩, h4, h5, ⟨_, rfl, hl, h⟩⟩
  exact E.tlm_site h hJ hp hrl hs hv hin ht htl hS hroom
    (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil)
    hbig rfl (hDA.entry stk mem) (hDA.pool stk mem) P

/-- **`transform`'s transpose on the pool, for at most 4096 lanes**: the only stop is that of a failed `posix_memalign` in
a claim. No claim panics. -/
theorem Call.PoolT.transposedNull (hn : c.a.numNtts ≤ 4096) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st ∨
      ∃ σ m, c.Transposed it k S σ s.data.dmem m st) s :=
  Call.PoolT.transposedStop (claimNull_ok ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits) (fun _ h => h)
    (fun h => absurd (Nat.le_trans h (Call.tcap_need hp.num_pos hn)) (by decide))
    hk hkt hkr hka hkf hp hSc hsh hs hv hin ht hS hroom hd hA

/-- **`transform`'s transpose on the pool**, with a stop at any stop entry. -/
theorem Call.PoolT.transposed (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) (hin : c.InlShared it)
    (ht : c.ScratchTls it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 304 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ σ m, c.Transposed it k S σ s.data.dmem m st) s :=
  Call.PoolT.transposedStop stopsOk_atStop
    (fun _ h => (h.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits).atStop)
    (fun _ _ h => ProverAsm.Runtime.X64.Reserve.AtHandleError.atStop h)
    hk hkt hkr hka hkf hp hSc hsh hs hv hin ht hS hroom hd hA

end

#guard_axioms Call.PoolT.transposedStop
#guard_axioms Call.PoolT.transposedNull
#guard_axioms Call.PoolT.transposed

end ProverX64V3Clmul.Ntt.Transform
