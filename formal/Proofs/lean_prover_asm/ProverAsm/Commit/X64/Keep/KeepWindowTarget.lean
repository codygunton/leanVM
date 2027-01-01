module

public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverX64V3Clmul.Ntt.Transform.Whole
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverX64V3Clmul.Runtime.ReservePcsSeg
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# C4.07: the commitment's call of `transform`

`KeepWindowReturn` is the run from the entry of `transform`, called at 3567, to its return at 3568, for a window and the
Merkle sink of `commit_keeping`. `KeepWindowReturn_holds` proves it from `transform_exactTo`.

`KeepWindowPremises` has all premises of the row on one state, and `keep_window_premises_two`
(`Witness/CommitRows.lean`) shows a state that has them.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64.Keep

@[expose] public section

/-- C4.07 — `CpuProveExecution` 3567/3568, `commit_keeping`'s real transform call.
The call premises are the concrete window witnesses of `TransformCall` (`Keep/PubStart.lean`)
supplied by C5.04, including the actual concurrent sink;
`WholeParts` supplies placed transform/jobs and named external contracts. The return consumes the
same window/sink instance and returns its updated builder, scratch and backing to the caller, with the exact plan
(`ExactPlanAt`) and no write to the hole (`HoleKept`).
`TransformPost` does not identify which threads ran the blocks.

The only other end is a failed allocation (`AllocAbort`): the growth of a thread's scratch, or one of the sink's. The
sink's premise (`SinkSpecTo AllocAbort`) is that it has no other end; `keepSink_named` gives it for the real sink. A claim
on a worker also registers a thread-local's destructor. The C library's own end there (no memory for the record) joins
this end with the rebuild of the runtime's contracts. -/
def KeepWindowReturn [Host] : Prop :=
  ∀ (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
      (sc : Scratches) (msg : List K) (m0 m : MachineData) (k kt Sc St Sg Sm : Nat),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    sc.tbs 0 = tb → WholeParts rt Sr Ss cell tb sc.off kt Sc St Sg Sm →
    retOf m = Host.addrOf (k + 3568) →
    ∀ b w buf σ lines cx pin a,
      b ≤ 1 → 0 < w → w ≤ 2 ^ b →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 m →
      (∃ σp mp, PinStart rt σ0 T pool wp cell lanes sc m0 pin σp mp) →
      let args := keepArgs m0 msg b w buf
      let j := readJobP cx σ0 T sc lanes m0 msg pin a
      ProverAsm.Contract.Commit.TransformPreOnceTo ProverX64V3Clmul.Runtime.AllocAbort InHole Host.exe rt Sr Ss σ T pool wp cell
        { sc with lines := lines } args j (readJ m0 lanes pin) (readHeap lanes m0 pin) m →
      Sink.SinkSpecTo ProverX64V3Clmul.Runtime.AllocAbort rt Ss (keepSink m0) j (readJ m0 lanes pin) (readHeap lanes m0 pin) → j.Steps →
      j.Composes (readJ m0 lanes pin) (readHeap lanes m0 pin) →
      (∀ q, InRange buf (8 * winWords m0 b) q → ¬ j.Fresh q) →
      Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨
        st.pc = Host.addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧
        TransformPost rt Sr σ T pool wp cell { sc with lines := lines } args j (readHeap lanes m0 pin) m st.data ∧
        HoleKept m st.data ∧ ExactPlanAt T args (reg m .rdi) st.data.dmem) ⟨m, Kraken.label! transformLabel⟩

/-- **All premises of `KeepWindowReturn` on one state `m`**, for some window, runtime and blocks. -/
def KeepWindowPremises [Host] (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 m : MachineData) : Prop :=
  ∃ k kt Sc St Sg Sm, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ sc.tbs 0 = tb ∧
    WholeParts rt Sr Ss cell tb sc.off kt Sc St Sg Sm ∧ retOf m = Host.addrOf (k + 3568) ∧
    TransformCallTo ProverX64V3Clmul.Runtime.AllocAbort rt Sr Ss lanes σ0 T pool wp cell sc msg m0 m

end

public section

/-- **The stops of `transform` are failed allocations**, for a sink with no other stop. -/
theorem allocStops [Host] (h : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) :
    TransformStops ProverX64V3Clmul.Runtime.AllocAbort ProverX64V3Clmul.Runtime.AllocAbort where
  ok := ⟨fun _ h => h.atStop, .inl fun _ h => h.2⟩
  grow := h.imp fun _ h => ⟨h, fun _ h => (h.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits).elim
    .of_alloc fun h => .of_raw h.1 h.2⟩
  sink _ h := h

theorem KeepWindowReturn_holds [Host] : KeepWindowReturn := by
  intro rt Sr Ss lanes σ0 T pool wp cell tb sc msg m0 m k kt Sc St Sg Sm _ htb H hret b w buf σ lines cx pin a _ _ _ _ _
    args j hP hsink hst hC hfr
  refine (transform_exactTo (Bad := InHole) (allocStops H.finish) (fun _ h => h) H σ T pool wp { sc with lines := lines } args j _ _ htb rfl hsink
    hst hC hfr m hP).mono fun st h => h.symm.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1.trans hret, h2, h3⟩

end

#guard_axioms KeepWindowReturn
#guard_axioms KeepWindowReturn_holds

end Deployment.C4.Target
