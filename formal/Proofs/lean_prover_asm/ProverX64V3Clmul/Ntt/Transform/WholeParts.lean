module

public import ProverX64V3Clmul.Ntt.Transform.WholePre
public import ProverX64V3Clmul.Ntt.Transform.WpLand
public import ProverX64V3Clmul.Ntt.Transform.DpStart
public import ProverX64V3Clmul.Ntt.Replicate.FnProof
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
import ProverAsm.Heavy

/-!
# `transform`: what the whole run takes and gives

- `WholeParts`: the placed code, the contracts of the C library and of the pool, and the bounds between the stacks.
- `Call.Returned`: the return, with `TransformPost`, the hole left alone and the plan.
- `Call.DeepOpen`: the call of the deep pass's task closure on the caller's thread.

`Whole.lean` joins the parts.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Ntt.GatheredRun (NumPlaced)
open ProverX64V3Clmul.Ntt.Transpose (tlmStack TlmCallees)
open ProverX64V3Clmul.Ntt.Replicate (replStack)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **What `transform`'s run takes besides its precondition**, its code at `k`, for a runtime `rt`, `S` bytes of stack,
and the sink's calls with `Ss`: `__tls_get_addr` runs with `Sc` bytes, the transpose's callees with `St`, a claim with
`Sg`, and `memcpy` with `Sr` in the task closure of `source::replicate`. -/
structure WholeParts (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off k Sc St Sg Sr : Nat) : Prop where
  code : NativeRustcX64.Placed AdditiveNttF64Transform.code k
  tile : ∃ kt, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt
  run : ∃ kg, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg
  handOver : ∃ kh, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh
  deepTask : ∃ kd, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd
  replicate : ∃ kr, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.SourceReplicate.code kr
  replTask : ∃ kt, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kt
  register : ∃ kr, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  alloc : ∃ ka, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  finish : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  numeric : ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt
  tls : TlsGetAddrSpec rt Sc tb
  tlm : TlmCallees rt St tb
  lib : LoneLib rt tb
  drain : DrainSpecMachine rt Sg cell off
  drainRepl : DrainSpecMachine rt (replStack Sr) cell off
  memcpy : MemcpySpec rt Sr
  tlmStack : tlmStack St + 624 ≤ S
  claimStack : Sg + 1384 ≤ S
  replRoom : rt.budget ≤ Sr
  replTls : Sc + 176 + 624 ≤ S
  replBound : replStack Sr + drainFrame + 176 + 624 ≤ S
  sinkStack : Ss + 160 ≤ Sg
  room : rt.budget + 2384 ≤ Sg

theorem WholeParts.plt {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off k Sc St Sg Sr : Nat}
    (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) : PltJmp "__tls_get_addr" := H.lib.plt

theorem WholeParts.tlsStack {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off k Sc St Sg Sr : Nat}
    (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) : Sc + 624 ≤ S := by
  have := H.replTls
  omega

/-- **The stops of a run of `transform`** are in `Stp`: those of a refused `posix_memalign` in the claims, the C library's end
where a claim registers a destructor, and those of the sink's calls, `StpS`. -/
structure TransformStops (Stp StpS : MachineState → Prop) : Prop where
  ok : StopsOk Stp
  grow : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf ∧
    ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st
  sink : ∀ st, StpS st → Stp st

/-- Each stop entry may be a stop. -/
theorem TransformStops.atStop (h : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) :
    TransformStops AtStop AtStop where
  ok := stopsOk_atStop
  grow := h.imp fun _ h => ⟨h, fun _ h => h.atStop ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits⟩
  sink _ h := h

/-- **The named stops**: a refused `posix_memalign` of `finish_grow`, placed at `kf`, the C library's end at a destructor's record, and the sink's refused calls. -/
theorem TransformStops.named {kf : Nat} {calls : List LibSite}
    (h : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hc : AllocExits calls) :
    TransformStops (ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf ++ calls)) (ClaimNull calls) where
  ok := claimStop_ok fun s hs => (List.mem_append.mp hs).elim
    (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits s) (hc s)
  grow := ⟨kf, h, fun _ h => h.imp_left (·.mono fun _ hs => List.mem_append_left _ hs)⟩
  sink _ h := .inl (h.mono fun _ hs => List.mem_append_right _ hs)

/-- **`TransformSpecOnce` with the stops `Stp`**, for a sink with the stops `StpS`. -/
def TransformSpecOnceTo (Stp StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (rt : Runtime) (S Ss : Nat)
    (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS rt Ss a.sink j J H → j.Steps → j.Composes J H →
    (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    ProverAsm.Contract.Commit.Room.SpecVia Stp (Kraken.label! transformLabel)
      (ProverAsm.Contract.Commit.TransformPreOnceTo StpS Bad Host.exe rt S Ss σ T pool wp cell sc a j J H)
      fun m m' => TransformPost rt S σ T pool wp cell sc a j H m m' ∧ HoleKept m m' ∧ ExactPlanAt T a (reg m .rdi) m'.dmem

/-- `WholeParts` for the call `c`. -/
abbrev Call.Parts (c : Call) (Ss k Sc St Sg Sr : Nat) : Prop :=
  WholeParts c.rt c.S Ss c.cell (c.sc.tbs 0) c.sc.off k Sc St Sg Sr

/-- **At `transform`'s return**, with its postcondition, the hole left alone and the plan (`ExactPlanAt`). -/
def Call.Returned (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
    ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem

/-- **The deep pass inline** (`Call.Parts.deepOpen` proves it): the call of the task closure on
the caller's thread (1149) ends at 1156, after the sink's last call, or at a stop. -/
structure Call.DeepOpen (c : Call) (Stp : MachineState → Prop) (k : Nat) (it : BitVec 64) : Prop where
  inline : ∀ ls σ (s : MachineState), c.DeepSet it ls σ s.data → s.pc = Host.addrOf (k + 1149) →
    (c.a.windowRows / 2 ^ c.a.blockLog c.T < 2 ∨ c.T = 1) → Eventually (step1 Host.exe) (fun st => Stp st ∨
      st.pc = Host.addrOf (k + 1156) ∧ reg st.data .rbx = it ∧ ∃ bs ls' σ', c.EndAt it true bs ls' σ' st.data) s

end

end

end ProverX64V3Clmul.Ntt.Transform
