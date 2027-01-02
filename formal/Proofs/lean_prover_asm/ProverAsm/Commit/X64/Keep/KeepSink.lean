module

public import ProverAsm.Commit.X64.Keep.KeepGoal
public import ProverAsm.Commit.X64.Keep.PoolOff
public import ProverAsm.Commit.X64.Keep.SinkCallees
import ProverAsm.Heavy

/-!
# The code of `commit_keeping`'s sink

`keepSink_named`, `keepSink_placed`: what the commitment asks of its sink's code (`KeepSink`), from the placed code and the contracts of `calloc`, `memset` and `memcpy`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

public section

section
variable [Host] {rt : Runtime} {S Ss S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData}

/-- **The sink's code, its callees placed** (`KeepSinkTo`), from the contracts of `calloc`, `memset` and `memcpy`, for
each pin, context, place of the model's flags and window. The start `m0` has `CommitPre` and the sink's
tables and slots in its memory (`ReadImage`). The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem keepSink_named {kf : Nat} (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) : KeepSinkTo (ClaimNull (Once.boxCalls kf)) rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  fun _ _ _ hps _ hcx _ hg hah ↦
    have hc := Absorb.AbsorbCode.of_placed hk
    have hs : SinkSite (keepPlace _ _ _ _ _ _ _) _ _ := ⟨keepPlace_ok h hS hps, hRI.place h, flags_of_pin hps hg, hcx.place h, hah⟩
    ⟨keepPlace_sink (msg := msg) ▸ keepPlace_readJ (msg := msg) ▸ keepPlace_readHeap (msg := msg) ▸ sinkSpec_callees hc hpf hcal hms hmc hSs hs, fun _ _ _ ↦ winRealized_callees hc hpf hb hSs hs⟩

/-- **The sink's code, its callees placed** (`KeepSink`): `keepSink_named` with each stop entry as a stop. -/
theorem keepSink_placed (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) : KeepSink rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  have ⟨_, hpf⟩ := (Absorb.AbsorbCode.of_placed hk).onceClosure
  (keepSink_named hpf hk hcal hms hmc hb hSs h hS hRI).mono fun _ h ↦ (h.alloc Once.boxCalls_exits).atStop

end

end

#guard_axioms keepSink_named
#guard_axioms keepSink_placed

end ProverAsm.Commit.X64.Keep
