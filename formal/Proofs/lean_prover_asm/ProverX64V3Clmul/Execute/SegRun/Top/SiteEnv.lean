module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolHome

/-!
# The pool's environment where the pool is at home (x86-64)

`PoolHome.env_ok`: `topoEnv`'s `Ok` from the pool at home, warm, with one thread, or after a setup in the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem}

theorem PoolHome.env_ok (h : PoolHome c P σ l d) (W : BitVec 64 → Prop) : (ExecOnce.topoEnv W).Ok σ (c.virt d) c.threads :=
  ⟨h.ready.1.1, fun q hq ↦ (h.bytes q (.inl (.inl (.inr (.inl hq))))).2.1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
