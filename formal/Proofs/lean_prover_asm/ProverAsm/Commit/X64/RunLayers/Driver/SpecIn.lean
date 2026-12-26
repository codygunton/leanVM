module

public import ProverAsm.Commit.X64.TwiddleCorrect
public import ProverAsm.Commit.X64.RunLayers.Driver.Spec
public import ProverAsm.Keccak.X64.HashManyIn
public import ProverAsm.Heavy

/-!
# `run_layers`' contract, its accesses confined

**`RunLayersSpecIn rt S`**: `RunLayersSpec S` with the direction flag clear at the return, each step of the run reading
only `RunLayersRd` and writing only the buffer, the stack and the return address (`step0In`), a call of `memcpy` one
step within them. A caller gives any `Rd` and `Wr` that hold these.

**`run_layers_specIn`**: `run_layers` meets it, its code, its closures' and `twiddle`'s placed, for `1824 ≤ S`. It is
`run_layersR` with `step0In` for the step relation. `memcpy` gets the `S - 1688` bytes the radix-8 closure leaves, which
are at least the runtime's budget.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **`run_layers`' contract, its accesses confined**, with `S` bytes of stack: a run within any `Rd` and `Wr` that hold
what it reads and writes returns as `RunLayersSpec S` says, the direction flag clear, or reaches a stop entry. -/
def RunLayersSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (a : RunLayersArgs) (m : MachineData) (Rd Wr : BitVec 64 → Prop), RunLayersPre S a m →
    (∀ q, RunLayersRd S a m q → Rd q) →
    (∀ q, InRange a.bufPtr (8 * a.buf.length) q ∨ scratchRet m S q → Wr q) →
    Eventually (step0In Host.exe rt Rd Wr)
      (fun st ↦ RetOf (fun m m' ↦ RunLayersPost S a m m' ∧ m'.df = false) m st ∨ AtStop st)
      ⟨m, Kraken.label! runLayersLabel⟩

/-- **`run_layers` meets its confined contract**, its code, its closures' and `twiddle`'s placed, `1824 ≤ S`,
`memcpy`'s part of the stack at least the runtime's budget. -/
theorem run_layers_specIn [Host] {k kO kQ kL kT : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k)
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL)
    (hpT : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT) {rt : Runtime} {S : Nat} (hS : 1824 ≤ S)
    (hb : rt.budget ≤ S - 1688) :
    RunLayersSpecIn rt S := fun a m Rd Wr h hRd hWr => by
  let Rd' : BitVec 64 → Prop := RunLayersRd S a m
  let Wr' : BitVec 64 → Prop := fun q ↦ InRange a.bufPtr (8 * a.buf.length) q ∨ scratchRet m S q
  have hlift : ∀ s P, step1Acc Rd' Wr' Host.exe s P → step0In Host.exe rt Rd' Wr' s P := fun _ _ h ↦
    .inl (step1Acc_iff.mp h)
  have htw : TwiddleIn (step0In Host.exe rt Rd' Wr') Rd' Wr' := twiddle_in hpT hlift
  have hmc : MemcpyIn (step0In Host.exe rt Rd' Wr') Rd' Wr' (S - 1688) := .leaf hb
  let hU : DriverRun (step0In Host.exe rt Rd' Wr') S a m :=
    ⟨Rd', Wr', hlift, fun _ hq ↦ hq.elim .inl fun h ↦ .inr (.inl h), fun _ h ↦ h, fun _ h ↦ h⟩
  exact Eventually.of_imp (fun _ _ h ↦ Keccak.X64.step0In_mono hRd hWr h)
    (run_layersR (Sc := S - 224) hp hmc (by omega) (by omega)
      (Oct.oct_in hlift hpO rfl htw hmc (by omega) (by omega)) (Quad.quad_in hlift hpQ rfl htw hmc (by omega))
      (Lone.lone_in hlift hpL rfl htw hmc (by omega)) h)

end

#guard_axioms run_layers_specIn

end ProverAsm.Commit.X64.RunLayers.Driver
