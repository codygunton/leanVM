module

public import ProverX64V3Clmul.Ntt.Gathered.RunInl
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4
import ProverAsm.Commit.X64.RunLayers.Lone.Spec
import ProverAsm.Commit.X64.RunLayers.Oct.Spec
import ProverAsm.Commit.X64.RunLayers.Quad.Spec
import ProverAsm.Commit.X64.TwiddleCorrect
import ProverAsm.Heavy
import ProverAsm.Runtime.Mono

/-!
# `GatheredPass::run`'s task closure: its inner segments from the placed code

`GCtx.rlSpecs_placed`: the contracts of `run_layers`' three radix closures (`RlSpecs`) at the claim's stack `x.Sc`, from
their code's placement, `twiddle`'s, and the runtime's contracts. `GCtx.Ok.inner_placed`: the inner segments (`Inner`)
from the placements, the runtime's contracts and the stack bounds only.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Commit.X64 ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunClosure0 (code)

@[expose] public section

/-- **The code the inlined `run_layers` calls is in the program**: its radix-8, radix-4 and lone-layer closures, and
`twiddle`, which they call. -/
structure RlPlaced [Host] : Prop where
  oct : ∃ j, Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code j
  quad : ∃ j, Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code j
  lone : ∃ j, Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code j
  twiddle : ∃ j, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code j

end

public section

namespace GCtx

section
variable [Host] {x : GCtx} {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **The three closures' contracts**, placed: `x.Sc` holds the radix-8 closure's `1600` bytes, and `1464` above the
runtime's `S0`. -/
theorem rlSpecs_placed (h : RlPlaced) (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 1464 ≤ x.Sc)
    (hSc : 1600 ≤ x.Sc) : RlSpecs x.Sc := by
  obtain ⟨⟨_, hO⟩, ⟨_, hQ⟩, ⟨_, hL⟩, ⟨_, hT⟩⟩ := h
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := hC
  have htw := twiddle_correct hT
  exact ⟨Oct.oct_spec hO rfl htw hmc hS0 hSc, Quad.quad_spec hQ rfl htw hmc (by omega),
    Lone.lone_spec hL rfl htw hmc (by omega)⟩

/-- **The inner segments of the closure's loops**, from the placed code, the runtime's contracts and the stack
bounds. -/
theorem Ok.inner_placed (hx : x.Ok) {k : Nat} (hp : Placed code k) (h : RlPlaced)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hS0 : S0 + 1464 ≤ x.Sc) (hSc : 1600 ≤ x.Sc) : Inner k x :=
  hx.inner hp (hC.1.1.up (by omega)) (rlSpecs_placed h hC hS0 hSc)

end

end GCtx

end

#guard_axioms GCtx.rlSpecs_placed
#guard_axioms GCtx.Ok.inner_placed

end ProverX64V3Clmul.Ntt.Gathered
