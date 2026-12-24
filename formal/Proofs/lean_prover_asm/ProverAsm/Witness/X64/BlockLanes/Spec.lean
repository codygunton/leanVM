module

public import ProverAsm.Witness.X64.BlockLanes.StepsRun
public import ProverAsm.Witness.X64.BlockLanes.RoundSpec
public import ProverAsm.Witness.X64.BlockLanes.Slice
public import ProverAsm.Witness.X64.BlockLanes.LanesSpec
public import ProverAsm.Heavy

/-!
# `block_lanes_into` meets its contract

`blockLanesInto_none_spec`: `witness::block_lanes_into`, its code placed at `k` and its `lanes`
closure's at `kL`, meets `BlockLanesIntoSpec` on the slot `None` with `S` bytes of stack, given the runtime's
`malloc`, `calloc` and `free` and `positions::linear` (`LinearSpec`), each callee with `S'` bytes,
`1400` fewer. The body's cut proof is `bl_run`; its pieces are `bl_slice_spec`, `blRound_spec` and
the closure's `blLanes_spec`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout (BlockLanesIntoPre BlockLanesIntoPost blockLanesIntoLabel)
open ProverAsm.Statement.Keccak (LinearSpec linearStack)

@[expose] public section

/-- **`block_lanes_into`'s contract on the slot `None`**, from its placement and its callees'. -/
theorem blockLanesInto_none_spec [Host] {k kL : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL) {rt : Runtime} {S S' : Nat}
    (hms : MallocSpec rt S') (hcs : CallocSpec rt S') (hfs : FreeSpec rt S') (hlin : LinearSpec)
    (hS : S' + 1400 ≤ S) (hl : linearStack ≤ S') (hc : 744 ≤ S') :
    ∀ σ depth, SpecOrStop (Kraken.label! blockLanesIntoLabel) (BlockLanesIntoPre rt S σ depth none)
      (BlockLanesIntoPost rt S σ depth none) := by
  intro σ depth m hpre
  have hx := ok_of_pre hpre hS hl hc
  have hentry : Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel = Host.addrOf (k + 0) :=
    hp.label (j := 0) rfl
  rw [hentry, Nat.add_zero]
  exact bl_run hp hx hms hcs hfs (ProverAsm.Witness.X64.BlockLanes.blLanes_spec hpL hc)
    (blRound_spec hp hlin) (bl_slice_spec hp)

/-- **The stack hypotheses are satisfiable**: the callees' stack `linear`'s or `744`, whichever is
more, and `1400` more for the function. -/
theorem blockLanesInto_stack_sat :
    ∃ S S', S' + 1400 ≤ S ∧ linearStack ≤ S' ∧ 744 ≤ S' :=
  ⟨max linearStack 744 + 1400, max linearStack 744, le_rfl, Nat.le_max_left _ _,
    Nat.le_max_right _ _⟩

end

end ProverAsm.Witness.X64.BlockLanes.Into

#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_none_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_stack_sat
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.bl_slice_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.Into.blRound_spec
#guard_axioms ProverAsm.Witness.X64.BlockLanes.blLanes_spec
