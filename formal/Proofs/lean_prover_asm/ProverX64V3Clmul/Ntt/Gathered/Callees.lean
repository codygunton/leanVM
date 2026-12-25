module

public import ProverX64V3Clmul.Ntt.Gathered.End
public import ProverX64V3Clmul.Ntt.Fill.Spec
public import ProverAsm.Commit.X64.RunLayers.Driver.Spec
public import ProverX64V3Clmul.Ntt.Transpose.ReserveSym
import ProverAsm.Commit.X64.TwiddleCorrect
import ProverAsm.Runtime.Mono

/-!
# `GatheredPass::run`'s task closure: its callees from their placed code

`gatheredCallees_placed`: the closure's callees (`GatheredCallees`) from their code's placement (`CalleesPlaced`), the
runtime's contracts with `S0` bytes of stack, and one stack bound: a claim has `gatheredStack S0` bytes,
`max 2384 (S0 + 2248)`. The parts of it:

- `run_layers`, `560` bytes below the entry's RSP, takes `max 1824 (S0 + 1688)` (`run_layers_spec_df`): this is the part
  that sets the bound;
- the callees at the frame's `512` bytes and the `56` of a callee's own frame get the rest, `568` bytes less than the
  claim's stack. It holds the radix-8 closure's `1600` bytes, `S0 + 1464` for the three radix closures, and `S0 + 128`
  for `pcs`'s `do_reserve_and_handle` above the allocator.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

@[expose] public section

/-- **A claim's stack**, with `S0` bytes for the runtime's functions. -/
def gatheredStack (S0 : Nat) : Nat := max 2384 (S0 + 2248)

/-- **The code the closure calls is in the program**, the runtime's functions apart: `register`, `pcs`'s
`do_reserve_and_handle` and its `finish_grow`, `Stage::fill`, `run_layers`, and what the inlined `run_layers` calls. -/
structure CalleesPlaced [Host] : Prop where
  register : ∃ j, Placed ProverX64V3Clmul.Runtime.Register.code j
  reserve : ∃ j, Placed ProverX64V3Clmul.Std.AllocGlobal2.code j
  finishGrow : ∃ j, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code j
  fill : ∃ j, Placed ProverX64V3Clmul.Ntt.StageFill.code j
  runLayers : ∃ j, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code j
  rl : RlPlaced

/-- **The closure's callees meet their contracts**, on the placed code and under the runtime's contracts, for a claim of
at least `gatheredStack S0` bytes. -/
theorem gatheredCallees_placed [Host] (h : CalleesPlaced) (hdf : DfKept) {rt : Runtime} {S0 S Sw : Nat}
    {cell tb : BitVec 64} {off : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off) (hS : gatheredStack S0 ≤ S) :
    GatheredCallees rt S cell tb off (S - 568) (S - 560) S0 Sw := by
  have h1 : 2384 ≤ S := Nat.le_trans (Nat.le_max_left _ _) hS
  have h2 : S0 + 2248 ≤ S := Nat.le_trans (Nat.le_max_right _ _) hS
  have h0 : S0 ≤ S - 568 := by omega
  obtain ⟨⟨_, hpR⟩, ⟨_, hpA⟩, ⟨_, hpG⟩, ⟨_, hpF⟩, ⟨_, hpL⟩, hrl⟩ := h
  obtain ⟨⟨_, hp8⟩, ⟨_, hp4⟩, ⟨_, hp2⟩, ⟨_, hpW⟩⟩ := id hrl
  obtain ⟨hmc, -, hms, -, -, -, -, hpm, hfree, -, htls, hplt, -, hcxa, -⟩ := hC.1
  exact {
    sc := by omega
    sr := by omega
    scMin := by omega
    s0 := by omega
    tls := htls.up h0
    plt := hplt
    reg := ProverX64V3Clmul.Runtime.Register.register_spec hpR hdf (hcxa.up h0)
    res := Transpose.reserve_spec hpA hpG hpm hmc hfree
      (show S0 + ProverAsm.Runtime.X64.ReservePcs.Rf ≤ _ by unfold ProverAsm.Runtime.X64.ReservePcs.Rf; omega)
    set := hms.up h0
    rl := ProverAsm.Commit.X64.RunLayers.Driver.run_layers_spec_df hpL hp8 hp4 hp2
      (ProverAsm.Commit.X64.twiddle_correct hpW) hmc (by omega) (by omega)
    fill := ProverX64V3Clmul.Ntt.Fill.fill_spec hpF
    rlPlaced := hrl
    rtc := hC }

end

#guard_axioms gatheredCallees_placed

end ProverX64V3Clmul.Ntt.Gathered
