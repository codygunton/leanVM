module

public import ProverAsm.Layout.X64.Build.Callees
public import ProverAsm.Bus.X64.Sort.IpnP.Closed
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Witness.X64.BlockLanes.Spec

/-!
# The build's callees stop only at a failed allocation (x86-64)

The contracts of `Build.Callees` for the stops of a failed allocation (`FailStop`), from the placed code: the sort has
no stop at all; `do_reserve_and_handle` and `block_lanes_into` stop at `raw_vec::handle_error` with RDI not `0`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Sort (SpecS)
open ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {Stp : MachineState → Prop}

/-- **The sort stops nowhere**, from the placed code of the sorts. -/
theorem SortS.of_placed (hp : ProverAsm.Bus.X64.Sort.IpnP.SortPlaced) (hS : 13696 ≤ S) : SortS Stp rt S :=
  fun σ xs => SpecS.of_spec (ProverAsm.Bus.X64.Sort.IpnP.ipnsort_hole_nostop hp hS σ xs)

/-- **`do_reserve_and_handle` on the pairs stops only at a failed allocation**, from its placed code, `finish_grow`'s
and the allocator's contracts. -/
theorem ReserveS.of_placed {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : ReserveS FailStop rt S := by
  intro σ h m ⟨hpre, hfit⟩
  unfold PairsFit at hfit
  refine (Reserve.reserve_alloc_relabel id (by rwa [map_relabel_id]) (Sf := Sr + 80)
    (FinishGrow.fgSpecQ_of_fgSpec (FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl
      (by omega)
    (by decide) (by decide) σ h m hpre (by omega) ?_).mono fun st hst => hst.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2⟩
  unfold Reserve.newCap
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ 24 = 1))]
  exact hfit

/-- **`block_lanes_into` stops only at a failed allocation**, from the placed code of the function, its `lanes`
closure and `linear`, and the runtime's `malloc`, `calloc` and `free`. -/
theorem BlockLanesS.of_placed {k kL kLin : Nat}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (hms : MallocSpec rt Sr) (hcs : CallocSpec rt Sr) (hfs : FreeSpec rt Sr)
    (hS : Sr + 1400 ≤ S) (hl : ProverAsm.Statement.Keccak.linearStack ≤ Sr) (hc : 744 ≤ Sr) :
    BlockLanesS FailStop rt S :=
  ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_alloc hp hpL hms hcs hfs
    (ProverAsm.Witness.X64.Linear.linear_spec hpLin) hS hl hc

end

#guard_axioms SortS.of_placed
#guard_axioms ReserveS.of_placed
#guard_axioms BlockLanesS.of_placed

end ProverAsm.Layout.X64.Build
