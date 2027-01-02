module

public import ProverX64V3Clmul.Mle.FillTab.Head
public import ProverX64V3Clmul.Mle.RoomSpec
import ProverAsm.Heavy

/-!
# `fill_eq_table` on fewer than `16` coordinates (x86-64)

`fill_small`: with fewer than `16` coordinates the table has fewer than `2^16` entries, so `fill_eq_table` runs
`fill_eq_doubling` alone. It allocates nothing, dispatches nothing and never stops.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Field.MultilinearFillEqTable

public section

/-- **`fill_eq_table`'s contract for fewer than `16` coordinates**, with no stop. -/
theorem fill_small [Host] {k kf : Nat} (hp : Placed code k) (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    {Stp : MachineState → Prop} {rt : Runtime} {Sc : Nat} {X : Disp} {r : List E} (hr : r.length < 16) :
    FillTabIn Stp rt Sc X r := fun _ _ _ _ hpre ↦
  headR hp hpF hpre (fun _ _ ↦ .inl) fun h ↦ absurd h (by omega)

end

#guard_axioms ProverX64V3Clmul.Mle.FillTab.fill_small

end ProverX64V3Clmul.Mle.FillTab
