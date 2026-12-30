module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
public import ProverAsm.Bus.X64.LayoutTables.TablesFromCode
public import ProverAsm.Contract.Prove.TablesFrom
import ProverAsm.Heavy

/-!
# `layout_of` meets its contract

`tablesImage_spec`: `tables()` meets `TablesImageSpec`, the contract that the proof of `layout_of` uses.
`layoutOf_spec`: `layout_of` meets `LayoutOfRun`. Both from the code of all functions that run, the runtime's
contracts and `LayoutLinked`, the facts of the linked image that `tables()` needs.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Bus.X64.LayoutTables

public section

variable [Host] {rt : Runtime} {S Sr Sc : Nat}

/-- **`tables()` meets `TablesImageSpec`**: `Sr` bytes of stack for the runtime's functions. -/
theorem tablesImage_spec (P : PlacedT) (hL : LayoutLinked) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 4704 ≤ Sc) : TablesImageSpec rt Sc :=
  tablesImageSpec_of hL (tablesI P hmal hre hfree hset hcpy hmov hr h1)

/-- **`layout_of` in a run**: a call returns with its postcondition, or it stops because an allocation failed or inside
a call of `tables()` that the run makes (`LayoutCause`). `Sr` bytes of stack for the runtime's functions. For
`1280 ≤ Sr ≤ 17424`, `Sr + 23040` bytes are sufficient. -/
theorem layoutOf_spec {k : Nat} (hp : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) (P : PlacedL)
    (Q : PlacedT) (hL : LayoutLinked) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) : LayoutOfRun rt S := fun _ ↦
  layoutOf_format' (Sc := S - 912) hp P hmal hcal hre hfree hcpy hmov (fun _ h ↦ .inl (.inl h))
    (fun σ ↦ ProverX64V3Clmul.DispKit.callOrStop_tied
      (tablesImage_spec Q hL hmal hre hfree hset hcpy hmov hr (by omega) σ) fun _ h ↦ .inr ⟨σ, h⟩)
    (by omega) (by omega) (by omega)

end

#guard_axioms tablesImage_spec
#guard_axioms layoutOf_spec

end ProverAsm.Bus.X64.LayoutOf.Tail.End
