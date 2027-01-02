import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Heavy

/-!
# C7.01: the contract of `layout_of`

`LayoutBody` is the contract of `cpu/layout.rs::layout_of` from what its call needs; `layoutOf_placed_alloc` proves it.
-/

namespace Deployment.C7.Target

open NativeRustcX64 ProverAsm.Runtime

/-- C7.01, `cpu/layout.rs::layout_of`: separate callee contract from the caller's size guard.
`LayoutCall` places `layout_of` and the 81 functions it calls, gives the seven library contracts it needs
(`malloc`, `calloc`, `realloc`, `free`, `memset`, `memcpy`, `memmove`) with `Sr` bytes, the linked
sections of the prefix `"in"`, `KECCAK_HEAD` and `String`'s `fmt::Write` table (`LayoutLinked`),
and the stacks. The caller supplies the ABI, row counts, numeric bounds and the constants that
`format_inner` reads in `LayoutOfFormatPre`. The model result includes the KECCAK floor,
blocks/boundary and placements, and is not restricted to the caller's accepted stack size. The one
stop is a failed allocation's entry (`AllocAbort`). -/
def LayoutBody [Host] : Prop :=
  ∀ (rt : Runtime) (budget Sr : Nat) l secs p q v,
    ProverAsm.Contract.Prove.EntryImage.LayoutCall rt budget Sr l secs p q v →
    ProverAsm.Contract.Prove.EntryImage.LayoutOfAllocSpec rt budget

theorem LayoutBody_holds [Host] : LayoutBody := fun _ _ _ _ _ _ _ _ D =>
  ProverAsm.Contract.Prove.EntryImage.layoutOf_placed_alloc D

#guard_axioms LayoutBody_holds

end Deployment.C7.Target
