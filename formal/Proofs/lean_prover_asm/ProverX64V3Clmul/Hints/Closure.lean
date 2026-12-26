module

public import ProverX64V3Clmul.Hints.Closure.Ret

/-!
# `TABLE`'s closure meets its contract

`closure_spec`: `call_once_force`'s closure for `bounded_dlog`'s `TABLE`
(`ProverX64V3Clmul.Execute.HintsGPowClosure02`) meets `TableClosureSpec`, given the contracts of the
functions it calls: `GPow::new`, `Index::insert`, `memcpy` and `F64::inv`. `U` is the stack
`GPow::new` takes below the frame's base; `Index::insert` takes `U + 1232`, `memcpy` `U + 1312`.

- `Closure/Blocks`: the blocks, run symbolically.
- `Closure/Model`: `tAt j`, the table after the exponents below `j`; `tAt 131072 = babyTable`.
- `Closure/Run`, `Closure/Calls`: what the run keeps (`CCarry`), the calls from the frame's base.
- `Closure/Entry`: the pushes, the slot taken, `GPow::new`, on to the loop with `j = 0`.
- `Closure/Turn`, `Prod`, `Head`, `Probe`, `Loop`: `GPow::note(j)` for `j < 2^17`.
- `Closure/Inv`: the copy, `g^(2^17 - 1) · g` and its inverse.
- `Closure/Ret`: the table to `TABLE`, the giant step at `TABLE + 648`, the return.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ClosureProof
open ProverX64V3Clmul.Execute.HintsGPowClosure02

public section

variable [Host] {k : Nat}

/-- **`TABLE`'s closure meets its contract**, given `GPow::new`'s, `Index::insert`'s, `memcpy`'s
and `F64::inv`'s. -/
theorem closure_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {U : Nat}
    (hnew : GPowNewAllocSpec rt U) (hins : InsertAllocSpec rt (U + 1232)) (hcpy : MemcpySpec (U + 1312))
    (hinv : Spec (Kraken.label! invSym) Field.Inv.InvPre Field.Inv.InvPost) :
    TableClosureSpec rt (U + 1312) := by
  intro hlink σ slot m hpre
  let c : CCall := ⟨rt, U, σ, slot, m⟩
  have C : CCtx c := ⟨hpre⟩
  rw [show tableClosureLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp hdk C hlink hnew (st := ⟨m, _⟩) rfl rfl).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (loop_step hp hdk C hins _ 0 st rfl (by decide) h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (inv_step hp hdk C hcpy hinv h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  exact ret_step hp hdk C hcpy h

end

#guard_axioms closure_spec

end ProverX64V3Clmul.Hints
