module

public import ProverX64V3Clmul.Hints.New.Ret

/-!
# `GPow::new` meets its contract

`gpow_new_spec`: `GPow::new(out, upto)` (`ProverX64V3Clmul.Execute.GPowNew`) meets `GPowNewSpec`,
given the contracts of the functions it calls: `malloc`, `Index::new`, `Index::insert`,
`GPow::extend` and `memcpy`. `T` is the stack `GPow::extend` takes below its frame; the others
take theirs inside it.

- `New/Blocks`: the blocks, run symbolically.
- `New/First`: the powers' loop, `g^0` to `g^63` by the bits of the index.
- `New/Run`: what the run keeps (`NCarry`), the callees' preconditions.
- `New/Copy`: the table before it grows, sound; copies of an `Index` and a `GPow`.
- `New/Entry`: the pushes, `malloc`, the loop.
- `New/Calls`: `Index::new`, `memcpy` from the frame's base.
- `New/Tail`: the two indices, the header, `insert(coarse, 1, 0)`.
- `New/Fin`: `extend`, if `upto / 64 ≥ 1`.
- `New/Ret`: the copy to `out` and the return.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime NewProof
open ProverX64V3Clmul.Execute.GPowNew

public section

variable [Host] {k : Nat}

/-- **`GPow::new` meets its contract**, given `malloc`'s, `Index::new`'s, `Index::insert`'s,
`GPow::extend`'s and `memcpy`'s. -/
theorem gpow_new_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {T : Nat} (hT : 48 ≤ T)
    (hmal : MallocSpec rt (T + extendFrame)) (hidx : IndexNewSpec rt (T + 80))
    (hins : InsertSpec rt (T + 32)) (hext : ExtendSpec rt T) (hcpy : MemcpySpec (T + extendFrame)) :
    GPowNewSpec rt (T + extendFrame) := by
  intro σ m hpre
  let c : NCall := ⟨rt, T, σ, m⟩
  have C : NCtx c := ⟨hpre, hT⟩
  rw [show gpowNewLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp hdk C hmal (st := ⟨m, _⟩) rfl rfl).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (tail_step hp hdk C hidx hins hcpy h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (grow_step hp hdk C hext h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  exact copy_ret hp hdk C hcpy h

end

#guard_axioms gpow_new_spec

end ProverX64V3Clmul.Hints
