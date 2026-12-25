module

public import ProverX64V3Clmul.Hints.New.Ret

/-!
# `GPow::new` meets its contract

`gpow_new_spec`: `GPow::new(out, upto)` (`ProverX64V3Clmul.Execute.GPowNew`) meets `GPowNewSpec`,
given the contracts of the functions it calls: `malloc`, `Index::new`, `Index::insert`,
`GPow::extend` and `memcpy`; `gpow_new_alloc_spec`: below `upto = 64`, without `GPow::extend`, it stops
only on an allocation failure. `T` is the stack `GPow::extend` takes below its frame; the others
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

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime NewProof
open ProverX64V3Clmul.Execute.GPowNew

public section

variable [Host] {k : Nat}

/-- **`GPow::new` to `b30`**, the table grown by `extend` only from `upto = 64` on: an allocation
failure, a stop of `extend`'s, or the local table ready for the copy out. -/
theorem new_run (hp : Placed code k) (hdk : DfKept) {c : NCall} (C : NCtx c) (hmal : MallocSpec c.rt c.S)
    (hidx : IndexNewSpec c.rt (c.T + 80)) (hins : InsertAllocSpec c.rt (c.T + 32))
    (hext : 1 ≤ (reg c.m0 .rsi).toNat / 64 → ExtendSpec c.rt c.T) (hcpy : MemcpySpec c.S) :
    Eventually (step1 Host.exe) (fun st ↦ AtAllocFailure st ∨
      (1 ≤ (reg c.m0 .rsi).toNat / 64 ∧ AtStop st) ∨ Done c st) ⟨c.m0, Host.addrOf (k + b0Offset)⟩ := by
  refine (entry_step hp hdk C hmal (st := ⟨c.m0, _⟩) rfl rfl).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  refine (tail_step hp hdk C hidx hins hcpy h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  refine (grow_step hp hdk C hext h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr (.inl h))
  exact (copy_ret hp hdk C hcpy h).mono fun _ h ↦ .inr (.inr h)

/-- **`GPow::new` meets its contract**, given `malloc`'s, `Index::new`'s, `Index::insert`'s,
`GPow::extend`'s and `memcpy`'s. -/
theorem gpow_new_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {T : Nat} (hT : 48 ≤ T)
    (hmal : MallocSpec rt (T + extendFrame)) (hidx : IndexNewSpec rt (T + 80))
    (hins : InsertAllocSpec rt (T + 32)) (hext : ExtendSpec rt T) (hcpy : MemcpySpec (T + extendFrame)) :
    GPowNewSpec rt (T + extendFrame) := by
  intro σ m hpre
  let c : NCall := ⟨rt, T, σ, m⟩
  have C : NCtx c := ⟨hpre, hT⟩
  rw [show gpowNewLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (new_run hp hdk C hmal hidx hins (fun _ ↦ hext) hcpy).mono fun st h ↦ ?_
  rcases h with h | h | h
  · exact .inr (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h)
  · exact .inr h.2
  · exact .inl h

/-- **`GPow::new` within the first stride stops only on an allocation failure** (`GPowNewAllocSpec`), given
`malloc`'s, `Index::new`'s, `Index::insert`'s and `memcpy`'s contracts: `extend` is not called. -/
theorem gpow_new_alloc_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {T : Nat} (hT : 48 ≤ T)
    (hmal : MallocSpec rt (T + extendFrame)) (hidx : IndexNewSpec rt (T + 80))
    (hins : InsertAllocSpec rt (T + 32)) (hcpy : MemcpySpec (T + extendFrame)) :
    GPowNewAllocSpec rt (T + extendFrame) := by
  rintro σ m ⟨hpre, h64⟩
  let c : NCall := ⟨rt, T, σ, m⟩
  have C : NCtx c := ⟨hpre, hT⟩
  have h0 : ¬ 1 ≤ (reg m .rsi).toNat / 64 := by omega
  rw [show gpowNewLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (new_run hp hdk C hmal hidx hins (fun h ↦ absurd h h0) hcpy).mono fun st h ↦ ?_
  rcases h with h | h | h
  · exact .inr h
  · exact absurd h.1 h0
  · exact .inl h

end

#guard_axioms gpow_new_spec
#guard_axioms gpow_new_alloc_spec

end ProverX64V3Clmul.Hints
