module

public import ProverX64V3Clmul.Hints.AllocContract
public import ProverX64V3Clmul.Hints.New.Ret

/-!
# `GPow::new` meets its contract

`gpow_new_spec`: `GPow::new(out, upto)` (`ProverX64V3Clmul.Execute.GPowNew`) meets `GPowNewSpec`,
given the contracts of the functions it calls: `malloc`, `Index::new`, `Index::insert`,
`GPow::extend` and `memcpy`; `gpow_new_alloc_spec`: below `MAX_INDEX`, it stops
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

/-- **`GPow::new`'s run**: a stop in `Stp`, which holds the allocation failures and `extend`'s stops, or the return. -/
theorem new_run (hp : Placed code k) (hdk : DfKept) {c : NCall} (C : NCtx c) {Stp : MachineState → Prop}
    (hal : ∀ st, AtAllocFailure st → Stp st) (hmal : MallocSpec c.rt c.S)
    (hidx : IndexNewSpec c.rt (c.T + 80)) (hins : InsertAllocSpec c.rt (c.T + 32))
    (hext : ExtendIn Stp c.rt c.T (reg c.m0 .rsi).toNat) (hcpy : MemcpySpec c.S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ Done c st) ⟨c.m0, Host.addrOf (k + b0Offset)⟩ := by
  refine (entry_step hp hdk C hmal (st := ⟨c.m0, _⟩) rfl rfl).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl (hal _ h))
  refine (tail_step hp hdk C hidx hins hcpy h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl (hal _ h))
  refine (grow_step hp hdk C hext h).bind fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  exact (copy_ret hp hdk C hcpy h).mono fun _ h ↦ .inr h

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
  exact (new_run hp hdk C (fun _ ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure) hmal hidx hins
    (fun σ h t m hm ↦ (hext σ h t m hm.1).mono fun _ hs ↦ hs.imp_right fun h ↦ ⟨h, h⟩) hcpy).mono fun _ h ↦ h.symm

/-- **`GPow::new` below `MAX_INDEX` stops only on an allocation failure** (`GPowNewAllocSpec`), given `malloc`'s,
`Index::new`'s, `Index::insert`'s, `GPow::extend`'s and `memcpy`'s contracts. -/
theorem gpow_new_alloc_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {T : Nat} (hT : 48 ≤ T)
    (hmal : MallocSpec rt (T + extendFrame)) (hidx : IndexNewSpec rt (T + 80))
    (hins : InsertAllocSpec rt (T + 32)) (hext : ExtendAllocSpec rt T) (hcpy : MemcpySpec (T + extendFrame)) :
    GPowNewAllocSpec rt (T + extendFrame) := by
  rintro σ m ⟨hpre, hlt⟩
  let c : NCall := ⟨rt, T, σ, m⟩
  have C : NCtx c := ⟨hpre, hT⟩
  rw [show gpowNewLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  exact (new_run hp hdk C (fun _ h ↦ h) hmal hidx hins
    (fun σ h t m hm ↦ (hext σ h t m ⟨hm.1, Nat.lt_of_le_of_lt (Nat.le_of_eq hm.2) hlt⟩).mono fun _ hs ↦
      hs.imp_right fun h ↦ ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h, h⟩) hcpy).mono fun _ h ↦ h.symm

end

#guard_axioms gpow_new_spec
#guard_axioms gpow_new_alloc_spec

end ProverX64V3Clmul.Hints
